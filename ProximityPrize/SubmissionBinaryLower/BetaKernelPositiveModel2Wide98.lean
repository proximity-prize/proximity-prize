import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Wide95
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open BetaKernelPositiveModel2Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide98 (x : ℕ→ℚ) (one : x 0=1) (h : ((((16 : ℚ) * (x 14)) + ((16 : ℚ) * (x 15)) + ((16 : ℚ) * (x 16)) + ((16 : ℚ) * (x 17)) + ((16 : ℚ) * (x 18)) + ((16 : ℚ) * (x 19)) + ((16 : ℚ) * (x 20)) + ((16 : ℚ) * (x 21)) + ((13 : ℚ) * (x 22)) + ((13 : ℚ) * (x 23)) + ((13 : ℚ) * (x 24)) + ((13 : ℚ) * (x 25)) + ((13 : ℚ) * (x 26)) + ((13 : ℚ) * (x 27)) + ((13 : ℚ) * (x 28)) + ((11 : ℚ) * (x 29)) + ((11 : ℚ) * (x 30)) + ((11 : ℚ) * (x 31)) + ((11 : ℚ) * (x 32)) + ((11 : ℚ) * (x 33)) + ((11 : ℚ) * (x 34)) + ((13 : ℚ) * (x 35)) + ((8 : ℚ) * (x 36)) + ((8 : ℚ) * (x 37)) + ((8 : ℚ) * (x 38)) + ((8 : ℚ) * (x 39)) + ((8 : ℚ) * (x 40)) + ((8 : ℚ) * (x 41)) + ((6 : ℚ) * (x 42)) + ((6 : ℚ) * (x 43)) + ((6 : ℚ) * (x 44)) + ((8 : ℚ) * (x 45)) + ((3 : ℚ) * (x 46)) + ((3 : ℚ) * (x 47)) + (x 48) + ((3 : ℚ) * (x 49)) + (((1 : ℚ) / (2 : ℚ)) * (x 57)) + (((1 : ℚ) / (2 : ℚ)) * (x 58)) + (((1 : ℚ) / (2 : ℚ)) * (x 63)) + (((1 : ℚ) / (2 : ℚ)) * (x 64)) + (((1 : ℚ) / (2 : ℚ)) * (x 69)) + (((1 : ℚ) / (2 : ℚ)) * (x 70)) + (((1 : ℚ) / (2 : ℚ)) * (x 75)) + (((1 : ℚ) / (2 : ℚ)) * (x 76)) + (((1 : ℚ) / (2 : ℚ)) * (x 81)) + (((1 : ℚ) / (2 : ℚ)) * (x 82)) + (((1 : ℚ) / (2 : ℚ)) * (x 87)) + (((1 : ℚ) / (2 : ℚ)) * (x 88)) + (((1 : ℚ) / (2 : ℚ)) * (x 93)) + (((1 : ℚ) / (2 : ℚ)) * (x 94)) + (((1 : ℚ) / (2 : ℚ)) * (x 99)) + (((1 : ℚ) / (2 : ℚ)) * (x 100)) + (((1 : ℚ) / (2 : ℚ)) * (x 105)) + (((1 : ℚ) / (2 : ℚ)) * (x 106)) + ((13 : ℚ) * (x 145)) + ((13 : ℚ) * (x 146)) + ((13 : ℚ) * (x 147)) + ((13 : ℚ) * (x 148)) + ((13 : ℚ) * (x 149)) + ((13 : ℚ) * (x 150)) + ((13 : ℚ) * (x 151)) + ((13 : ℚ) * (x 152)) + ((11 : ℚ) * (x 153)) + ((11 : ℚ) * (x 154)) + ((11 : ℚ) * (x 155)) + ((11 : ℚ) * (x 156)) + ((11 : ℚ) * (x 157)) + ((11 : ℚ) * (x 158)) + ((8 : ℚ) * (x 159)) + ((8 : ℚ) * (x 160)) + ((8 : ℚ) * (x 161)) + ((8 : ℚ) * (x 162)) + ((8 : ℚ) * (x 163)) + ((6 : ℚ) * (x 164)) + ((6 : ℚ) * (x 165)) + ((6 : ℚ) * (x 166)) + ((6 : ℚ) * (x 167)) + ((15 : ℚ) * (x 168)) + ((3 : ℚ) * (x 169)) + ((3 : ℚ) * (x 170)) + ((3 : ℚ) * (x 171)) + (x 172) + ((13 : ℚ) * (x 173)) + ((11 : ℚ) * (x 176)) + ((9 : ℚ) * (x 179)) + (((1 : ℚ) / (2 : ℚ)) * (x 183)) + (((-1 : ℚ) / (2 : ℚ)) * (x 181)) + (((1 : ℚ) / (2 : ℚ)) * (x 184)) + (((1 : ℚ) / (2 : ℚ)) * (x 189)) + (((-1 : ℚ) / (2 : ℚ)) * (x 187)) + (((1 : ℚ) / (2 : ℚ)) * (x 190)) + (((1 : ℚ) / (2 : ℚ)) * (x 195)) + (((-1 : ℚ) / (2 : ℚ)) * (x 193)) + (((1 : ℚ) / (2 : ℚ)) * (x 196)) + (((1 : ℚ) / (2 : ℚ)) * (x 201)) + (((-1 : ℚ) / (2 : ℚ)) * (x 199)) + (((1 : ℚ) / (2 : ℚ)) * (x 202)) + (((1 : ℚ) / (2 : ℚ)) * (x 207)) + (((-1 : ℚ) / (2 : ℚ)) * (x 205)) + (((1 : ℚ) / (2 : ℚ)) * (x 208)) + (((1 : ℚ) / (2 : ℚ)) * (x 213)) + (((-1 : ℚ) / (2 : ℚ)) * (x 211)) + (((1 : ℚ) / (2 : ℚ)) * (x 214)) + (((1 : ℚ) / (2 : ℚ)) * (x 219)) + (((-1 : ℚ) / (2 : ℚ)) * (x 217)) + (((1 : ℚ) / (2 : ℚ)) * (x 220)) + (((1 : ℚ) / (2 : ℚ)) * (x 225)) + (((-1 : ℚ) / (2 : ℚ)) * (x 223)) + (((1 : ℚ) / (2 : ℚ)) * (x 226)) + (((1 : ℚ) / (2 : ℚ)) * (x 231)) + (((-1 : ℚ) / (2 : ℚ)) * (x 229)) + (((1 : ℚ) / (2 : ℚ)) * (x 232)) + (((1 : ℚ) / (2 : ℚ)) * (x 237)) + (((-1 : ℚ) / (2 : ℚ)) * (x 235)) + (((1 : ℚ) / (2 : ℚ)) * (x 238)) + (((1 : ℚ) / (2 : ℚ)) * (x 243)) + (((-1 : ℚ) / (2 : ℚ)) * (x 241)) + (((1 : ℚ) / (2 : ℚ)) * (x 244)) + (((1 : ℚ) / (2 : ℚ)) * (x 249)) + (((-1 : ℚ) / (2 : ℚ)) * (x 247)) + (((1 : ℚ) / (2 : ℚ)) * (x 250)) + (((1 : ℚ) / (2 : ℚ)) * (x 255)) + (((-1 : ℚ) / (2 : ℚ)) * (x 253)) + (((1 : ℚ) / (2 : ℚ)) * (x 256)) + (((1 : ℚ) / (2 : ℚ)) * (x 261)) + (((-1 : ℚ) / (2 : ℚ)) * (x 259)) + (((1 : ℚ) / (2 : ℚ)) * (x 262)) + (((1 : ℚ) / (2 : ℚ)) * (x 267)) + (((-1 : ℚ) / (2 : ℚ)) * (x 265)) + (((1 : ℚ) / (2 : ℚ)) * (x 268)) + (((1 : ℚ) / (2 : ℚ)) * (x 273)) + (((-1 : ℚ) / (2 : ℚ)) * (x 271)) + (((1 : ℚ) / (2 : ℚ)) * (x 274)) + (((1 : ℚ) / (2 : ℚ)) * (x 279)) + (((-1 : ℚ) / (2 : ℚ)) * (x 277)) + (((1 : ℚ) / (2 : ℚ)) * (x 280)) + (((1 : ℚ) / (2 : ℚ)) * (x 285)) + (((-1 : ℚ) / (2 : ℚ)) * (x 283)) + (((1 : ℚ) / (2 : ℚ)) * (x 286)) + (((1 : ℚ) / (2 : ℚ)) * (x 291)) + (((-1 : ℚ) / (2 : ℚ)) * (x 289)) + (((1 : ℚ) / (2 : ℚ)) * (x 292)) + (((1 : ℚ) / (2 : ℚ)) * (x 297)) + (((-1 : ℚ) / (2 : ℚ)) * (x 295)) + (((1 : ℚ) / (2 : ℚ)) * (x 298)) + (((1 : ℚ) / (2 : ℚ)) * (x 303)) + (((-1 : ℚ) / (2 : ℚ)) * (x 301)) + (((1 : ℚ) / (2 : ℚ)) * (x 304)) + ((14 : ℚ) * (x 333)) + ((14 : ℚ) * (x 334)) + ((14 : ℚ) * (x 335)) + ((14 : ℚ) * (x 336)) + ((14 : ℚ) * (x 337)) + ((14 : ℚ) * (x 338)) + ((14 : ℚ) * (x 339)) + ((14 : ℚ) * (x 340)) + ((11 : ℚ) * (x 341)) + ((11 : ℚ) * (x 342)) + ((11 : ℚ) * (x 343)) + ((11 : ℚ) * (x 344)) + ((11 : ℚ) * (x 345)) + ((11 : ℚ) * (x 346)) + ((9 : ℚ) * (x 347)) + ((9 : ℚ) * (x 348)) + ((9 : ℚ) * (x 349)) + ((9 : ℚ) * (x 350)) + ((9 : ℚ) * (x 351)) + ((9 : ℚ) * (x 352)) + ((6 : ℚ) * (x 353)) + ((6 : ℚ) * (x 354)) + ((6 : ℚ) * (x 355)) + ((6 : ℚ) * (x 356)) + ((15 : ℚ) * (x 357)) + ((4 : ℚ) * (x 358)) + ((4 : ℚ) * (x 359)) + ((4 : ℚ) * (x 360)) + (x 361) + ((13 : ℚ) * (x 362)) + ((-1 : ℚ) * (x 363)) + ((11 : ℚ) * (x 365)) + ((-1 : ℚ) * (x 366)) + ((9 : ℚ) * (x 368)) + ((-1 : ℚ) * (x 369)) + ((7 : ℚ) * (x 371)) + (((1 : ℚ) / (2 : ℚ)) * (x 374)) + ((-1 : ℚ) * (x 372)) + (((1 : ℚ) / (2 : ℚ)) * (x 375)) + (((1 : ℚ) / (2 : ℚ)) * (x 380)) + ((-1 : ℚ) * (x 378)) + (((1 : ℚ) / (2 : ℚ)) * (x 381)) + (((1 : ℚ) / (2 : ℚ)) * (x 386)) + ((-1 : ℚ) * (x 384)) + (((1 : ℚ) / (2 : ℚ)) * (x 387)) + (((1 : ℚ) / (2 : ℚ)) * (x 392)) + ((-1 : ℚ) * (x 390)) + (((1 : ℚ) / (2 : ℚ)) * (x 393)) + (((1 : ℚ) / (2 : ℚ)) * (x 398)) + ((-1 : ℚ) * (x 396)) + (((1 : ℚ) / (2 : ℚ)) * (x 399)) + (((1 : ℚ) / (2 : ℚ)) * (x 404)) + ((-1 : ℚ) * (x 402)) + (((1 : ℚ) / (2 : ℚ)) * (x 405)) + (((1 : ℚ) / (2 : ℚ)) * (x 410)) + ((-1 : ℚ) * (x 408)) + (((1 : ℚ) / (2 : ℚ)) * (x 411)) + (((1 : ℚ) / (2 : ℚ)) * (x 416)) + ((-1 : ℚ) * (x 414)) + (((1 : ℚ) / (2 : ℚ)) * (x 417)) + (((1 : ℚ) / (2 : ℚ)) * (x 422)) + ((-1 : ℚ) * (x 420)) + (((1 : ℚ) / (2 : ℚ)) * (x 423)) + (((1 : ℚ) / (2 : ℚ)) * (x 428)) + ((-1 : ℚ) * (x 426)) + (((1 : ℚ) / (2 : ℚ)) * (x 429)) + (((1 : ℚ) / (2 : ℚ)) * (x 434)) + ((-1 : ℚ) * (x 432)) + (((1 : ℚ) / (2 : ℚ)) * (x 435)) + (((1 : ℚ) / (2 : ℚ)) * (x 440)) + ((-1 : ℚ) * (x 438)) + (((1 : ℚ) / (2 : ℚ)) * (x 441)) + (((1 : ℚ) / (2 : ℚ)) * (x 446)) + ((-1 : ℚ) * (x 444)) + (((1 : ℚ) / (2 : ℚ)) * (x 447)) + (((1 : ℚ) / (2 : ℚ)) * (x 452)) + ((-1 : ℚ) * (x 450)) + (((1 : ℚ) / (2 : ℚ)) * (x 453)) + (((1 : ℚ) / (2 : ℚ)) * (x 458)) + ((-1 : ℚ) * (x 456)) + (((1 : ℚ) / (2 : ℚ)) * (x 459)) + (((1 : ℚ) / (2 : ℚ)) * (x 464)) + ((-1 : ℚ) * (x 462)) + (((1 : ℚ) / (2 : ℚ)) * (x 465)) + (((1 : ℚ) / (2 : ℚ)) * (x 470)) + ((-1 : ℚ) * (x 468)) + (((1 : ℚ) / (2 : ℚ)) * (x 471)) + (((1 : ℚ) / (2 : ℚ)) * (x 476)) + ((-1 : ℚ) * (x 474)) + (((1 : ℚ) / (2 : ℚ)) * (x 477)) + (((1 : ℚ) / (2 : ℚ)) * (x 482)) + ((-1 : ℚ) * (x 480)) + (((1 : ℚ) / (2 : ℚ)) * (x 483)) + (((1 : ℚ) / (2 : ℚ)) * (x 488)) + ((-1 : ℚ) * (x 486)) + (((1 : ℚ) / (2 : ℚ)) * (x 489)) + (((1 : ℚ) / (2 : ℚ)) * (x 494)) + ((-1 : ℚ) * (x 492)) + (((1 : ℚ) / (2 : ℚ)) * (x 495)) + ((13 : ℚ) * (x 526)) + ((13 : ℚ) * (x 527)) + ((13 : ℚ) * (x 528)) + ((13 : ℚ) * (x 529)) + ((13 : ℚ) * (x 530)) + ((13 : ℚ) * (x 531)) + ((13 : ℚ) * (x 532)) + ((13 : ℚ) * (x 533)) + ((11 : ℚ) * (x 534)) + ((11 : ℚ) * (x 535)) + ((11 : ℚ) * (x 536)) + ((11 : ℚ) * (x 537)) + ((11 : ℚ) * (x 538)) + ((11 : ℚ) * (x 539)) + ((8 : ℚ) * (x 540)) + ((8 : ℚ) * (x 541)) + ((8 : ℚ) * (x 542)) + ((8 : ℚ) * (x 543)) + ((8 : ℚ) * (x 544)) + ((6 : ℚ) * (x 545)) + ((6 : ℚ) * (x 546)) + ((6 : ℚ) * (x 547)) + ((6 : ℚ) * (x 548)) + ((15 : ℚ) * (x 549)) + ((3 : ℚ) * (x 550)) + ((3 : ℚ) * (x 551)) + ((3 : ℚ) * (x 552)) + (x 553) + ((13 : ℚ) * (x 554)) + ((-1 : ℚ) * (x 555)) + ((11 : ℚ) * (x 557)) + ((-1 : ℚ) * (x 558)) + ((9 : ℚ) * (x 560)) + ((-1 : ℚ) * (x 561)) + ((7 : ℚ) * (x 563)) + (((1 : ℚ) / (2 : ℚ)) * (x 566)) + ((-1 : ℚ) * (x 564)) + (((1 : ℚ) / (2 : ℚ)) * (x 567)) + (((1 : ℚ) / (2 : ℚ)) * (x 572)) + ((-1 : ℚ) * (x 570)) + (((1 : ℚ) / (2 : ℚ)) * (x 573)) + (((1 : ℚ) / (2 : ℚ)) * (x 578)) + ((-1 : ℚ) * (x 576)) + (((1 : ℚ) / (2 : ℚ)) * (x 579)) + (((1 : ℚ) / (2 : ℚ)) * (x 584)) + ((-1 : ℚ) * (x 582)) + (((1 : ℚ) / (2 : ℚ)) * (x 585)) + (((1 : ℚ) / (2 : ℚ)) * (x 590)) + ((-1 : ℚ) * (x 588)) + (((1 : ℚ) / (2 : ℚ)) * (x 591)) + (((1 : ℚ) / (2 : ℚ)) * (x 596)) + ((-1 : ℚ) * (x 594)) + (((1 : ℚ) / (2 : ℚ)) * (x 597)) + (((1 : ℚ) / (2 : ℚ)) * (x 602)) + ((-1 : ℚ) * (x 600)) + (((1 : ℚ) / (2 : ℚ)) * (x 603)) + (((1 : ℚ) / (2 : ℚ)) * (x 608)) + ((-1 : ℚ) * (x 606)) + (((1 : ℚ) / (2 : ℚ)) * (x 609)) + (((1 : ℚ) / (2 : ℚ)) * (x 614)) + ((-1 : ℚ) * (x 612)) + (((1 : ℚ) / (2 : ℚ)) * (x 615)) + (((1 : ℚ) / (2 : ℚ)) * (x 620)) + ((-1 : ℚ) * (x 618)) + (((1 : ℚ) / (2 : ℚ)) * (x 621)) + (((1 : ℚ) / (2 : ℚ)) * (x 626)) + ((-1 : ℚ) * (x 624)) + (((1 : ℚ) / (2 : ℚ)) * (x 627)) + (((1 : ℚ) / (2 : ℚ)) * (x 632)) + ((-1 : ℚ) * (x 630)) + (((1 : ℚ) / (2 : ℚ)) * (x 633)) + (((1 : ℚ) / (2 : ℚ)) * (x 638)) + ((-1 : ℚ) * (x 636)) + (((1 : ℚ) / (2 : ℚ)) * (x 639)) + (((1 : ℚ) / (2 : ℚ)) * (x 644)) + ((-1 : ℚ) * (x 642)) + (((1 : ℚ) / (2 : ℚ)) * (x 645)) + (((1 : ℚ) / (2 : ℚ)) * (x 650)) + ((-1 : ℚ) * (x 648)) + (((1 : ℚ) / (2 : ℚ)) * (x 651)) + (((1 : ℚ) / (2 : ℚ)) * (x 656)) + ((-1 : ℚ) * (x 654)) + (((1 : ℚ) / (2 : ℚ)) * (x 657)) + (((1 : ℚ) / (2 : ℚ)) * (x 662)) + ((-1 : ℚ) * (x 660)) + (((1 : ℚ) / (2 : ℚ)) * (x 663)) + (((1 : ℚ) / (2 : ℚ)) * (x 668)) + ((-1 : ℚ) * (x 666)) + (((1 : ℚ) / (2 : ℚ)) * (x 669)) + (((1 : ℚ) / (2 : ℚ)) * (x 674)) + ((-1 : ℚ) * (x 672)) + (((1 : ℚ) / (2 : ℚ)) * (x 675)) + (((1 : ℚ) / (2 : ℚ)) * (x 680)) + ((-1 : ℚ) * (x 678)) + (((1 : ℚ) / (2 : ℚ)) * (x 681)) + (((1 : ℚ) / (2 : ℚ)) * (x 686)) + ((-1 : ℚ) * (x 684)) + (((1 : ℚ) / (2 : ℚ)) * (x 687))) ≤ (x 6))) :
    positiveBeta2.Holds x 98 := by
  change r98.Holds x
  norm_num [r98,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide98 {v : Fin 4} (P : PackedInput v) (hm : v=2) (table : Fin 49→ℚ)
    (budget : ((packedExteriorFold P (fun c => c.leading+c.middle) ⟨0,0,1,1,0⟩+packedOriginalFold P (fun c => c.leading+c.middle-1) ⟨-1,0,1,1,0⟩:ℤ):ℚ)≤2*P.scalar 6) : positiveBeta2.Holds (packedPoint P hm table) 98 := by
  subst v
  apply semanticWide98 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta2.tableSlot table (packedBase P rfl))
  change ((((16 : ℚ) * (packedPoint P rfl table 14)) + ((16 : ℚ) * (packedPoint P rfl table 15)) + ((16 : ℚ) * (packedPoint P rfl table 16)) + ((16 : ℚ) * (packedPoint P rfl table 17)) + ((16 : ℚ) * (packedPoint P rfl table 18)) + ((16 : ℚ) * (packedPoint P rfl table 19)) + ((16 : ℚ) * (packedPoint P rfl table 20)) + ((16 : ℚ) * (packedPoint P rfl table 21)) + ((13 : ℚ) * (packedPoint P rfl table 22)) + ((13 : ℚ) * (packedPoint P rfl table 23)) + ((13 : ℚ) * (packedPoint P rfl table 24)) + ((13 : ℚ) * (packedPoint P rfl table 25)) + ((13 : ℚ) * (packedPoint P rfl table 26)) + ((13 : ℚ) * (packedPoint P rfl table 27)) + ((13 : ℚ) * (packedPoint P rfl table 28)) + ((11 : ℚ) * (packedPoint P rfl table 29)) + ((11 : ℚ) * (packedPoint P rfl table 30)) + ((11 : ℚ) * (packedPoint P rfl table 31)) + ((11 : ℚ) * (packedPoint P rfl table 32)) + ((11 : ℚ) * (packedPoint P rfl table 33)) + ((11 : ℚ) * (packedPoint P rfl table 34)) + ((13 : ℚ) * (packedPoint P rfl table 35)) + ((8 : ℚ) * (packedPoint P rfl table 36)) + ((8 : ℚ) * (packedPoint P rfl table 37)) + ((8 : ℚ) * (packedPoint P rfl table 38)) + ((8 : ℚ) * (packedPoint P rfl table 39)) + ((8 : ℚ) * (packedPoint P rfl table 40)) + ((8 : ℚ) * (packedPoint P rfl table 41)) + ((6 : ℚ) * (packedPoint P rfl table 42)) + ((6 : ℚ) * (packedPoint P rfl table 43)) + ((6 : ℚ) * (packedPoint P rfl table 44)) + ((8 : ℚ) * (packedPoint P rfl table 45)) + ((3 : ℚ) * (packedPoint P rfl table 46)) + ((3 : ℚ) * (packedPoint P rfl table 47)) + (packedPoint P rfl table 48) + ((3 : ℚ) * (packedPoint P rfl table 49)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 57)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 58)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 63)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 64)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 69)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 70)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 75)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 76)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 81)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 82)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 87)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 88)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 93)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 94)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 99)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 100)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 105)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 106)) + ((13 : ℚ) * (packedPoint P rfl table 145)) + ((13 : ℚ) * (packedPoint P rfl table 146)) + ((13 : ℚ) * (packedPoint P rfl table 147)) + ((13 : ℚ) * (packedPoint P rfl table 148)) + ((13 : ℚ) * (packedPoint P rfl table 149)) + ((13 : ℚ) * (packedPoint P rfl table 150)) + ((13 : ℚ) * (packedPoint P rfl table 151)) + ((13 : ℚ) * (packedPoint P rfl table 152)) + ((11 : ℚ) * (packedPoint P rfl table 153)) + ((11 : ℚ) * (packedPoint P rfl table 154)) + ((11 : ℚ) * (packedPoint P rfl table 155)) + ((11 : ℚ) * (packedPoint P rfl table 156)) + ((11 : ℚ) * (packedPoint P rfl table 157)) + ((11 : ℚ) * (packedPoint P rfl table 158)) + ((8 : ℚ) * (packedPoint P rfl table 159)) + ((8 : ℚ) * (packedPoint P rfl table 160)) + ((8 : ℚ) * (packedPoint P rfl table 161)) + ((8 : ℚ) * (packedPoint P rfl table 162)) + ((8 : ℚ) * (packedPoint P rfl table 163)) + ((6 : ℚ) * (packedPoint P rfl table 164)) + ((6 : ℚ) * (packedPoint P rfl table 165)) + ((6 : ℚ) * (packedPoint P rfl table 166)) + ((6 : ℚ) * (packedPoint P rfl table 167)) + ((15 : ℚ) * (packedPoint P rfl table 168)) + ((3 : ℚ) * (packedPoint P rfl table 169)) + ((3 : ℚ) * (packedPoint P rfl table 170)) + ((3 : ℚ) * (packedPoint P rfl table 171)) + (packedPoint P rfl table 172) + ((13 : ℚ) * (packedPoint P rfl table 173)) + ((11 : ℚ) * (packedPoint P rfl table 176)) + ((9 : ℚ) * (packedPoint P rfl table 179)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 183)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 181)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 184)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 189)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 187)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 190)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 195)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 193)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 196)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 201)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 199)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 202)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 207)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 205)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 208)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 213)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 211)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 214)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 219)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 217)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 220)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 225)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 223)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 226)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 231)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 229)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 232)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 237)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 235)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 238)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 243)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 241)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 244)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 249)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 247)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 250)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 255)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 253)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 256)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 261)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 259)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 262)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 267)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 265)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 268)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 273)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 271)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 274)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 279)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 277)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 280)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 285)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 283)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 286)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 291)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 289)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 292)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 297)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 295)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 298)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 303)) + (((-1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 301)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 304)) + ((14 : ℚ) * (packedPoint P rfl table 333)) + ((14 : ℚ) * (packedPoint P rfl table 334)) + ((14 : ℚ) * (packedPoint P rfl table 335)) + ((14 : ℚ) * (packedPoint P rfl table 336)) + ((14 : ℚ) * (packedPoint P rfl table 337)) + ((14 : ℚ) * (packedPoint P rfl table 338)) + ((14 : ℚ) * (packedPoint P rfl table 339)) + ((14 : ℚ) * (packedPoint P rfl table 340)) + ((11 : ℚ) * (packedPoint P rfl table 341)) + ((11 : ℚ) * (packedPoint P rfl table 342)) + ((11 : ℚ) * (packedPoint P rfl table 343)) + ((11 : ℚ) * (packedPoint P rfl table 344)) + ((11 : ℚ) * (packedPoint P rfl table 345)) + ((11 : ℚ) * (packedPoint P rfl table 346)) + ((9 : ℚ) * (packedPoint P rfl table 347)) + ((9 : ℚ) * (packedPoint P rfl table 348)) + ((9 : ℚ) * (packedPoint P rfl table 349)) + ((9 : ℚ) * (packedPoint P rfl table 350)) + ((9 : ℚ) * (packedPoint P rfl table 351)) + ((9 : ℚ) * (packedPoint P rfl table 352)) + ((6 : ℚ) * (packedPoint P rfl table 353)) + ((6 : ℚ) * (packedPoint P rfl table 354)) + ((6 : ℚ) * (packedPoint P rfl table 355)) + ((6 : ℚ) * (packedPoint P rfl table 356)) + ((15 : ℚ) * (packedPoint P rfl table 357)) + ((4 : ℚ) * (packedPoint P rfl table 358)) + ((4 : ℚ) * (packedPoint P rfl table 359)) + ((4 : ℚ) * (packedPoint P rfl table 360)) + (packedPoint P rfl table 361) + ((13 : ℚ) * (packedPoint P rfl table 362)) + ((-1 : ℚ) * (packedPoint P rfl table 363)) + ((11 : ℚ) * (packedPoint P rfl table 365)) + ((-1 : ℚ) * (packedPoint P rfl table 366)) + ((9 : ℚ) * (packedPoint P rfl table 368)) + ((-1 : ℚ) * (packedPoint P rfl table 369)) + ((7 : ℚ) * (packedPoint P rfl table 371)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 374)) + ((-1 : ℚ) * (packedPoint P rfl table 372)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 375)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 380)) + ((-1 : ℚ) * (packedPoint P rfl table 378)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 381)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 386)) + ((-1 : ℚ) * (packedPoint P rfl table 384)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 387)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 392)) + ((-1 : ℚ) * (packedPoint P rfl table 390)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 393)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 398)) + ((-1 : ℚ) * (packedPoint P rfl table 396)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 399)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 404)) + ((-1 : ℚ) * (packedPoint P rfl table 402)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 405)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 410)) + ((-1 : ℚ) * (packedPoint P rfl table 408)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 411)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 416)) + ((-1 : ℚ) * (packedPoint P rfl table 414)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 417)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 422)) + ((-1 : ℚ) * (packedPoint P rfl table 420)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 423)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 428)) + ((-1 : ℚ) * (packedPoint P rfl table 426)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 429)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 434)) + ((-1 : ℚ) * (packedPoint P rfl table 432)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 435)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 440)) + ((-1 : ℚ) * (packedPoint P rfl table 438)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 441)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 446)) + ((-1 : ℚ) * (packedPoint P rfl table 444)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 447)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 452)) + ((-1 : ℚ) * (packedPoint P rfl table 450)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 453)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 458)) + ((-1 : ℚ) * (packedPoint P rfl table 456)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 459)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 464)) + ((-1 : ℚ) * (packedPoint P rfl table 462)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 465)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 470)) + ((-1 : ℚ) * (packedPoint P rfl table 468)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 471)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 476)) + ((-1 : ℚ) * (packedPoint P rfl table 474)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 477)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 482)) + ((-1 : ℚ) * (packedPoint P rfl table 480)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 483)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 488)) + ((-1 : ℚ) * (packedPoint P rfl table 486)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 489)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 494)) + ((-1 : ℚ) * (packedPoint P rfl table 492)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 495)) + ((13 : ℚ) * (packedPoint P rfl table 526)) + ((13 : ℚ) * (packedPoint P rfl table 527)) + ((13 : ℚ) * (packedPoint P rfl table 528)) + ((13 : ℚ) * (packedPoint P rfl table 529)) + ((13 : ℚ) * (packedPoint P rfl table 530)) + ((13 : ℚ) * (packedPoint P rfl table 531)) + ((13 : ℚ) * (packedPoint P rfl table 532)) + ((13 : ℚ) * (packedPoint P rfl table 533)) + ((11 : ℚ) * (packedPoint P rfl table 534)) + ((11 : ℚ) * (packedPoint P rfl table 535)) + ((11 : ℚ) * (packedPoint P rfl table 536)) + ((11 : ℚ) * (packedPoint P rfl table 537)) + ((11 : ℚ) * (packedPoint P rfl table 538)) + ((11 : ℚ) * (packedPoint P rfl table 539)) + ((8 : ℚ) * (packedPoint P rfl table 540)) + ((8 : ℚ) * (packedPoint P rfl table 541)) + ((8 : ℚ) * (packedPoint P rfl table 542)) + ((8 : ℚ) * (packedPoint P rfl table 543)) + ((8 : ℚ) * (packedPoint P rfl table 544)) + ((6 : ℚ) * (packedPoint P rfl table 545)) + ((6 : ℚ) * (packedPoint P rfl table 546)) + ((6 : ℚ) * (packedPoint P rfl table 547)) + ((6 : ℚ) * (packedPoint P rfl table 548)) + ((15 : ℚ) * (packedPoint P rfl table 549)) + ((3 : ℚ) * (packedPoint P rfl table 550)) + ((3 : ℚ) * (packedPoint P rfl table 551)) + ((3 : ℚ) * (packedPoint P rfl table 552)) + (packedPoint P rfl table 553) + ((13 : ℚ) * (packedPoint P rfl table 554)) + ((-1 : ℚ) * (packedPoint P rfl table 555)) + ((11 : ℚ) * (packedPoint P rfl table 557)) + ((-1 : ℚ) * (packedPoint P rfl table 558)) + ((9 : ℚ) * (packedPoint P rfl table 560)) + ((-1 : ℚ) * (packedPoint P rfl table 561)) + ((7 : ℚ) * (packedPoint P rfl table 563)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 566)) + ((-1 : ℚ) * (packedPoint P rfl table 564)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 567)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 572)) + ((-1 : ℚ) * (packedPoint P rfl table 570)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 573)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 578)) + ((-1 : ℚ) * (packedPoint P rfl table 576)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 579)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 584)) + ((-1 : ℚ) * (packedPoint P rfl table 582)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 585)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 590)) + ((-1 : ℚ) * (packedPoint P rfl table 588)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 591)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 596)) + ((-1 : ℚ) * (packedPoint P rfl table 594)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 597)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 602)) + ((-1 : ℚ) * (packedPoint P rfl table 600)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 603)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 608)) + ((-1 : ℚ) * (packedPoint P rfl table 606)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 609)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 614)) + ((-1 : ℚ) * (packedPoint P rfl table 612)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 615)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 620)) + ((-1 : ℚ) * (packedPoint P rfl table 618)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 621)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 626)) + ((-1 : ℚ) * (packedPoint P rfl table 624)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 627)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 632)) + ((-1 : ℚ) * (packedPoint P rfl table 630)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 633)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 638)) + ((-1 : ℚ) * (packedPoint P rfl table 636)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 639)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 644)) + ((-1 : ℚ) * (packedPoint P rfl table 642)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 645)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 650)) + ((-1 : ℚ) * (packedPoint P rfl table 648)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 651)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 656)) + ((-1 : ℚ) * (packedPoint P rfl table 654)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 657)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 662)) + ((-1 : ℚ) * (packedPoint P rfl table 660)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 663)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 668)) + ((-1 : ℚ) * (packedPoint P rfl table 666)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 669)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 674)) + ((-1 : ℚ) * (packedPoint P rfl table 672)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 675)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 680)) + ((-1 : ℚ) * (packedPoint P rfl table 678)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 681)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 686)) + ((-1 : ℚ) * (packedPoint P rfl table 684)) + (((1 : ℚ) / (2 : ℚ)) * (packedPoint P rfl table 687))) ≤ (packedPoint P rfl table 6))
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
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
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
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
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
  have at597 : packedPoint P rfl table 597=((P.originalBucket .largeOrder 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=597 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (597:ℕ)≠0),dite_eq_right none]
    rfl
  have at591 : packedPoint P rfl table 591=((P.originalBucket .highPole 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=591 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (591:ℕ)≠0),dite_eq_right none]
    rfl
  have at585 : packedPoint P rfl table 585=((P.originalBucket .remainder 2 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=585 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (585:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=((P.originalBucket .largeOrder 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=((P.originalBucket .highPole 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=((P.originalBucket .remainder 2 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=((P.originalBucket .largeOrder 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at627 : packedPoint P rfl table 627=((P.originalBucket .highPole 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=627 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (627:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=((P.originalBucket .remainder 2 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=((P.originalBucket .largeOrder 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=((P.originalBucket .highPole 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=((P.originalBucket .remainder 2 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=((P.originalBucket .largeOrder 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=((P.originalBucket .highPole 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=((P.originalBucket .remainder 2 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=((P.originalBucket .largeOrder 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=((P.originalBucket .highPole 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=((P.originalBucket .remainder 2 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at579 : packedPoint P rfl table 579=((P.originalBucket .largeOrder 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=579 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (579:ℕ)≠0),dite_eq_right none]
    rfl
  have at573 : packedPoint P rfl table 573=((P.originalBucket .highPole 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=573 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (573:ℕ)≠0),dite_eq_right none]
    rfl
  have at567 : packedPoint P rfl table 567=((P.originalBucket .remainder 2 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=567 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (567:ℕ)≠0),dite_eq_right none]
    rfl
  have at214 : packedPoint P rfl table 214=((P.originalBucket .largeOrder 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=214 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (214:ℕ)≠0),dite_eq_right none]
    rfl
  have at208 : packedPoint P rfl table 208=((P.originalBucket .highPole 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=208 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (208:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=((P.originalBucket .remainder 0 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=((P.originalBucket .largeOrder 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=((P.originalBucket .highPole 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=((P.originalBucket .remainder 0 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=((P.originalBucket .largeOrder 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=((P.originalBucket .highPole 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=((P.originalBucket .remainder 0 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=((P.originalBucket .largeOrder 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=((P.originalBucket .highPole 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=((P.originalBucket .remainder 0 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at268 : packedPoint P rfl table 268=((P.originalBucket .largeOrder 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=268 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (268:ℕ)≠0),dite_eq_right none]
    rfl
  have at262 : packedPoint P rfl table 262=((P.originalBucket .highPole 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=262 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (262:ℕ)≠0),dite_eq_right none]
    rfl
  have at256 : packedPoint P rfl table 256=((P.originalBucket .remainder 0 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=256 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (256:ℕ)≠0),dite_eq_right none]
    rfl
  have at286 : packedPoint P rfl table 286=((P.originalBucket .largeOrder 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=286 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (286:ℕ)≠0),dite_eq_right none]
    rfl
  have at280 : packedPoint P rfl table 280=((P.originalBucket .highPole 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=280 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (280:ℕ)≠0),dite_eq_right none]
    rfl
  have at274 : packedPoint P rfl table 274=((P.originalBucket .remainder 0 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=274 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (274:ℕ)≠0),dite_eq_right none]
    rfl
  have at304 : packedPoint P rfl table 304=((P.originalBucket .largeOrder 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=304 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (304:ℕ)≠0),dite_eq_right none]
    rfl
  have at298 : packedPoint P rfl table 298=((P.originalBucket .highPole 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=298 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (298:ℕ)≠0),dite_eq_right none]
    rfl
  have at292 : packedPoint P rfl table 292=((P.originalBucket .remainder 0 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=292 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (292:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=((P.originalBucket .largeOrder 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at399 : packedPoint P rfl table 399=((P.originalBucket .highPole 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=399 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (399:ℕ)≠0),dite_eq_right none]
    rfl
  have at393 : packedPoint P rfl table 393=((P.originalBucket .remainder 1 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=393 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (393:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=((P.originalBucket .largeOrder 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=((P.originalBucket .highPole 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=((P.originalBucket .remainder 1 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at387 : packedPoint P rfl table 387=((P.originalBucket .largeOrder 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=387 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (387:ℕ)≠0),dite_eq_right none]
    rfl
  have at381 : packedPoint P rfl table 381=((P.originalBucket .highPole 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=381 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (381:ℕ)≠0),dite_eq_right none]
    rfl
  have at375 : packedPoint P rfl table 375=((P.originalBucket .remainder 1 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=375 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (375:ℕ)≠0),dite_eq_right none]
    rfl
  have at441 : packedPoint P rfl table 441=((P.originalBucket .largeOrder 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=441 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (441:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=((P.originalBucket .highPole 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=((P.originalBucket .remainder 1 3).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=((P.originalBucket .largeOrder 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=((P.originalBucket .highPole 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=((P.originalBucket .remainder 1 4).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=((P.originalBucket .largeOrder 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=((P.originalBucket .highPole 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=((P.originalBucket .remainder 1 5).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=((P.originalBucket .largeOrder 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=((P.originalBucket .highPole 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=((P.originalBucket .remainder 1 6).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at70 : packedPoint P rfl table 70=((P.exteriorBucket .largeOrder 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=70 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (70:ℕ)≠0),dite_eq_right none]
    rfl
  have at88 : packedPoint P rfl table 88=((P.exteriorBucket .largeOrder 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=88 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (88:ℕ)≠0),dite_eq_right none]
    rfl
  have at106 : packedPoint P rfl table 106=((P.exteriorBucket .largeOrder 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=106 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (106:ℕ)≠0),dite_eq_right none]
    rfl
  have at64 : packedPoint P rfl table 64=((P.exteriorBucket .highPole 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=64 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (64:ℕ)≠0),dite_eq_right none]
    rfl
  have at82 : packedPoint P rfl table 82=((P.exteriorBucket .highPole 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=82 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (82:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=((P.exteriorBucket .highPole 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at58 : packedPoint P rfl table 58=((P.exteriorBucket .remainder 0).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=58 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (58:ℕ)≠0),dite_eq_right none]
    rfl
  have at76 : packedPoint P rfl table 76=((P.exteriorBucket .remainder 1).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=76 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (76:ℕ)≠0),dite_eq_right none]
    rfl
  have at94 : packedPoint P rfl table 94=((P.exteriorBucket .remainder 2).middle:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=94 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (94:ℕ)≠0),dite_eq_right none]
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
  have at6 : packedPoint P rfl table 6=P.scalar 6 := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=6 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (6:ℕ)≠0),dite_eq_right none]
    rfl
  have at596 : packedPoint P rfl table 596=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=596 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (596:ℕ)≠0),dite_eq_right none]
    rfl
  have at590 : packedPoint P rfl table 590=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=590 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (590:ℕ)≠0),dite_eq_right none]
    rfl
  have at584 : packedPoint P rfl table 584=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=584 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (584:ℕ)≠0),dite_eq_right none]
    rfl
  have at614 : packedPoint P rfl table 614=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=614 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (614:ℕ)≠0),dite_eq_right none]
    rfl
  have at608 : packedPoint P rfl table 608=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=608 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (608:ℕ)≠0),dite_eq_right none]
    rfl
  have at602 : packedPoint P rfl table 602=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=602 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (602:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at626 : packedPoint P rfl table 626=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=626 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (626:ℕ)≠0),dite_eq_right none]
    rfl
  have at620 : packedPoint P rfl table 620=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=620 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (620:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at578 : packedPoint P rfl table 578=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=578 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (578:ℕ)≠0),dite_eq_right none]
    rfl
  have at572 : packedPoint P rfl table 572=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=572 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (572:ℕ)≠0),dite_eq_right none]
    rfl
  have at566 : packedPoint P rfl table 566=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=566 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (566:ℕ)≠0),dite_eq_right none]
    rfl
  have at213 : packedPoint P rfl table 213=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=213 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (213:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at183 : packedPoint P rfl table 183=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=183 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (183:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at267 : packedPoint P rfl table 267=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=267 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (267:ℕ)≠0),dite_eq_right none]
    rfl
  have at261 : packedPoint P rfl table 261=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=261 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (261:ℕ)≠0),dite_eq_right none]
    rfl
  have at255 : packedPoint P rfl table 255=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=255 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (255:ℕ)≠0),dite_eq_right none]
    rfl
  have at285 : packedPoint P rfl table 285=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=285 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (285:ℕ)≠0),dite_eq_right none]
    rfl
  have at279 : packedPoint P rfl table 279=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=279 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (279:ℕ)≠0),dite_eq_right none]
    rfl
  have at273 : packedPoint P rfl table 273=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=273 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (273:ℕ)≠0),dite_eq_right none]
    rfl
  have at303 : packedPoint P rfl table 303=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=303 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (303:ℕ)≠0),dite_eq_right none]
    rfl
  have at297 : packedPoint P rfl table 297=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=297 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (297:ℕ)≠0),dite_eq_right none]
    rfl
  have at291 : packedPoint P rfl table 291=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=291 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (291:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at398 : packedPoint P rfl table 398=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=398 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (398:ℕ)≠0),dite_eq_right none]
    rfl
  have at392 : packedPoint P rfl table 392=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=392 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (392:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at386 : packedPoint P rfl table 386=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=386 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (386:ℕ)≠0),dite_eq_right none]
    rfl
  have at380 : packedPoint P rfl table 380=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=380 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (380:ℕ)≠0),dite_eq_right none]
    rfl
  have at374 : packedPoint P rfl table 374=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=374 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (374:ℕ)≠0),dite_eq_right none]
    rfl
  have at440 : packedPoint P rfl table 440=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=440 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (440:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at69 : packedPoint P rfl table 69=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=69 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (69:ℕ)≠0),dite_eq_right none]
    rfl
  have at87 : packedPoint P rfl table 87=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=87 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (87:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at63 : packedPoint P rfl table 63=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=63 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (63:ℕ)≠0),dite_eq_right none]
    rfl
  have at81 : packedPoint P rfl table 81=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=81 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (81:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at57 : packedPoint P rfl table 57=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=57 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (57:ℕ)≠0),dite_eq_right none]
    rfl
  have at75 : packedPoint P rfl table 75=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=75 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (75:ℕ)≠0),dite_eq_right none]
    rfl
  have at93 : packedPoint P rfl table 93=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta2.tableSlot k=93 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta2.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (93:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at526,at527,at536,at537,at538,at539,at540,at541,at542,at543,at544,at545,at528,at546,at547,at548,at549,at550,at551,at552,at553,at554,at555,at529,at557,at558,at560,at561,at563,at530,at531,at532,at533,at534,at535,at145,at146,at155,at156,at157,at158,at159,at160,at161,at162,at163,at164,at147,at165,at166,at167,at168,at169,at170,at171,at172,at173,at148,at176,at179,at149,at150,at151,at152,at153,at154,at333,at334,at343,at344,at345,at346,at347,at348,at349,at350,at351,at352,at335,at353,at354,at355,at356,at357,at358,at359,at360,at361,at362,at336,at363,at365,at366,at368,at369,at371,at337,at338,at339,at340,at341,at342,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at36,at37,at38,at39,at40,at41,at42,at43,at17,at44,at45,at46,at47,at48,at49,at18,at19,at20,at21,at22,at23,at597,at591,at585,at615,at609,at603,at633,at627,at621,at651,at645,at639,at669,at663,at657,at687,at681,at675,at579,at573,at567,at214,at208,at202,at232,at226,at220,at196,at190,at184,at250,at244,at238,at268,at262,at256,at286,at280,at274,at304,at298,at292,at405,at399,at393,at423,at417,at411,at387,at381,at375,at441,at435,at429,at459,at453,at447,at477,at471,at465,at495,at489,at483,at70,at88,at106,at64,at82,at100,at58,at76,at94,at594,at588,at582,at612,at606,at600,at630,at624,at618,at648,at642,at636,at666,at660,at654,at684,at678,at672,at576,at570,at564,at211,at205,at199,at229,at223,at217,at193,at187,at181,at247,at241,at235,at265,at259,at253,at283,at277,at271,at301,at295,at289,at402,at396,at390,at420,at414,at408,at384,at378,at372,at438,at432,at426,at456,at450,at444,at474,at468,at462,at492,at486,at480,at6,at596,at590,at584,at614,at608,at602,at632,at626,at620,at650,at644,at638,at668,at662,at656,at686,at680,at674,at578,at572,at566,at213,at207,at201,at231,at225,at219,at195,at189,at183,at249,at243,at237,at267,at261,at255,at285,at279,at273,at303,at297,at291,at404,at398,at392,at422,at416,at410,at386,at380,at374,at440,at434,at428,at458,at452,at446,at476,at470,at464,at494,at488,at482,at69,at87,at105,at63,at81,at99,at57,at75,at93]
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
