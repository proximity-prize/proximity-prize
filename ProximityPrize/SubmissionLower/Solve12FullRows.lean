import ProximityPrize.SubmissionLower.Solve12RateTable

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

namespace Koala6979.Solve12.Retarget

open K1_13 (Shape)

def fullRuleTable (x : Shape) : Rule :=
  match x.b,x.j,x.t with
  | 31,6,2 => .exceptional
  | 32,6,2 => .individual 12 1005
  | 33,6,2 => .individual 12 974
  | 34,6,2 => .individual 12 945
  | 35,6,2 => .individual 13 918
  | 36,6,2 => .individual 13 893
  | 37,6,2 => .individual 13 869
  | 21,9,3 => .exceptional
  | 4,12,4 => .individual 14 1080
  | 5,12,4 => .individual 14 1080
  | 6,12,4 => .individual 14 1080
  | 7,12,4 => .individual 14 1080
  | 199,30,10 => .volume 475 486
  | 200,30,10 => .volume 475 485
  | 201,30,10 => .volume 475 485
  | 202,30,10 => .volume 475 484
  | 203,30,10 => .volume 475 483
  | 204,30,10 => .volume 475 482
  | 205,30,10 => .volume 475 481
  | 180,33,11 => .volume 460 503
  | 181,33,11 => .volume 460 502
  | 182,33,11 => .volume 469 501
  | 183,33,11 => .volume 471 500
  | 184,33,11 => .volume 472 499
  | 185,33,11 => .volume 472 498
  | 186,33,11 => .volume 473 497
  | 187,33,11 => .volume 473 496
  | 188,33,11 => .volume 474 496
  | 189,33,11 => .volume 474 495
  | 190,33,11 => .volume 474 494
  | 182,34,11 => .volume 469 501
  | 183,34,11 => .volume 471 500
  | 184,34,11 => .volume 472 499
  | 185,34,11 => .volume 472 498
  | 164,36,12 => .volume 457 521
  | 165,36,12 => .volume 458 519
  | 166,36,12 => .volume 459 518
  | 167,36,12 => .volume 460 517
  | 168,36,12 => .volume 461 516
  | 169,36,12 => .volume 462 515
  | 170,36,12 => .volume 462 514
  | 171,36,12 => .volume 462 513
  | 172,36,12 => .volume 462 511
  | 173,36,12 => .volume 462 510
  | 174,36,12 => .volume 462 509
  | 175,36,12 => .volume 462 508
  | 166,37,12 => .volume 461 518
  | 167,37,12 => .volume 462 517
  | 168,37,12 => .volume 462 516
  | 169,37,12 => .volume 463 515
  | 170,37,12 => .volume 463 514
  | 151,39,13 => .volume 448 537
  | 152,39,13 => .volume 450 536
  | 153,39,13 => .volume 451 535
  | 154,39,13 => .volume 452 533
  | 155,39,13 => .volume 453 532
  | 156,39,13 => .volume 454 531
  | 157,39,13 => .volume 455 529
  | 158,39,13 => .volume 456 528
  | 159,39,13 => .volume 457 527
  | 160,39,13 => .volume 458 526
  | 152,40,13 => .volume 452 536
  | 153,40,13 => .volume 453 535
  | 154,40,13 => .volume 454 533
  | 155,40,13 => .volume 455 532
  | 140,42,14 => .volume 444 554
  | 141,42,14 => .volume 445 553
  | 142,42,14 => .volume 447 551
  | 143,42,14 => .volume 448 549
  | 144,42,14 => .volume 449 548
  | 145,42,14 => .volume 450 546
  | 130,45,15 => .volume 444 572
  | 21,63,21 => .volume 458 530
  | 22,63,21 => .volume 458 530
  | 23,63,21 => .volume 459 530
  | 24,63,21 => .volume 459 530
  | 25,63,21 => .volume 459 530
  | 26,63,21 => .volume 459 530
  | 27,63,21 => .volume 459 530
  | 28,63,21 => .volume 460 530
  | 29,63,21 => .volume 460 530
  | 30,63,21 => .volume 460 530
  | 31,63,21 => .volume 460 530
  | 32,63,21 => .volume 460 530
  | 33,63,21 => .volume 460 530
  | 34,63,21 => .volume 461 530
  | 22,64,21 => .volume 461 530
  | 23,64,21 => .volume 461 530
  | 24,64,21 => .volume 461 530
  | 25,64,21 => .volume 461 530
  | 26,64,21 => .volume 462 530
  | 27,64,21 => .volume 462 530
  | 28,64,21 => .volume 462 530
  | 29,64,21 => .volume 462 530
  | 30,64,21 => .volume 462 530
  | 31,64,21 => .volume 462 530
  | 32,64,21 => .volume 462 530
  | 33,64,21 => .volume 463 530
  | 22,65,21 => .volume 463 530
  | 23,65,19 => .volume 463 539
  | 23,65,20 => .volume 463 539
  | 23,65,21 => .volume 463 530
  | 24,65,21 => .volume 463 530
  | 25,65,21 => .volume 464 530
  | 26,65,21 => .volume 464 530
  | 27,65,21 => .volume 464 530
  | 28,65,21 => .volume 464 530
  | 29,65,21 => .volume 464 530
  | 30,65,21 => .volume 464 530
  | 22,66,22 => .volume 465 521
  | 23,66,20 => .volume 465 535
  | 23,66,21 => .volume 465 530
  | 23,66,22 => .volume 465 521
  | 24,66,18 => .volume 465 535
  | 24,66,19 => .volume 465 535
  | 24,66,20 => .volume 465 535
  | 24,66,21 => .volume 465 530
  | 24,66,22 => .volume 465 521
  | 25,66,16 => .volume 465 535
  | 25,66,17 => .volume 465 535
  | 25,66,18 => .volume 465 535
  | 25,66,19 => .volume 465 535
  | 25,66,20 => .volume 465 535
  | 25,66,21 => .volume 465 530
  | 25,66,22 => .volume 465 521
  | _,_,_ => .plain

-- Limit the exceptional branch to the two cases with an auxiliary proof.
-- The numerical row checker sees the guarded rule.
def guardFull (x : Shape) : Rule → Rule
  | .exceptional =>
    if x = ⟨31,6,2⟩ ∨ x = ⟨21,9,3⟩ then .exceptional else .plain
  | r => r

def fullRule (x : Shape) : Rule := guardFull x (fullRuleTable x)

def fullPlan : Plan := ⟨356,326,32160,⟨722190554768511590400,3846313341650432490689,47225989108546560000⟩,⟨0,0,0⟩,0,10⟩

private theorem fullPlanRow2 : ∀ b : Fin 345, row fullPlan fullRule (b.val+1) 2 := by
  decide +kernel

private theorem fullPlanRow3 : ∀ b : Fin 340, row fullPlan fullRule (b.val+1) 3 := by
  decide +kernel

private theorem fullPlanRow4 : ∀ b : Fin 335, row fullPlan fullRule (b.val+1) 4 := by
  decide +kernel

private theorem fullPlanRow5 : ∀ b : Fin 330, row fullPlan fullRule (b.val+1) 5 := by
  decide +kernel

private theorem fullPlanRow6 : ∀ b : Fin 325, row fullPlan fullRule (b.val+1) 6 := by
  decide +kernel

private theorem fullPlanRow7 : ∀ b : Fin 320, row fullPlan fullRule (b.val+1) 7 := by
  decide +kernel

private theorem fullPlanRow8 : ∀ b : Fin 315, row fullPlan fullRule (b.val+1) 8 := by
  decide +kernel

private theorem fullPlanRow9 : ∀ b : Fin 310, row fullPlan fullRule (b.val+1) 9 := by
  decide +kernel

private theorem fullPlanRow10 : ∀ b : Fin 305, row fullPlan fullRule (b.val+1) 10 := by
  decide +kernel

private theorem fullPlanRow11 : ∀ b : Fin 300, row fullPlan fullRule (b.val+1) 11 := by
  decide +kernel

private theorem fullPlanRow12 : ∀ b : Fin 295, row fullPlan fullRule (b.val+1) 12 := by
  decide +kernel

private theorem fullPlanRow13 : ∀ b : Fin 290, row fullPlan fullRule (b.val+1) 13 := by
  decide +kernel

private theorem fullPlanRow14 : ∀ b : Fin 285, row fullPlan fullRule (b.val+1) 14 := by
  decide +kernel

private theorem fullPlanRow15 : ∀ b : Fin 280, row fullPlan fullRule (b.val+1) 15 := by
  decide +kernel

private theorem fullPlanRow16 : ∀ b : Fin 275, row fullPlan fullRule (b.val+1) 16 := by
  decide +kernel

private theorem fullPlanRow17 : ∀ b : Fin 270, row fullPlan fullRule (b.val+1) 17 := by
  decide +kernel

private theorem fullPlanRow18 : ∀ b : Fin 265, row fullPlan fullRule (b.val+1) 18 := by
  decide +kernel

private theorem fullPlanRow19 : ∀ b : Fin 260, row fullPlan fullRule (b.val+1) 19 := by
  decide +kernel

private theorem fullPlanRow20 : ∀ b : Fin 255, row fullPlan fullRule (b.val+1) 20 := by
  decide +kernel

private theorem fullPlanRow21 : ∀ b : Fin 250, row fullPlan fullRule (b.val+1) 21 := by
  decide +kernel

private theorem fullPlanRow22 : ∀ b : Fin 245, row fullPlan fullRule (b.val+1) 22 := by
  decide +kernel

private theorem fullPlanRow23 : ∀ b : Fin 240, row fullPlan fullRule (b.val+1) 23 := by
  decide +kernel

private theorem fullPlanRow24 : ∀ b : Fin 235, row fullPlan fullRule (b.val+1) 24 := by
  decide +kernel

private theorem fullPlanRow25 : ∀ b : Fin 230, row fullPlan fullRule (b.val+1) 25 := by
  decide +kernel

private theorem fullPlanRow26 : ∀ b : Fin 225, row fullPlan fullRule (b.val+1) 26 := by
  decide +kernel

private theorem fullPlanRow27 : ∀ b : Fin 220, row fullPlan fullRule (b.val+1) 27 := by
  decide +kernel

private theorem fullPlanRow28 : ∀ b : Fin 215, row fullPlan fullRule (b.val+1) 28 := by
  decide +kernel

private theorem fullPlanRow29 : ∀ b : Fin 210, row fullPlan fullRule (b.val+1) 29 := by
  decide +kernel

private theorem fullPlanRow30 : ∀ b : Fin 205, row fullPlan fullRule (b.val+1) 30 := by
  decide +kernel

private theorem fullPlanRow31 : ∀ b : Fin 200, row fullPlan fullRule (b.val+1) 31 := by
  decide +kernel

private theorem fullPlanRow32 : ∀ b : Fin 195, row fullPlan fullRule (b.val+1) 32 := by
  decide +kernel

private theorem fullPlanRow33 : ∀ b : Fin 190, row fullPlan fullRule (b.val+1) 33 := by
  decide +kernel

private theorem fullPlanRow34 : ∀ b : Fin 185, row fullPlan fullRule (b.val+1) 34 := by
  decide +kernel

private theorem fullPlanRow35 : ∀ b : Fin 180, row fullPlan fullRule (b.val+1) 35 := by
  decide +kernel

private theorem fullPlanRow36 : ∀ b : Fin 175, row fullPlan fullRule (b.val+1) 36 := by
  decide +kernel

private theorem fullPlanRow37 : ∀ b : Fin 170, row fullPlan fullRule (b.val+1) 37 := by
  decide +kernel

private theorem fullPlanRow38 : ∀ b : Fin 165, row fullPlan fullRule (b.val+1) 38 := by
  decide +kernel

private theorem fullPlanRow39 : ∀ b : Fin 160, row fullPlan fullRule (b.val+1) 39 := by
  decide +kernel

private theorem fullPlanRow40 : ∀ b : Fin 155, row fullPlan fullRule (b.val+1) 40 := by
  decide +kernel

private theorem fullPlanRow41 : ∀ b : Fin 150, row fullPlan fullRule (b.val+1) 41 := by
  decide +kernel

private theorem fullPlanRow42 : ∀ b : Fin 145, row fullPlan fullRule (b.val+1) 42 := by
  decide +kernel

private theorem fullPlanRow43 : ∀ b : Fin 140, row fullPlan fullRule (b.val+1) 43 := by
  decide +kernel

private theorem fullPlanRow44 : ∀ b : Fin 135, row fullPlan fullRule (b.val+1) 44 := by
  decide +kernel

private theorem fullPlanRow45 : ∀ b : Fin 130, row fullPlan fullRule (b.val+1) 45 := by
  decide +kernel

private theorem fullPlanRow46 : ∀ b : Fin 125, row fullPlan fullRule (b.val+1) 46 := by
  decide +kernel

private theorem fullPlanRow47 : ∀ b : Fin 120, row fullPlan fullRule (b.val+1) 47 := by
  decide +kernel

private theorem fullPlanRow48 : ∀ b : Fin 115, row fullPlan fullRule (b.val+1) 48 := by
  decide +kernel

private theorem fullPlanRow49 : ∀ b : Fin 110, row fullPlan fullRule (b.val+1) 49 := by
  decide +kernel

private theorem fullPlanRow50 : ∀ b : Fin 105, row fullPlan fullRule (b.val+1) 50 := by
  decide +kernel

private theorem fullPlanRow51 : ∀ b : Fin 100, row fullPlan fullRule (b.val+1) 51 := by
  decide +kernel

private theorem fullPlanRow52 : ∀ b : Fin 95, row fullPlan fullRule (b.val+1) 52 := by
  decide +kernel

private theorem fullPlanRow53 : ∀ b : Fin 90, row fullPlan fullRule (b.val+1) 53 := by
  decide +kernel

private theorem fullPlanRow54 : ∀ b : Fin 85, row fullPlan fullRule (b.val+1) 54 := by
  decide +kernel

private theorem fullPlanRow55 : ∀ b : Fin 80, row fullPlan fullRule (b.val+1) 55 := by
  decide +kernel

private theorem fullPlanRow56 : ∀ b : Fin 75, row fullPlan fullRule (b.val+1) 56 := by
  decide +kernel

private theorem fullPlanRow57 : ∀ b : Fin 70, row fullPlan fullRule (b.val+1) 57 := by
  decide +kernel

private theorem fullPlanRow58 : ∀ b : Fin 65, row fullPlan fullRule (b.val+1) 58 := by
  decide +kernel

private theorem fullPlanRow59 : ∀ b : Fin 60, row fullPlan fullRule (b.val+1) 59 := by
  decide +kernel

private theorem fullPlanRow60 : ∀ b : Fin 55, row fullPlan fullRule (b.val+1) 60 := by
  decide +kernel

private theorem fullPlanRow61 : ∀ b : Fin 50, row fullPlan fullRule (b.val+1) 61 := by
  decide +kernel

private theorem fullPlanRow62 : ∀ b : Fin 45, row fullPlan fullRule (b.val+1) 62 := by
  decide +kernel

private theorem fullPlanRow63 : ∀ b : Fin 40, row fullPlan fullRule (b.val+1) 63 := by
  decide +kernel

private theorem fullPlanRow64 : ∀ b : Fin 35, row fullPlan fullRule (b.val+1) 64 := by
  decide +kernel

private theorem fullPlanRow65 : ∀ b : Fin 30, row fullPlan fullRule (b.val+1) 65 := by
  decide +kernel

private theorem fullPlanRow66 : ∀ b : Fin 25, row fullPlan fullRule (b.val+1) 66 := by
  decide +kernel

private theorem fullPlanRow67 : ∀ b : Fin 20, row fullPlan fullRule (b.val+1) 67 := by
  decide +kernel

private theorem fullPlanRow68 : ∀ b : Fin 15, row fullPlan fullRule (b.val+1) 68 := by
  decide +kernel

private theorem fullPlanRow69 : ∀ b : Fin 10, row fullPlan fullRule (b.val+1) 69 := by
  decide +kernel

private theorem fullPlanRow70 : ∀ b : Fin 5, row fullPlan fullRule (b.val+1) 70 := by
  decide +kernel

theorem fullPlanRows (b j : ℕ) (hb : 1 ≤ b) (hj : 2 ≤ j)
    (hw : b+5*j < fullPlan.m) : row fullPlan fullRule b j := by
  change b+5*j < 356 at hw
  have hj' : j ≤ 70 := by omega
  interval_cases j
  · simpa only [show b-1+1 = b by omega] using fullPlanRow2 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow3 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow4 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow5 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow6 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow7 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow8 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow9 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow10 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow11 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow12 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow13 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow14 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow15 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow16 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow17 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow18 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow19 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow20 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow21 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow22 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow23 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow24 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow25 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow26 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow27 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow28 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow29 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow30 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow31 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow32 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow33 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow34 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow35 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow36 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow37 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow38 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow39 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow40 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow41 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow42 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow43 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow44 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow45 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow46 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow47 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow48 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow49 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow50 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow51 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow52 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow53 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow54 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow55 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow56 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow57 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow58 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow59 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow60 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow61 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow62 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow63 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow64 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow65 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow66 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow67 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow68 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow69 ⟨b-1,by omega⟩
  · simpa only [show b-1+1 = b by omega] using fullPlanRow70 ⟨b-1,by omega⟩

end Koala6979.Solve12.Retarget
