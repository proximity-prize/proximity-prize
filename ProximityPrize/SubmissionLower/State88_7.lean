import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book7_20:Plan:=pref 20 7 81 42 12 166769452945016304
private theorem ubook7_201:Covers book7_20 1 3 11 5:=
  checked 14 3761238634635949 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_202:Covers book7_20 1 6 11 7:=
  checked 113 1427025821396480 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_203:Covers book7_20 1 3 11 7:=
  byIndex 5 ubook7_201 ubook7_202
private theorem ubook7_204:Covers book7_20 12 3 21 7:=
  checked 87 3606686153534963 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_205:Covers book7_20 1 3 21 7:=
  byTotal 11 ubook7_203 ubook7_204
private theorem ubook7_206:Covers book7_20 1 8 21 12:=
  checked 156 7165698869431358 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_207:Covers book7_20 1 3 21 12:=
  byIndex 7 ubook7_205 ubook7_206
private theorem ubook7_208:Covers book7_20 22 3 41 7:=
  checked 142 4125173242229421 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_209:Covers book7_20 22 8 41 12:=
  checked 201 10307423568800637 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2010:Covers book7_20 22 3 41 12:=
  byIndex 7 ubook7_208 ubook7_209
private theorem ubook7_2011:Covers book7_20 1 3 41 12:=
  byTotal 21 ubook7_207 ubook7_2010
private theorem ubook7_2012:Covers book7_20 1 13 41 22:=
  checked 207 32447263756079109 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2013:Covers book7_20 1 3 41 22:=
  byIndex 12 ubook7_2011 ubook7_2012
private theorem ubook7_2014:Covers book7_20 42 3 61 7:=
  checked 194 4341832453839786 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2015:Covers book7_20 42 8 61 12:=
  checked 223 13530896926762896 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2016:Covers book7_20 42 3 61 12:=
  byIndex 7 ubook7_2014 ubook7_2015
private theorem ubook7_2017:Covers book7_20 62 3 81 7:=
  checked 219 5028860785060687 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2018:Covers book7_20 62 8 81 12:=
  checked 236 16778884824275471 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2019:Covers book7_20 62 3 81 12:=
  byIndex 7 ubook7_2017 ubook7_2018
private theorem ubook7_2020:Covers book7_20 42 3 81 12:=
  byTotal 61 ubook7_2016 ubook7_2019
private theorem ubook7_2021:Covers book7_20 42 13 61 22:=
  checked 239 40259681949691937 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2022:Covers book7_20 62 13 81 22:=
  checked 247 51037566137180045 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2023:Covers book7_20 42 13 81 22:=
  byTotal 61 ubook7_2021 ubook7_2022
private theorem ubook7_2024:Covers book7_20 42 3 81 22:=
  byIndex 12 ubook7_2020 ubook7_2023
private theorem ubook7_2025:Covers book7_20 1 3 81 22:=
  byTotal 41 ubook7_2013 ubook7_2024
private theorem ubook7_2026:Covers book7_20 1 23 41 32:=
  checked 242 57619219721762148 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2027:Covers book7_20 1 33 41 42:=
  checked 257 95638128937202248 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2028:Covers book7_20 1 23 41 42:=
  byIndex 32 ubook7_2026 ubook7_2027
private theorem ubook7_2029:Covers book7_20 42 23 61 32:=
  checked 255 78648560703459021 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2030:Covers book7_20 62 23 81 27:=
  checked 259 78093895664384817 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2031:Covers book7_20 62 28 81 32:=
  checked 263 99446073142085628 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2032:Covers book7_20 62 23 81 32:=
  byIndex 27 ubook7_2030 ubook7_2031
private theorem ubook7_2033:Covers book7_20 42 23 81 32:=
  byTotal 61 ubook7_2029 ubook7_2032
private theorem ubook7_2034:Covers book7_20 42 33 61 37:=
  checked 263 107776923521287882 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2035:Covers book7_20 42 38 61 42:=
  checked 266 129630323280447076 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2036:Covers book7_20 42 33 61 42:=
  byIndex 37 ubook7_2034 ubook7_2035
private theorem ubook7_2037:Covers book7_20 62 33 71 37:=
  checked 266 122695387833956815 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2038:Covers book7_20 72 33 81 35:=
  checked 267 118312647250411840 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2039:Covers book7_20 72 36 81 37:=
  checked 268 137825832429569423 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2040:Covers book7_20 72 33 81 37:=
  byIndex 35 ubook7_2038 ubook7_2039
private theorem ubook7_2041:Covers book7_20 62 33 81 37:=
  byTotal 71 ubook7_2037 ubook7_2040
private theorem ubook7_2042:Covers book7_20 62 38 71 42:=
  checked 268 148121797183136757 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2043:Covers book7_20 72 38 81 40:=
  checked 269 150337241540597793 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2044:Covers book7_20 72 41 76 42:=
  checked 270 156557563762540068 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2045:Covers book7_20 77 41 79 42:=
  checked 270 162397771660043459 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2046:Covers book7_20 80 41 81 41:=
  checked 270 157878960996577706 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2047:Covers book7_20 80 42 81 42:=
  checked 271 165565985177681499 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2048:Covers book7_20 80 41 81 42:=
  byIndex 41 ubook7_2046 ubook7_2047
private theorem ubook7_2049:Covers book7_20 77 41 81 42:=
  byTotal 79 ubook7_2045 ubook7_2048
private theorem ubook7_2050:Covers book7_20 72 41 81 42:=
  byTotal 76 ubook7_2044 ubook7_2049
private theorem ubook7_2051:Covers book7_20 72 38 81 42:=
  byIndex 40 ubook7_2043 ubook7_2050
private theorem ubook7_2052:Covers book7_20 62 38 81 42:=
  byTotal 71 ubook7_2042 ubook7_2051
private theorem ubook7_2053:Covers book7_20 62 33 81 42:=
  byIndex 37 ubook7_2041 ubook7_2052
private theorem ubook7_2054:Covers book7_20 42 33 81 42:=
  byTotal 61 ubook7_2036 ubook7_2053
private theorem ubook7_2055:Covers book7_20 42 23 81 42:=
  byIndex 32 ubook7_2033 ubook7_2054
private theorem ubook7_2056:Covers book7_20 1 23 81 42:=
  byTotal 41 ubook7_2028 ubook7_2055
private theorem ubook7_2057:Covers book7_20 1 3 81 42:=
  byIndex 22 ubook7_2025 ubook7_2056
private theorem lbook7_201:LowCovers book7_20 1 2 81 22:=
  checkedLow 3657477051509248 rfl (by unfold Allows; decide)
private theorem lbook7_202:LowCovers book7_20 1 23 81 42:=
  checkedLow 12117377533583028 rfl (by unfold Allows; decide)
private theorem lbook7_203:LowCovers book7_20 1 2 81 42:=
  lowIndex 22 lbook7_201 lbook7_202
theorem book7_20_cert:Certified book7_20 ∧ LowCertified book7_20:=
  ⟨ubook7_2057,lbook7_203⟩

def book7_26:Plan:=pref 26 7 67 42 13 137321772079684879
private theorem ubook7_261:Covers book7_26 1 3 17 7:=
  checked 51 5204185417005865 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_262:Covers book7_26 1 8 17 12:=
  checked 196 4445173826277941 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_263:Covers book7_26 1 3 17 12:=
  byIndex 7 ubook7_261 ubook7_262
private theorem ubook7_264:Covers book7_26 18 3 34 7:=
  checked 174 2720970522903537 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_265:Covers book7_26 18 8 34 12:=
  checked 224 7499426336098756 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_266:Covers book7_26 18 3 34 12:=
  byIndex 7 ubook7_264 ubook7_265
private theorem ubook7_267:Covers book7_26 1 3 34 12:=
  byTotal 17 ubook7_263 ubook7_266
private theorem ubook7_268:Covers book7_26 1 13 34 22:=
  checked 232 23347360583043904 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_269:Covers book7_26 1 3 34 22:=
  byIndex 12 ubook7_267 ubook7_268
private theorem ubook7_2610:Covers book7_26 35 3 51 7:=
  checked 213 3254780898588772 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2611:Covers book7_26 35 8 51 12:=
  checked 239 10387468354825017 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2612:Covers book7_26 35 3 51 12:=
  byIndex 7 ubook7_2610 ubook7_2611
private theorem ubook7_2613:Covers book7_26 52 3 67 7:=
  checked 233 3863555064973284 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2614:Covers book7_26 52 8 67 12:=
  checked 248 13046668237758018 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2615:Covers book7_26 52 3 67 12:=
  byIndex 7 ubook7_2613 ubook7_2614
private theorem ubook7_2616:Covers book7_26 35 3 67 12:=
  byTotal 51 ubook7_2612 ubook7_2615
private theorem ubook7_2617:Covers book7_26 35 13 67 22:=
  checked 251 41154659520875940 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2618:Covers book7_26 35 3 67 22:=
  byIndex 12 ubook7_2616 ubook7_2617
private theorem ubook7_2619:Covers book7_26 1 3 67 22:=
  byTotal 34 ubook7_269 ubook7_2618
private theorem ubook7_2620:Covers book7_26 1 23 34 32:=
  checked 257 43727925225302080 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2621:Covers book7_26 1 33 34 42:=
  checked 267 83842946331775890 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2622:Covers book7_26 1 23 34 42:=
  byIndex 32 ubook7_2620 ubook7_2621
private theorem ubook7_2623:Covers book7_26 35 23 51 32:=
  checked 264 62279586441031882 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2624:Covers book7_26 52 23 67 27:=
  checked 267 61755574354376779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2625:Covers book7_26 52 28 67 32:=
  checked 270 78916642185257675 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2626:Covers book7_26 52 23 67 32:=
  byIndex 27 ubook7_2624 ubook7_2625
private theorem ubook7_2627:Covers book7_26 35 23 67 32:=
  byTotal 51 ubook7_2623 ubook7_2626
private theorem ubook7_2628:Covers book7_26 35 33 51 42:=
  checked 271 104238165427135428 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2629:Covers book7_26 52 33 59 37:=
  checked 272 97917100067217391 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2630:Covers book7_26 60 33 67 35:=
  checked 273 94225925003126356 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2631:Covers book7_26 60 36 67 37:=
  checked 274 109684123423594227 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2632:Covers book7_26 60 33 67 37:=
  byIndex 35 ubook7_2630 ubook7_2631
private theorem ubook7_2633:Covers book7_26 52 33 67 37:=
  byTotal 59 ubook7_2629 ubook7_2632
private theorem ubook7_2634:Covers book7_26 52 38 59 42:=
  checked 274 118142967135799825 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2635:Covers book7_26 60 38 63 40:=
  checked 274 121633122350461917 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2636:Covers book7_26 64 38 67 38:=
  checked 275 111215886196691503 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2637:Covers book7_26 64 39 67 39:=
  checked 275 126270581382382758 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2638:Covers book7_26 64 38 67 39:=
  byIndex 38 ubook7_2636 ubook7_2637
private theorem ubook7_2639:Covers book7_26 64 40 67 40:=
  checked 275 128467172136023654 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2640:Covers book7_26 64 38 67 40:=
  byIndex 39 ubook7_2638 ubook7_2639
private theorem ubook7_2641:Covers book7_26 60 38 67 40:=
  byTotal 63 ubook7_2635 ubook7_2640
private theorem ubook7_2642:Covers book7_26 60 41 67 42:=
  checked 275 132860353643305445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2643:Covers book7_26 60 38 67 42:=
  byIndex 40 ubook7_2641 ubook7_2642
private theorem ubook7_2644:Covers book7_26 52 38 67 42:=
  byTotal 59 ubook7_2634 ubook7_2643
private theorem ubook7_2645:Covers book7_26 52 33 67 42:=
  byIndex 37 ubook7_2633 ubook7_2644
private theorem ubook7_2646:Covers book7_26 35 33 67 42:=
  byTotal 51 ubook7_2628 ubook7_2645
private theorem ubook7_2647:Covers book7_26 35 23 67 42:=
  byIndex 32 ubook7_2627 ubook7_2646
private theorem ubook7_2648:Covers book7_26 1 23 67 42:=
  byTotal 34 ubook7_2622 ubook7_2647
private theorem ubook7_2649:Covers book7_26 1 3 67 42:=
  byIndex 22 ubook7_2619 ubook7_2648
private theorem lbook7_261:LowCovers book7_26 1 2 67 22:=
  checkedLow 2931681359802470 rfl (by unfold Allows; decide)
private theorem lbook7_262:LowCovers book7_26 1 23 67 42:=
  checkedLow 9315379095026130 rfl (by unfold Allows; decide)
private theorem lbook7_263:LowCovers book7_26 1 2 67 42:=
  lowIndex 22 lbook7_261 lbook7_262
theorem book7_26_cert:Certified book7_26 ∧ LowCertified book7_26:=
  ⟨ubook7_2649,lbook7_263⟩

def book7_34:Plan:=pref 34 7 170 28 8 133640792091360441
private theorem ubook7_341:Covers book7_34 1 3 22 15:=
  checked 188 9272905092666452 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_342:Covers book7_34 23 3 43 15:=
  checked 247 13041049405290683 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_343:Covers book7_34 1 3 43 15:=
  byTotal 22 ubook7_341 ubook7_342
private theorem ubook7_344:Covers book7_34 1 16 43 28:=
  checked 270 35368965479775153 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_345:Covers book7_34 1 3 43 28:=
  byIndex 15 ubook7_343 ubook7_344
private theorem ubook7_346:Covers book7_34 44 3 64 9:=
  checked 262 6500571938930558 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_347:Covers book7_34 44 10 46 10:=
  checked 272 4780940885698889 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_348:Covers book7_34 44 11 46 11:=
  checked 273 5083523798709562 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_349:Covers book7_34 44 10 46 11:=
  byIndex 10 ubook7_347 ubook7_348
private theorem ubook7_3410:Covers book7_34 47 10 49 10:=
  checked 273 5073973428359817 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3411:Covers book7_34 47 11 49 11:=
  checked 274 5395519345845234 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3412:Covers book7_34 47 10 49 11:=
  byIndex 10 ubook7_3410 ubook7_3411
private theorem ubook7_3413:Covers book7_34 44 10 49 11:=
  byTotal 46 ubook7_349 ubook7_3412
private theorem ubook7_3414:Covers book7_34 44 12 49 12:=
  checked 274 8380968088753897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3415:Covers book7_34 44 10 49 12:=
  byIndex 11 ubook7_3413 ubook7_3414
private theorem ubook7_3416:Covers book7_34 50 10 52 10:=
  checked 273 5388037090446181 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3417:Covers book7_34 50 11 52 11:=
  checked 274 5729783369465296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3418:Covers book7_34 50 10 52 11:=
  byIndex 10 ubook7_3416 ubook7_3417
private theorem ubook7_3419:Covers book7_34 53 10 54 10:=
  checked 274 5573000926050082 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3420:Covers book7_34 53 11 54 11:=
  checked 275 5926733681509720 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3421:Covers book7_34 53 10 54 11:=
  byIndex 10 ubook7_3419 ubook7_3420
private theorem ubook7_3422:Covers book7_34 50 10 54 11:=
  byTotal 52 ubook7_3418 ubook7_3421
private theorem ubook7_3423:Covers book7_34 50 12 54 12:=
  checked 275 9202752743642148 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3424:Covers book7_34 50 10 54 12:=
  byIndex 11 ubook7_3422 ubook7_3423
private theorem ubook7_3425:Covers book7_34 44 10 54 12:=
  byTotal 49 ubook7_3415 ubook7_3424
private theorem ubook7_3426:Covers book7_34 44 13 54 15:=
  checked 275 14399960243433692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3427:Covers book7_34 44 10 54 15:=
  byIndex 12 ubook7_3425 ubook7_3426
private theorem ubook7_3428:Covers book7_34 55 10 57 10:=
  checked 274 5885725590199998 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3429:Covers book7_34 55 11 57 11:=
  checked 275 6259577342873941 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3430:Covers book7_34 55 10 57 11:=
  byIndex 10 ubook7_3428 ubook7_3429
private theorem ubook7_3431:Covers book7_34 58 10 59 10:=
  checked 275 6067761006126314 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3432:Covers book7_34 58 11 59 11:=
  checked 275 6481473117116756 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3433:Covers book7_34 58 10 59 11:=
  byIndex 10 ubook7_3431 ubook7_3432
private theorem ubook7_3434:Covers book7_34 55 10 59 11:=
  byTotal 57 ubook7_3430 ubook7_3433
private theorem ubook7_3435:Covers book7_34 55 12 59 12:=
  checked 276 10017504676856665 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3436:Covers book7_34 55 10 59 12:=
  byIndex 11 ubook7_3434 ubook7_3435
private theorem ubook7_3437:Covers book7_34 60 10 62 10:=
  checked 275 6379156517912844 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3438:Covers book7_34 60 11 62 11:=
  checked 276 6784784378333688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3439:Covers book7_34 60 10 62 11:=
  byIndex 10 ubook7_3437 ubook7_3438
private theorem ubook7_3440:Covers book7_34 63 10 64 10:=
  checked 275 6586753525770532 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3441:Covers book7_34 63 11 64 11:=
  checked 276 7005737759886135 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3442:Covers book7_34 63 10 64 11:=
  byIndex 10 ubook7_3440 ubook7_3441
private theorem ubook7_3443:Covers book7_34 60 10 64 11:=
  byTotal 62 ubook7_3439 ubook7_3442
private theorem ubook7_3444:Covers book7_34 60 12 64 12:=
  checked 276 10872451075432981 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3445:Covers book7_34 60 10 64 12:=
  byIndex 11 ubook7_3443 ubook7_3444
private theorem ubook7_3446:Covers book7_34 55 10 64 12:=
  byTotal 59 ubook7_3436 ubook7_3445
private theorem ubook7_3447:Covers book7_34 55 13 64 15:=
  checked 276 17007591360677269 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3448:Covers book7_34 55 10 64 15:=
  byIndex 12 ubook7_3446 ubook7_3447
private theorem ubook7_3449:Covers book7_34 44 10 64 15:=
  byTotal 54 ubook7_3427 ubook7_3448
private theorem ubook7_3450:Covers book7_34 44 3 64 15:=
  byIndex 9 ubook7_346 ubook7_3449
private theorem ubook7_3451:Covers book7_34 65 3 85 9:=
  checked 269 8383173610148517 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3452:Covers book7_34 65 10 67 10:=
  checked 276 6868325103440561 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3453:Covers book7_34 65 11 67 11:=
  checked 276 7337167832214804 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3454:Covers book7_34 65 10 67 11:=
  byIndex 10 ubook7_3452 ubook7_3453
private theorem ubook7_3455:Covers book7_34 68 10 70 10:=
  checked 276 7178398745944211 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3456:Covers book7_34 68 11 70 11:=
  checked 276 7668597904543474 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3457:Covers book7_34 68 10 70 11:=
  byIndex 10 ubook7_3455 ubook7_3456
private theorem ubook7_3458:Covers book7_34 65 10 70 11:=
  byTotal 67 ubook7_3454 ubook7_3457
private theorem ubook7_3459:Covers book7_34 65 12 70 12:=
  checked 277 11846945593040061 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3460:Covers book7_34 65 10 70 12:=
  byIndex 11 ubook7_3458 ubook7_3459
private theorem ubook7_3461:Covers book7_34 71 10 73 10:=
  checked 276 7488472388447861 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3462:Covers book7_34 71 11 73 11:=
  checked 277 7965648663386200 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3463:Covers book7_34 71 10 73 11:=
  byIndex 10 ubook7_3461 ubook7_3462
private theorem ubook7_3464:Covers book7_34 74 10 75 10:=
  checked 277 7662140543411137 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3465:Covers book7_34 74 11 75 11:=
  checked 277 8185668943765174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3466:Covers book7_34 74 10 75 11:=
  byIndex 10 ubook7_3464 ubook7_3465
private theorem ubook7_3467:Covers book7_34 71 10 75 11:=
  byTotal 73 ubook7_3463 ubook7_3466
private theorem ubook7_3468:Covers book7_34 71 12 75 12:=
  checked 277 12698279092074985 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3469:Covers book7_34 71 10 75 12:=
  byIndex 11 ubook7_3467 ubook7_3468
private theorem ubook7_3470:Covers book7_34 65 10 75 12:=
  byTotal 70 ubook7_3460 ubook7_3469
private theorem ubook7_3471:Covers book7_34 65 13 75 15:=
  checked 277 19859097479729425 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3472:Covers book7_34 65 10 75 15:=
  byIndex 12 ubook7_3470 ubook7_3471
private theorem ubook7_3473:Covers book7_34 76 10 78 10:=
  checked 277 7970904410654953 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3474:Covers book7_34 76 11 78 11:=
  checked 277 8515699364333635 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3475:Covers book7_34 76 10 78 11:=
  byIndex 10 ubook7_3473 ubook7_3474
private theorem ubook7_3476:Covers book7_34 79 10 80 10:=
  checked 277 8176746988817497 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3477:Covers book7_34 79 11 80 11:=
  checked 278 8698348260156553 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3478:Covers book7_34 79 10 80 11:=
  byIndex 10 ubook7_3476 ubook7_3477
private theorem ubook7_3479:Covers book7_34 76 10 80 11:=
  byTotal 78 ubook7_3475 ubook7_3478
private theorem ubook7_3480:Covers book7_34 76 12 80 12:=
  checked 278 13491372300140934 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3481:Covers book7_34 76 10 80 12:=
  byIndex 11 ubook7_3479 ubook7_3480
private theorem ubook7_3482:Covers book7_34 81 10 83 10:=
  checked 277 8485510856061313 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3483:Covers book7_34 81 11 83 11:=
  checked 278 9026989208250335 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3484:Covers book7_34 81 10 83 11:=
  byIndex 10 ubook7_3482 ubook7_3483
private theorem ubook7_3485:Covers book7_34 84 10 85 10:=
  checked 278 8654212008343351 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3486:Covers book7_34 84 11 85 11:=
  checked 278 9246083173646189 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3487:Covers book7_34 84 10 85 11:=
  byIndex 10 ubook7_3485 ubook7_3486
private theorem ubook7_3488:Covers book7_34 81 10 85 11:=
  byTotal 83 ubook7_3484 ubook7_3487
private theorem ubook7_3489:Covers book7_34 81 12 85 12:=
  checked 278 14339119175267496 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3490:Covers book7_34 81 10 85 12:=
  byIndex 11 ubook7_3488 ubook7_3489
private theorem ubook7_3491:Covers book7_34 76 10 85 12:=
  byTotal 80 ubook7_3481 ubook7_3490
private theorem ubook7_3492:Covers book7_34 76 13 85 15:=
  checked 278 22421642578730342 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3493:Covers book7_34 76 10 85 15:=
  byIndex 12 ubook7_3491 ubook7_3492
private theorem ubook7_3494:Covers book7_34 65 10 85 15:=
  byTotal 75 ubook7_3472 ubook7_3493
private theorem ubook7_3495:Covers book7_34 65 3 85 15:=
  byIndex 9 ubook7_3451 ubook7_3494
private theorem ubook7_3496:Covers book7_34 44 3 85 15:=
  byTotal 64 ubook7_3450 ubook7_3495
private theorem ubook7_3497:Covers book7_34 44 16 85 28:=
  checked 277 67745452518330251 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3498:Covers book7_34 44 3 85 28:=
  byIndex 15 ubook7_3496 ubook7_3497
private theorem ubook7_3499:Covers book7_34 1 3 85 28:=
  byTotal 43 ubook7_345 ubook7_3498
private theorem ubook7_34100:Covers book7_34 86 3 107 9:=
  checked 274 10337649516230777 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34101:Covers book7_34 86 10 88 10:=
  checked 278 8961675625965586 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34102:Covers book7_34 86 11 88 11:=
  checked 278 9574724121739970 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34103:Covers book7_34 86 10 88 11:=
  byIndex 10 ubook7_34101 ubook7_34102
private theorem ubook7_34104:Covers book7_34 89 10 91 10:=
  checked 278 9269139243587821 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34105:Covers book7_34 89 11 91 11:=
  checked 278 9903365069833752 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34106:Covers book7_34 89 10 91 11:=
  byIndex 10 ubook7_34104 ubook7_34105
private theorem ubook7_34107:Covers book7_34 86 10 91 11:=
  byTotal 88 ubook7_34103 ubook7_34106
private theorem ubook7_34108:Covers book7_34 86 12 91 12:=
  checked 279 15290727162487911 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34109:Covers book7_34 86 10 91 12:=
  byIndex 11 ubook7_34107 ubook7_34108
private theorem ubook7_34110:Covers book7_34 92 10 94 10:=
  checked 278 9576602861210056 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34111:Covers book7_34 92 11 94 11:=
  checked 279 10188360824582246 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34112:Covers book7_34 92 10 94 11:=
  byIndex 10 ubook7_34110 ubook7_34111
private theorem ubook7_34113:Covers book7_34 95 10 96 10:=
  checked 278 9781578606291546 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34114:Covers book7_34 95 11 96 11:=
  checked 279 10406532792167870 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34115:Covers book7_34 95 10 96 11:=
  byIndex 10 ubook7_34113 ubook7_34114
private theorem ubook7_34116:Covers book7_34 92 10 96 11:=
  byTotal 94 ubook7_34112 ubook7_34115
private theorem ubook7_34117:Covers book7_34 92 12 96 12:=
  checked 279 16134911299796479 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34118:Covers book7_34 92 10 96 12:=
  byIndex 11 ubook7_34116 ubook7_34117
private theorem ubook7_34119:Covers book7_34 86 10 96 12:=
  byTotal 91 ubook7_34109 ubook7_34118
private theorem ubook7_34120:Covers book7_34 86 13 96 15:=
  checked 279 25226257517137987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34121:Covers book7_34 86 10 96 15:=
  byIndex 12 ubook7_34119 ubook7_34120
private theorem ubook7_34122:Covers book7_34 97 10 99 10:=
  checked 279 10046069186137740 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34123:Covers book7_34 97 11 99 11:=
  checked 279 10733790743546306 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34124:Covers book7_34 97 10 99 11:=
  byIndex 10 ubook7_34122 ubook7_34123
private theorem ubook7_34125:Covers book7_34 100 10 102 10:=
  checked 279 10352239548614823 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34126:Covers book7_34 100 11 102 11:=
  checked 279 11061048694924742 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34127:Covers book7_34 100 10 102 11:=
  byIndex 10 ubook7_34125 ubook7_34126
private theorem ubook7_34128:Covers book7_34 97 10 102 11:=
  byTotal 99 ubook7_34124 ubook7_34127
private theorem ubook7_34129:Covers book7_34 97 12 102 12:=
  checked 279 17147932264566760 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34130:Covers book7_34 97 10 102 12:=
  byIndex 11 ubook7_34128 ubook7_34129
private theorem ubook7_34131:Covers book7_34 103 10 105 10:=
  checked 279 10658409911091905 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34132:Covers book7_34 103 11 105 11:=
  checked 279 11388306646303178 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34133:Covers book7_34 103 10 105 11:=
  byIndex 10 ubook7_34131 ubook7_34132
private theorem ubook7_34134:Covers book7_34 106 10 107 10:=
  checked 279 10862523486076627 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34135:Covers book7_34 106 11 107 11:=
  checked 280 11557321356445452 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34136:Covers book7_34 106 10 107 11:=
  byIndex 10 ubook7_34134 ubook7_34135
private theorem ubook7_34137:Covers book7_34 103 10 107 11:=
  byTotal 105 ubook7_34133 ubook7_34136
private theorem ubook7_34138:Covers book7_34 103 12 107 12:=
  checked 280 17915627162032857 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34139:Covers book7_34 103 10 107 12:=
  byIndex 11 ubook7_34137 ubook7_34138
private theorem ubook7_34140:Covers book7_34 97 10 107 12:=
  byTotal 102 ubook7_34130 ubook7_34139
private theorem ubook7_34141:Covers book7_34 97 13 107 15:=
  checked 280 28007304936618043 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34142:Covers book7_34 97 10 107 15:=
  byIndex 12 ubook7_34140 ubook7_34141
private theorem ubook7_34143:Covers book7_34 86 10 107 15:=
  byTotal 96 ubook7_34121 ubook7_34142
private theorem ubook7_34144:Covers book7_34 86 3 107 15:=
  byIndex 9 ubook7_34100 ubook7_34143
private theorem ubook7_34145:Covers book7_34 108 3 128 9:=
  checked 276 12270065699131809 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34146:Covers book7_34 108 10 110 10:=
  checked 279 11168693848553709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34147:Covers book7_34 108 11 110 11:=
  checked 280 11883209876555488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34148:Covers book7_34 108 10 110 11:=
  byIndex 10 ubook7_34146 ubook7_34147
private theorem ubook7_34149:Covers book7_34 111 10 113 10:=
  checked 280 11426297733912639 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34150:Covers book7_34 111 11 113 11:=
  checked 280 12209098396665524 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34151:Covers book7_34 111 10 113 11:=
  byIndex 10 ubook7_34149 ubook7_34150
private theorem ubook7_34152:Covers book7_34 108 10 113 11:=
  byTotal 110 ubook7_34148 ubook7_34151
private theorem ubook7_34153:Covers book7_34 108 12 113 12:=
  checked 280 18924406225519066 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34154:Covers book7_34 108 10 113 12:=
  byIndex 11 ubook7_34152 ubook7_34153
private theorem ubook7_34155:Covers book7_34 114 10 116 10:=
  checked 280 11731186597685144 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34156:Covers book7_34 114 11 116 11:=
  checked 280 12534986916775559 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34157:Covers book7_34 114 10 116 11:=
  byIndex 10 ubook7_34155 ubook7_34156
private theorem ubook7_34158:Covers book7_34 117 10 118 10:=
  checked 280 11934445840200147 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34159:Covers book7_34 117 11 118 11:=
  checked 280 12752245930182250 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34160:Covers book7_34 117 10 118 11:=
  byIndex 10 ubook7_34158 ubook7_34159
private theorem ubook7_34161:Covers book7_34 114 10 118 11:=
  byTotal 116 ubook7_34157 ubook7_34160
private theorem ubook7_34162:Covers book7_34 114 12 118 12:=
  checked 280 19765055445090906 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34163:Covers book7_34 114 10 118 12:=
  byIndex 11 ubook7_34161 ubook7_34162
private theorem ubook7_34164:Covers book7_34 108 10 118 12:=
  byTotal 113 ubook7_34154 ubook7_34163
private theorem ubook7_34165:Covers book7_34 108 13 118 15:=
  checked 280 30896234565683885 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34166:Covers book7_34 108 10 118 15:=
  byIndex 12 ubook7_34164 ubook7_34165
private theorem ubook7_34167:Covers book7_34 119 10 121 10:=
  checked 280 12239334703972652 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34168:Covers book7_34 119 11 121 11:=
  checked 280 13078134450292285 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34169:Covers book7_34 119 10 121 11:=
  byIndex 10 ubook7_34167 ubook7_34168
private theorem ubook7_34170:Covers book7_34 122 10 123 10:=
  checked 280 12442593946487655 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34171:Covers book7_34 122 11 123 11:=
  checked 280 13295393463698976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34172:Covers book7_34 122 10 123 11:=
  byIndex 10 ubook7_34170 ubook7_34171
private theorem ubook7_34173:Covers book7_34 119 10 123 11:=
  byTotal 121 ubook7_34169 ubook7_34172
private theorem ubook7_34174:Covers book7_34 119 12 123 12:=
  checked 281 20518535349764906 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34175:Covers book7_34 119 10 123 12:=
  byIndex 11 ubook7_34173 ubook7_34174
private theorem ubook7_34176:Covers book7_34 124 10 126 10:=
  checked 280 12747482810260160 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34177:Covers book7_34 124 11 126 11:=
  checked 281 13563867707148837 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34178:Covers book7_34 124 10 126 11:=
  byIndex 10 ubook7_34176 ubook7_34177
private theorem ubook7_34179:Covers book7_34 127 10 128 10:=
  checked 280 12950742052775163 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34180:Covers book7_34 127 11 128 11:=
  checked 281 13780220334392270 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34181:Covers book7_34 127 10 128 11:=
  byIndex 10 ubook7_34179 ubook7_34180
private theorem ubook7_34182:Covers book7_34 124 10 128 11:=
  byTotal 126 ubook7_34178 ubook7_34181
private theorem ubook7_34183:Covers book7_34 124 12 128 12:=
  checked 281 21355675082662873 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34184:Covers book7_34 124 10 128 12:=
  byIndex 11 ubook7_34182 ubook7_34183
private theorem ubook7_34185:Covers book7_34 119 10 128 12:=
  byTotal 123 ubook7_34175 ubook7_34184
private theorem ubook7_34186:Covers book7_34 119 13 128 15:=
  checked 281 33380340520776267 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34187:Covers book7_34 119 10 128 15:=
  byIndex 12 ubook7_34185 ubook7_34186
private theorem ubook7_34188:Covers book7_34 108 10 128 15:=
  byTotal 118 ubook7_34166 ubook7_34187
private theorem ubook7_34189:Covers book7_34 108 3 128 15:=
  byIndex 9 ubook7_34145 ubook7_34188
private theorem ubook7_34190:Covers book7_34 86 3 128 15:=
  byTotal 107 ubook7_34144 ubook7_34189
private theorem ubook7_34191:Covers book7_34 86 16 107 22:=
  checked 280 56707372466184578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34192:Covers book7_34 86 23 107 28:=
  checked 282 83464685045021594 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34193:Covers book7_34 86 16 107 28:=
  byIndex 22 ubook7_34191 ubook7_34192
private theorem ubook7_34194:Covers book7_34 108 16 128 22:=
  checked 281 67567875471362030 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34195:Covers book7_34 108 23 128 28:=
  checked 282 99867250086758374 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34196:Covers book7_34 108 16 128 28:=
  byIndex 22 ubook7_34194 ubook7_34195
private theorem ubook7_34197:Covers book7_34 86 16 128 28:=
  byTotal 107 ubook7_34193 ubook7_34196
private theorem ubook7_34198:Covers book7_34 86 3 128 28:=
  byIndex 15 ubook7_34190 ubook7_34197
private theorem ubook7_34199:Covers book7_34 129 3 149 9:=
  checked 278 14169781635588540 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34200:Covers book7_34 129 10 131 10:=
  checked 281 13199780162808852 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34201:Covers book7_34 129 11 131 11:=
  checked 281 14104749275257419 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34202:Covers book7_34 129 10 131 11:=
  byIndex 10 ubook7_34200 ubook7_34201
private theorem ubook7_34203:Covers book7_34 132 10 134 10:=
  checked 281 13503396747291920 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34204:Covers book7_34 132 11 134 11:=
  checked 281 14429278216122568 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34205:Covers book7_34 132 10 134 11:=
  byIndex 10 ubook7_34203 ubook7_34204
private theorem ubook7_34206:Covers book7_34 129 10 134 11:=
  byTotal 131 ubook7_34202 ubook7_34205
private theorem ubook7_34207:Covers book7_34 129 12 134 12:=
  checked 281 22360242762140433 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34208:Covers book7_34 129 10 134 12:=
  byIndex 11 ubook7_34206 ubook7_34207
private theorem ubook7_34209:Covers book7_34 135 10 137 10:=
  checked 281 13807013331774988 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34210:Covers book7_34 135 11 137 11:=
  checked 281 14753807156987716 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34211:Covers book7_34 135 10 137 11:=
  byIndex 10 ubook7_34209 ubook7_34210
private theorem ubook7_34212:Covers book7_34 138 10 139 10:=
  checked 281 14009424388097033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34213:Covers book7_34 138 11 139 11:=
  checked 281 14970159784231149 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34214:Covers book7_34 138 10 139 11:=
  byIndex 10 ubook7_34212 ubook7_34213
private theorem ubook7_34215:Covers book7_34 135 10 139 11:=
  byTotal 137 ubook7_34211 ubook7_34214
private theorem ubook7_34216:Covers book7_34 135 12 139 12:=
  checked 281 23197382495038400 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34217:Covers book7_34 135 10 139 12:=
  byIndex 11 ubook7_34215 ubook7_34216
private theorem ubook7_34218:Covers book7_34 129 10 139 12:=
  byTotal 134 ubook7_34208 ubook7_34217
private theorem ubook7_34219:Covers book7_34 129 13 139 15:=
  checked 281 36257208777334455 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34220:Covers book7_34 129 10 139 15:=
  byIndex 12 ubook7_34218 ubook7_34219
private theorem ubook7_34221:Covers book7_34 140 10 142 10:=
  checked 281 14313040972580101 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34222:Covers book7_34 140 11 142 11:=
  checked 281 15294688725096298 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34223:Covers book7_34 140 10 142 11:=
  byIndex 10 ubook7_34221 ubook7_34222
private theorem ubook7_34224:Covers book7_34 143 10 144 10:=
  checked 281 14515452028902146 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34225:Covers book7_34 143 11 144 11:=
  checked 281 15511041352339731 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34226:Covers book7_34 143 10 144 11:=
  byIndex 10 ubook7_34224 ubook7_34225
private theorem ubook7_34227:Covers book7_34 140 10 144 11:=
  byTotal 142 ubook7_34223 ubook7_34226
private theorem ubook7_34228:Covers book7_34 140 12 144 12:=
  checked 282 23933285323794499 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34229:Covers book7_34 140 10 144 12:=
  byIndex 11 ubook7_34227 ubook7_34228
private theorem ubook7_34230:Covers book7_34 145 10 147 10:=
  checked 281 14819068613385214 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34231:Covers book7_34 145 11 147 11:=
  checked 282 15768949721378321 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34232:Covers book7_34 145 10 147 11:=
  byIndex 10 ubook7_34230 ubook7_34231
private theorem ubook7_34233:Covers book7_34 148 10 149 10:=
  checked 281 15021479669707259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34234:Covers book7_34 148 11 149 11:=
  checked 282 15984400090351248 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34235:Covers book7_34 148 10 149 11:=
  byIndex 10 ubook7_34233 ubook7_34234
private theorem ubook7_34236:Covers book7_34 145 10 149 11:=
  byTotal 147 ubook7_34232 ubook7_34235
private theorem ubook7_34237:Covers book7_34 145 12 149 12:=
  checked 282 24766938646314195 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34238:Covers book7_34 145 10 149 12:=
  byIndex 11 ubook7_34236 ubook7_34237
private theorem ubook7_34239:Covers book7_34 140 10 149 12:=
  byTotal 144 ubook7_34229 ubook7_34238
private theorem ubook7_34240:Covers book7_34 140 13 149 15:=
  checked 282 38708448022356444 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34241:Covers book7_34 140 10 149 15:=
  byIndex 12 ubook7_34239 ubook7_34240
private theorem ubook7_34242:Covers book7_34 129 10 149 15:=
  byTotal 139 ubook7_34220 ubook7_34241
private theorem ubook7_34243:Covers book7_34 129 3 149 15:=
  byIndex 9 ubook7_34199 ubook7_34242
private theorem ubook7_34244:Covers book7_34 150 3 160 6:=
  checked 280 6715175187303097 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34245:Covers book7_34 150 7 160 9:=
  checked 281 15027618588669825 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34246:Covers book7_34 150 3 160 9:=
  byIndex 6 ubook7_34244 ubook7_34245
private theorem ubook7_34247:Covers book7_34 161 3 170 6:=
  checked 280 7136471607008920 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34248:Covers book7_34 161 7 170 9:=
  checked 281 15969966015673114 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34249:Covers book7_34 161 3 170 9:=
  byIndex 6 ubook7_34247 ubook7_34248
private theorem ubook7_34250:Covers book7_34 150 3 170 9:=
  byTotal 160 ubook7_34246 ubook7_34249
private theorem ubook7_34251:Covers book7_34 150 10 152 10:=
  checked 282 15260685260285063 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34252:Covers book7_34 150 11 152 11:=
  checked 282 16307575643810638 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34253:Covers book7_34 150 10 152 11:=
  byIndex 10 ubook7_34251 ubook7_34252
private theorem ubook7_34254:Covers book7_34 153 10 155 10:=
  checked 282 15563036284241525 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34255:Covers book7_34 153 11 155 11:=
  checked 282 16630751197270028 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34256:Covers book7_34 153 10 155 11:=
  byIndex 10 ubook7_34254 ubook7_34255
private theorem ubook7_34257:Covers book7_34 150 10 155 11:=
  byTotal 152 ubook7_34253 ubook7_34256
private theorem ubook7_34258:Covers book7_34 150 12 155 12:=
  checked 282 25767322633337830 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34259:Covers book7_34 150 10 155 12:=
  byIndex 11 ubook7_34257 ubook7_34258
private theorem ubook7_34260:Covers book7_34 156 10 158 10:=
  checked 282 15865387308197987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34261:Covers book7_34 156 11 158 11:=
  checked 282 16953926750729419 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34262:Covers book7_34 156 10 158 11:=
  byIndex 10 ubook7_34260 ubook7_34261
private theorem ubook7_34263:Covers book7_34 159 10 160 10:=
  checked 282 16066954657502296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34264:Covers book7_34 159 11 160 11:=
  checked 282 17169377119702346 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34265:Covers book7_34 159 10 160 11:=
  byIndex 10 ubook7_34263 ubook7_34264
private theorem ubook7_34266:Covers book7_34 156 10 160 11:=
  byTotal 158 ubook7_34262 ubook7_34265
private theorem ubook7_34267:Covers book7_34 156 12 160 12:=
  checked 282 26600975955857525 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34268:Covers book7_34 156 10 160 12:=
  byIndex 11 ubook7_34266 ubook7_34267
private theorem ubook7_34269:Covers book7_34 150 10 160 12:=
  byTotal 155 ubook7_34259 ubook7_34268
private theorem ubook7_34270:Covers book7_34 150 13 160 15:=
  checked 282 41573336788965725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34271:Covers book7_34 150 10 160 15:=
  byIndex 12 ubook7_34269 ubook7_34270
private theorem ubook7_34272:Covers book7_34 161 10 163 10:=
  checked 282 16369305681458758 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34273:Covers book7_34 161 11 163 11:=
  checked 282 17492552673161736 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34274:Covers book7_34 161 10 163 11:=
  byIndex 10 ubook7_34272 ubook7_34273
private theorem ubook7_34275:Covers book7_34 164 10 165 10:=
  checked 282 16570873030763066 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34276:Covers book7_34 164 11 165 11:=
  checked 282 17708003042134663 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34277:Covers book7_34 164 10 165 11:=
  byIndex 10 ubook7_34275 ubook7_34276
private theorem ubook7_34278:Covers book7_34 161 10 165 11:=
  byTotal 163 ubook7_34274 ubook7_34277
private theorem ubook7_34279:Covers book7_34 161 12 165 12:=
  checked 282 27434629278377221 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34280:Covers book7_34 161 10 165 12:=
  byIndex 11 ubook7_34278 ubook7_34279
private theorem ubook7_34281:Covers book7_34 166 10 168 10:=
  checked 282 16873224054719528 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34282:Covers book7_34 166 11 168 11:=
  checked 282 18031178595594053 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34283:Covers book7_34 166 10 168 11:=
  byIndex 10 ubook7_34281 ubook7_34282
private theorem ubook7_34284:Covers book7_34 169 10 170 10:=
  checked 282 17074791404023837 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34285:Covers book7_34 169 11 170 11:=
  checked 282 18246628964566980 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34286:Covers book7_34 169 10 170 11:=
  byIndex 10 ubook7_34284 ubook7_34285
private theorem ubook7_34287:Covers book7_34 166 10 170 11:=
  byTotal 168 ubook7_34283 ubook7_34286
private theorem ubook7_34288:Covers book7_34 166 12 170 12:=
  checked 282 28268282600896916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34289:Covers book7_34 166 10 170 12:=
  byIndex 11 ubook7_34287 ubook7_34288
private theorem ubook7_34290:Covers book7_34 161 10 170 12:=
  byTotal 165 ubook7_34280 ubook7_34289
private theorem ubook7_34291:Covers book7_34 161 13 170 15:=
  checked 282 44177781122246890 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34292:Covers book7_34 161 10 170 15:=
  byIndex 12 ubook7_34290 ubook7_34291
private theorem ubook7_34293:Covers book7_34 150 10 170 15:=
  byTotal 160 ubook7_34271 ubook7_34292
private theorem ubook7_34294:Covers book7_34 150 3 170 15:=
  byIndex 9 ubook7_34250 ubook7_34293
private theorem ubook7_34295:Covers book7_34 129 3 170 15:=
  byTotal 149 ubook7_34243 ubook7_34294
private theorem ubook7_34296:Covers book7_34 129 16 139 22:=
  checked 282 73072120857974967 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34297:Covers book7_34 140 16 149 19:=
  checked 282 57821630761439736 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34298:Covers book7_34 140 20 149 22:=
  checked 283 78006083411737932 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34299:Covers book7_34 140 16 149 22:=
  byIndex 19 ubook7_34297 ubook7_34298
private theorem ubook7_34300:Covers book7_34 129 16 149 22:=
  byTotal 139 ubook7_34296 ubook7_34299
private theorem ubook7_34301:Covers book7_34 129 23 139 28:=
  checked 283 107997555359675704 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34302:Covers book7_34 140 23 149 25:=
  checked 283 101543271472890597 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34303:Covers book7_34 140 26 149 28:=
  checked 284 115285484960330826 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34304:Covers book7_34 140 23 149 28:=
  byIndex 25 ubook7_34302 ubook7_34303
private theorem ubook7_34305:Covers book7_34 129 23 149 28:=
  byTotal 139 ubook7_34301 ubook7_34304
private theorem ubook7_34306:Covers book7_34 129 16 149 28:=
  byIndex 22 ubook7_34300 ubook7_34305
private theorem ubook7_34307:Covers book7_34 150 16 160 19:=
  checked 283 61837411197277476 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34308:Covers book7_34 150 20 160 22:=
  checked 283 83774040937659175 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34309:Covers book7_34 150 16 160 22:=
  byIndex 19 ubook7_34307 ubook7_34308
private theorem ubook7_34310:Covers book7_34 161 16 170 19:=
  checked 283 65709941099817020 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34311:Covers book7_34 161 20 170 22:=
  checked 283 89017638688496669 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34312:Covers book7_34 161 16 170 22:=
  byIndex 19 ubook7_34310 ubook7_34311
private theorem ubook7_34313:Covers book7_34 150 16 170 22:=
  byTotal 160 ubook7_34309 ubook7_34312
private theorem ubook7_34314:Covers book7_34 150 23 160 25:=
  checked 284 108586870356798377 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34315:Covers book7_34 150 26 160 28:=
  checked 284 123806260202118108 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34316:Covers book7_34 150 23 160 28:=
  byIndex 25 ubook7_34314 ubook7_34315
private theorem ubook7_34317:Covers book7_34 161 23 165 24:=
  checked 284 108961755723621799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34318:Covers book7_34 161 25 165 25:=
  checked 284 111983783167616536 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34319:Covers book7_34 161 23 165 25:=
  byIndex 24 ubook7_34317 ubook7_34318
private theorem ubook7_34320:Covers book7_34 166 23 168 23:=
  checked 284 90288854763654687 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34321:Covers book7_34 166 24 168 24:=
  checked 284 110944828684194340 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34322:Covers book7_34 166 23 168 24:=
  byIndex 23 ubook7_34320 ubook7_34321
private theorem ubook7_34323:Covers book7_34 169 23 170 23:=
  checked 284 91365361968914903 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34324:Covers book7_34 169 24 170 24:=
  checked 284 112266877324576033 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34325:Covers book7_34 169 23 170 24:=
  byIndex 23 ubook7_34323 ubook7_34324
private theorem ubook7_34326:Covers book7_34 166 23 170 24:=
  byTotal 168 ubook7_34322 ubook7_34325
private theorem ubook7_34327:Covers book7_34 166 25 170 25:=
  checked 284 115380695978434695 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34328:Covers book7_34 166 23 170 25:=
  byIndex 24 ubook7_34326 ubook7_34327
private theorem ubook7_34329:Covers book7_34 161 23 170 25:=
  byTotal 165 ubook7_34319 ubook7_34328
private theorem ubook7_34330:Covers book7_34 161 26 165 27:=
  checked 284 118027838055606010 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34331:Covers book7_34 161 28 165 28:=
  checked 284 127679339857475964 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34332:Covers book7_34 161 26 165 28:=
  byIndex 27 ubook7_34330 ubook7_34331
private theorem ubook7_34333:Covers book7_34 166 26 170 27:=
  checked 284 121608333286152018 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34334:Covers book7_34 166 28 170 28:=
  checked 284 131552419512833820 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34335:Covers book7_34 166 26 170 28:=
  byIndex 27 ubook7_34333 ubook7_34334
private theorem ubook7_34336:Covers book7_34 161 26 170 28:=
  byTotal 165 ubook7_34332 ubook7_34335
private theorem ubook7_34337:Covers book7_34 161 23 170 28:=
  byIndex 25 ubook7_34329 ubook7_34336
private theorem ubook7_34338:Covers book7_34 150 23 170 28:=
  byTotal 160 ubook7_34316 ubook7_34337
private theorem ubook7_34339:Covers book7_34 150 16 170 28:=
  byIndex 22 ubook7_34313 ubook7_34338
private theorem ubook7_34340:Covers book7_34 129 16 170 28:=
  byTotal 149 ubook7_34306 ubook7_34339
private theorem ubook7_34341:Covers book7_34 129 3 170 28:=
  byIndex 15 ubook7_34295 ubook7_34340
private theorem ubook7_34342:Covers book7_34 86 3 170 28:=
  byTotal 128 ubook7_34198 ubook7_34341
private theorem ubook7_34343:Covers book7_34 1 3 170 28:=
  byTotal 85 ubook7_3499 ubook7_34342
private theorem lbook7_341:LowCovers book7_34 1 2 85 28:=
  checkedLow 6167475829983377 rfl (by unfold Allows; decide)
private theorem lbook7_342:LowCovers book7_34 86 2 128 15:=
  checkedLow 2751827861356320 rfl (by unfold Allows; decide)
private theorem lbook7_343:LowCovers book7_34 86 16 128 28:=
  checkedLow 9874150695430980 rfl (by unfold Allows; decide)
private theorem lbook7_344:LowCovers book7_34 86 2 128 28:=
  lowIndex 15 lbook7_342 lbook7_343
private theorem lbook7_345:LowCovers book7_34 129 2 170 15:=
  checkedLow 3706569003797238 rfl (by unfold Allows; decide)
private theorem lbook7_346:LowCovers book7_34 129 16 170 28:=
  checkedLow 13494623819821662 rfl (by unfold Allows; decide)
private theorem lbook7_347:LowCovers book7_34 129 2 170 28:=
  lowIndex 15 lbook7_345 lbook7_346
private theorem lbook7_348:LowCovers book7_34 86 2 170 28:=
  lowTotal 128 lbook7_344 lbook7_347
private theorem lbook7_349:LowCovers book7_34 1 2 170 28:=
  lowTotal 85 lbook7_341 lbook7_348
theorem book7_34_cert:Certified book7_34 ∧ LowCertified book7_34:=
  ⟨ubook7_34343,lbook7_349⟩


end
end Koala6979.Proof08
