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
  checked 81 2049337844587445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_203:Covers book7_20 1 3 11 7:=
  byIndex 5 ubook7_201 ubook7_202
private theorem ubook7_204:Covers book7_20 12 3 21 7:=
  checked 51 6433300832101286 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_205:Covers book7_20 1 3 21 7:=
  byTotal 11 ubook7_203 ubook7_204
private theorem ubook7_206:Covers book7_20 1 8 21 12:=
  checked 131 8693180969527853 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_207:Covers book7_20 1 3 21 12:=
  byIndex 7 ubook7_205 ubook7_206
private theorem ubook7_208:Covers book7_20 22 3 41 7:=
  checked 114 5243118401847000 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_209:Covers book7_20 22 8 41 12:=
  checked 183 11457429829543014 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2010:Covers book7_20 22 3 41 12:=
  byIndex 7 ubook7_208 ubook7_209
private theorem ubook7_2011:Covers book7_20 1 3 41 12:=
  byTotal 21 ubook7_207 ubook7_2010
private theorem ubook7_2012:Covers book7_20 1 13 41 22:=
  checked 189 35978712986035975 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2013:Covers book7_20 1 3 41 22:=
  byIndex 12 ubook7_2011 ubook7_2012
private theorem ubook7_2014:Covers book7_20 42 3 61 7:=
  checked 174 4902424337202103 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2015:Covers book7_20 42 8 61 12:=
  checked 208 14647567574637028 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2016:Covers book7_20 42 3 61 12:=
  byIndex 7 ubook7_2014 ubook7_2015
private theorem ubook7_2017:Covers book7_20 62 3 81 7:=
  checked 203 5478831689019032 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2018:Covers book7_20 62 8 81 12:=
  checked 223 17904376545467532 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2019:Covers book7_20 62 3 81 12:=
  byIndex 7 ubook7_2017 ubook7_2018
private theorem ubook7_2020:Covers book7_20 42 3 81 12:=
  byTotal 61 ubook7_2016 ubook7_2019
private theorem ubook7_2021:Covers book7_20 42 13 61 22:=
  checked 226 42941631425512892 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2022:Covers book7_20 62 13 81 22:=
  byIndex 17 (checked 235 28830112045745762 rfl (by decide) (by unfold Allows; decide)) (checked 243 52012321493050539 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_2023:Covers book7_20 42 13 81 22:=
  byTotal 61 ubook7_2021 ubook7_2022
private theorem ubook7_2024:Covers book7_20 42 3 81 22:=
  byIndex 12 ubook7_2020 ubook7_2023
private theorem ubook7_2025:Covers book7_20 1 3 81 22:=
  byTotal 41 ubook7_2013 ubook7_2024
private theorem ubook7_2026:Covers book7_20 1 23 41 32:=
  checked 230 61136780835270862 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2027:Covers book7_20 1 33 41 42:=
  checked 247 100227479844518895 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2028:Covers book7_20 1 23 41 42:=
  byIndex 32 ubook7_2026 ubook7_2027
private theorem ubook7_2029:Covers book7_20 42 23 61 32:=
  checked 245 82412683705676275 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2030:Covers book7_20 62 23 81 27:=
  checked 249 81765550870312764 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2031:Covers book7_20 62 28 81 32:=
  checked 254 103585188690184683 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2032:Covers book7_20 62 23 81 32:=
  byIndex 27 ubook7_2030 ubook7_2031
private theorem ubook7_2033:Covers book7_20 42 23 81 32:=
  byTotal 61 ubook7_2029 ubook7_2032
private theorem ubook7_2034:Covers book7_20 42 33 61 37:=
  checked 254 112286253303300938 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2035:Covers book7_20 42 38 61 42:=
  checked 258 134391100783045745 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2036:Covers book7_20 42 33 61 42:=
  byIndex 37 ubook7_2034 ubook7_2035
private theorem ubook7_2037:Covers book7_20 62 33 71 37:=
  checked 257 127767819257766405 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2038:Covers book7_20 72 33 81 35:=
  checked 258 123176274543191442 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2039:Covers book7_20 72 36 81 37:=
  checked 260 142830127829252554 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2040:Covers book7_20 72 33 81 37:=
  byIndex 35 ubook7_2038 ubook7_2039
private theorem ubook7_2041:Covers book7_20 62 33 81 37:=
  byTotal 71 ubook7_2037 ubook7_2040
private theorem ubook7_2042:Covers book7_20 62 38 71 42:=
  byIndex 40 (checked 260 138127752691103773 rfl (by decide) (by unfold Allows; decide)) (checked 261 152822215099129628 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_2043:Covers book7_20 72 38 81 40:=
  dualCheck 276 145835761070306038 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2044:Covers book7_20 72 41 76 42:=
  checked 262 162215993957739591 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2045:Covers book7_20 77 41 79 42:=
  dualCheck 276 158223571934396686 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2046:Covers book7_20 80 41 81 41:=
  dualCheck 276 153823355883827277 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2047:Covers book7_20 80 42 81 42:=
  dualCheck 276 162018286023033996 Duo.p5 rfl (by decide) (by unfold Allows; decide)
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
  byTotal 9 (byIndex 5 (checked 14 3054855842002189 rfl (by decide) (by unfold Allows; decide)) (checked 133 986443640383255 rfl (by decide) (by unfold Allows; decide))) (checked 97 2585703955323626 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_262:Covers book7_26 1 8 17 12:=
  checked 170 5236927755177353 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_263:Covers book7_26 1 3 17 12:=
  byIndex 7 ubook7_261 ubook7_262
private theorem ubook7_264:Covers book7_26 18 3 34 7:=
  checked 142 3409421817296472 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_265:Covers book7_26 18 8 34 12:=
  checked 204 8354822756150148 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_266:Covers book7_26 18 3 34 12:=
  byIndex 7 ubook7_264 ubook7_265
private theorem ubook7_267:Covers book7_26 1 3 34 12:=
  byTotal 17 ubook7_263 ubook7_266
private theorem ubook7_268:Covers book7_26 1 13 34 22:=
  checked 214 25677665889388787 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_269:Covers book7_26 1 3 34 22:=
  byIndex 12 ubook7_267 ubook7_268
private theorem ubook7_2610:Covers book7_26 35 3 51 7:=
  checked 191 3681573402953391 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2611:Covers book7_26 35 8 51 12:=
  checked 222 11314454381135406 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2612:Covers book7_26 35 3 51 12:=
  byIndex 7 ubook7_2610 ubook7_2611
private theorem ubook7_2613:Covers book7_26 52 3 67 7:=
  checked 215 4234724235224549 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2614:Covers book7_26 52 8 67 12:=
  checked 234 13957641855324713 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2615:Covers book7_26 52 3 67 12:=
  byIndex 7 ubook7_2613 ubook7_2614
private theorem ubook7_2616:Covers book7_26 35 3 67 12:=
  byTotal 51 ubook7_2612 ubook7_2615
private theorem ubook7_2617:Covers book7_26 35 13 67 22:=
  byTotal 51 (checked 238 33548603342704281 rfl (by decide) (by unfold Allows; decide)) (checked 245 42343042369228733 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_2618:Covers book7_26 35 3 67 22:=
  byIndex 12 ubook7_2616 ubook7_2617
private theorem ubook7_2619:Covers book7_26 1 3 67 22:=
  byTotal 34 ubook7_269 ubook7_2618
private theorem ubook7_2620:Covers book7_26 1 23 34 32:=
  checked 244 46584897669895818 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2621:Covers book7_26 1 33 34 42:=
  checked 257 87898988210022920 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2622:Covers book7_26 1 23 34 42:=
  byIndex 32 ubook7_2620 ubook7_2621
private theorem ubook7_2623:Covers book7_26 35 23 51 32:=
  checked 254 65248607026258143 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2624:Covers book7_26 52 23 67 27:=
  checked 257 64634734278030791 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2625:Covers book7_26 52 28 67 32:=
  checked 260 82573520516864111 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2626:Covers book7_26 52 23 67 32:=
  byIndex 27 ubook7_2624 ubook7_2625
private theorem ubook7_2627:Covers book7_26 35 23 67 32:=
  byTotal 51 ubook7_2623 ubook7_2626
private theorem ubook7_2628:Covers book7_26 35 33 51 42:=
  byIndex 37 (checked 261 89572729283764912 rfl (by decide) (by unfold Allows; decide)) (checked 264 107639247727214742 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_2629:Covers book7_26 52 33 59 37:=
  checked 263 102000877963293153 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2630:Covers book7_26 60 33 67 35:=
  checked 264 98114998687968556 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2631:Covers book7_26 60 36 67 37:=
  checked 265 114208998100028426 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2632:Covers book7_26 60 33 67 37:=
  byIndex 35 ubook7_2630 ubook7_2631
private theorem ubook7_2633:Covers book7_26 52 33 67 37:=
  byTotal 59 ubook7_2629 ubook7_2632
private theorem ubook7_2634:Covers book7_26 52 38 59 42:=
  checked 266 122496372362438711 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2635:Covers book7_26 60 38 63 40:=
  byIndex 39 (checked 266 123939994145402857 rfl (by decide) (by unfold Allows; decide)) (checked 267 125526812742770954 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_2636:Covers book7_26 64 38 67 38:=
  checked 266 115791304116949664 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2637:Covers book7_26 64 39 67 39:=
  dualCheck 276 125713248942257416 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2638:Covers book7_26 64 38 67 39:=
  byIndex 38 ubook7_2636 ubook7_2637
private theorem ubook7_2639:Covers book7_26 64 40 67 40:=
  dualCheck 276 127899951568377575 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_2640:Covers book7_26 64 38 67 40:=
  byIndex 39 ubook7_2638 ubook7_2639
private theorem ubook7_2641:Covers book7_26 60 38 67 40:=
  byTotal 63 ubook7_2635 ubook7_2640
private theorem ubook7_2642:Covers book7_26 60 41 67 42:=
  byTotal 63 (checked 267 129826808822698761 rfl (by decide) (by unfold Allows; decide)) (dualCheck 276 132273356820617895 Duo.p5 rfl (by decide) (by unfold Allows; decide))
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
  byIndex 9 (checked 126 5151161145933712 rfl (by decide) (by unfold Allows; decide)) (checked 235 7083818661659091 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_342:Covers book7_34 23 3 43 15:=
  byIndex 9 (checked 218 5402672265486493 rfl (by decide) (by unfold Allows; decide)) (checked 250 12853306748940798 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_343:Covers book7_34 1 3 43 15:=
  byTotal 22 ubook7_341 ubook7_342
private theorem ubook7_344:Covers book7_34 1 16 43 28:=
  checked 254 38174679766454618 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_345:Covers book7_34 1 3 43 28:=
  byIndex 15 ubook7_343 ubook7_344
private theorem ubook7_346:Covers book7_34 44 3 64 9:=
  checked 242 7136179808702467 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_347:Covers book7_34 44 10 46 10:=
  checked 258 5092328271721597 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_348:Covers book7_34 44 11 46 11:=
  checked 259 5413818635578753 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_349:Covers book7_34 44 10 46 11:=
  byIndex 10 ubook7_347 ubook7_348
private theorem ubook7_3410:Covers book7_34 47 10 49 10:=
  checked 259 5402888431690665 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3411:Covers book7_34 47 11 49 11:=
  checked 260 5744380891428254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3412:Covers book7_34 47 10 49 11:=
  byIndex 10 ubook7_3410 ubook7_3411
private theorem ubook7_3413:Covers book7_34 44 10 49 11:=
  byTotal 46 ubook7_349 ubook7_3412
private theorem ubook7_3414:Covers book7_34 44 12 49 12:=
  checked 261 8885454629468240 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3415:Covers book7_34 44 10 49 12:=
  byIndex 11 ubook7_3413 ubook7_3414
private theorem ubook7_3416:Covers book7_34 50 10 52 10:=
  checked 260 5710651977351095 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3417:Covers book7_34 50 11 52 11:=
  checked 261 6071915889550121 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3418:Covers book7_34 50 10 52 11:=
  byIndex 10 ubook7_3416 ubook7_3417
private theorem ubook7_3419:Covers book7_34 53 10 54 10:=
  checked 260 5932273251034741 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3420:Covers book7_34 53 11 54 11:=
  checked 261 6307746601622780 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3421:Covers book7_34 53 10 54 11:=
  byIndex 10 ubook7_3419 ubook7_3420
private theorem ubook7_3422:Covers book7_34 50 10 54 11:=
  byTotal 52 ubook7_3418 ubook7_3421
private theorem ubook7_3423:Covers book7_34 50 12 54 12:=
  checked 262 9753323769705049 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3424:Covers book7_34 50 10 54 12:=
  byIndex 11 ubook7_3422 ubook7_3423
private theorem ubook7_3425:Covers book7_34 44 10 54 12:=
  byTotal 49 ubook7_3415 ubook7_3424
private theorem ubook7_3426:Covers book7_34 44 13 54 15:=
  checked 262 15267631725785884 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3427:Covers book7_34 44 10 54 15:=
  byIndex 12 ubook7_3425 ubook7_3426
private theorem ubook7_3428:Covers book7_34 55 10 57 10:=
  checked 261 6236241695941313 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3429:Covers book7_34 55 11 57 11:=
  checked 262 6631362685684757 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3430:Covers book7_34 55 10 57 11:=
  byIndex 10 ubook7_3428 ubook7_3429
private theorem ubook7_3431:Covers book7_34 58 10 59 10:=
  checked 261 6456876130573368 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3432:Covers book7_34 58 11 59 11:=
  checked 262 6866148814544861 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3433:Covers book7_34 58 10 59 11:=
  byIndex 10 ubook7_3431 ubook7_3432
private theorem ubook7_3434:Covers book7_34 55 10 59 11:=
  byTotal 57 ubook7_3430 ubook7_3433
private theorem ubook7_3435:Covers book7_34 55 12 59 12:=
  checked 263 10613478623664921 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3436:Covers book7_34 55 10 59 12:=
  byIndex 11 ubook7_3434 ubook7_3435
private theorem ubook7_3437:Covers book7_34 60 10 62 10:=
  checked 262 6757186097210744 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3438:Covers book7_34 60 11 62 11:=
  checked 263 7185838423003376 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3439:Covers book7_34 60 10 62 11:=
  byIndex 10 ubook7_3437 ubook7_3438
private theorem ubook7_3440:Covers book7_34 63 10 64 10:=
  checked 262 6976843037812841 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3441:Covers book7_34 63 11 64 11:=
  checked 263 7419588003906407 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3442:Covers book7_34 63 10 64 11:=
  byIndex 10 ubook7_3440 ubook7_3441
private theorem ubook7_3443:Covers book7_34 60 10 64 11:=
  byTotal 62 ubook7_3439 ubook7_3442
private theorem ubook7_3444:Covers book7_34 60 12 64 12:=
  checked 264 11465981163057945 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3445:Covers book7_34 60 10 64 12:=
  byIndex 11 ubook7_3443 ubook7_3444
private theorem ubook7_3446:Covers book7_34 55 10 64 12:=
  byTotal 59 ubook7_3436 ubook7_3445
private theorem ubook7_3447:Covers book7_34 55 13 64 15:=
  checked 264 17941696554300199 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3448:Covers book7_34 55 10 64 15:=
  byIndex 12 ubook7_3446 ubook7_3447
private theorem ubook7_3449:Covers book7_34 44 10 64 15:=
  byTotal 54 ubook7_3427 ubook7_3448
private theorem ubook7_3450:Covers book7_34 44 3 64 15:=
  byIndex 9 ubook7_346 ubook7_3449
private theorem ubook7_3451:Covers book7_34 65 3 85 9:=
  checked 253 9010529119525517 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3452:Covers book7_34 65 10 67 10:=
  checked 263 7273497531564117 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3453:Covers book7_34 65 11 67 11:=
  checked 264 7735320864101724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3454:Covers book7_34 65 10 67 11:=
  byIndex 10 ubook7_3452 ubook7_3453
private theorem ubook7_3455:Covers book7_34 68 10 70 10:=
  checked 263 7601527980199592 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3456:Covers book7_34 68 11 70 11:=
  checked 264 8084398528495749 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3457:Covers book7_34 68 10 70 11:=
  byIndex 10 ubook7_3455 ubook7_3456
private theorem ubook7_3458:Covers book7_34 65 10 70 11:=
  byTotal 67 ubook7_3454 ubook7_3457
private theorem ubook7_3459:Covers book7_34 65 12 70 12:=
  checked 265 12490273465824086 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3460:Covers book7_34 65 10 70 12:=
  byIndex 11 ubook7_3458 ubook7_3459
private theorem ubook7_3461:Covers book7_34 71 10 73 10:=
  checked 264 7894032401976972 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3462:Covers book7_34 71 11 73 11:=
  checked 265 8395867871854789 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3463:Covers book7_34 71 10 73 11:=
  byIndex 10 ubook7_3461 ubook7_3462
private theorem ubook7_3464:Covers book7_34 74 10 75 10:=
  checked 264 8111755114219076 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3465:Covers book7_34 74 11 75 11:=
  checked 265 8627565571337925 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3466:Covers book7_34 74 10 75 11:=
  byIndex 10 ubook7_3464 ubook7_3465
private theorem ubook7_3467:Covers book7_34 71 10 75 11:=
  byTotal 73 ubook7_3463 ubook7_3466
private theorem ubook7_3468:Covers book7_34 71 12 75 12:=
  checked 266 13327025578283517 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3469:Covers book7_34 71 10 75 12:=
  byIndex 11 ubook7_3467 ubook7_3468
private theorem ubook7_3470:Covers book7_34 65 10 75 12:=
  byTotal 70 ubook7_3460 ubook7_3469
private theorem ubook7_3471:Covers book7_34 65 13 75 15:=
  checked 265 20941518174941076 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3472:Covers book7_34 65 10 75 15:=
  byIndex 12 ubook7_3470 ubook7_3471
private theorem ubook7_3473:Covers book7_34 76 10 78 10:=
  checked 265 8400755212931269 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3474:Covers book7_34 76 11 78 11:=
  checked 266 8935257341517812 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3475:Covers book7_34 76 10 78 11:=
  byIndex 10 ubook7_3473 ubook7_3474
private theorem ubook7_3476:Covers book7_34 79 10 80 10:=
  checked 265 8617522737267383 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3477:Covers book7_34 79 11 80 11:=
  checked 266 9165942059862308 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3478:Covers book7_34 79 10 80 11:=
  byIndex 10 ubook7_3476 ubook7_3477
private theorem ubook7_3479:Covers book7_34 76 10 80 11:=
  byTotal 78 ubook7_3475 ubook7_3478
private theorem ubook7_3480:Covers book7_34 76 12 80 12:=
  checked 266 14219620902680791 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3481:Covers book7_34 76 10 80 12:=
  byIndex 11 ubook7_3479 ubook7_3480
private theorem ubook7_3482:Covers book7_34 81 10 83 10:=
  checked 266 8903006053476650 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3483:Covers book7_34 81 11 83 11:=
  checked 266 9511969137379053 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3484:Covers book7_34 81 10 83 11:=
  byIndex 10 ubook7_3482 ubook7_3483
private theorem ubook7_3485:Covers book7_34 84 10 85 10:=
  checked 266 9118825653693131 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3486:Covers book7_34 84 11 85 11:=
  checked 267 9699481421007371 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3487:Covers book7_34 84 10 85 11:=
  byIndex 10 ubook7_3485 ubook7_3486
private theorem ubook7_3488:Covers book7_34 81 10 85 11:=
  byTotal 83 ubook7_3484 ubook7_3487
private theorem ubook7_3489:Covers book7_34 81 12 85 12:=
  checked 267 15045083352625134 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3490:Covers book7_34 81 10 85 12:=
  byIndex 11 ubook7_3488 ubook7_3489
private theorem ubook7_3491:Covers book7_34 76 10 85 12:=
  byTotal 80 ubook7_3481 ubook7_3490
private theorem ubook7_3492:Covers book7_34 76 13 85 15:=
  checked 267 23530690874361826 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3493:Covers book7_34 76 10 85 15:=
  byIndex 12 ubook7_3491 ubook7_3492
private theorem ubook7_3494:Covers book7_34 65 10 85 15:=
  byTotal 75 ubook7_3472 ubook7_3493
private theorem ubook7_3495:Covers book7_34 65 3 85 15:=
  byIndex 9 ubook7_3451 ubook7_3494
private theorem ubook7_3496:Covers book7_34 44 3 85 15:=
  byTotal 64 ubook7_3450 ubook7_3495
private theorem ubook7_3497:Covers book7_34 44 16 85 28:=
  checked 264 71815186098717144 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_3498:Covers book7_34 44 3 85 28:=
  byIndex 15 ubook7_3496 ubook7_3497
private theorem ubook7_3499:Covers book7_34 1 3 85 28:=
  byTotal 43 ubook7_345 ubook7_3498
private theorem ubook7_34100:Covers book7_34 86 3 107 9:=
  checked 260 10996399212355988 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34101:Covers book7_34 86 10 88 10:=
  checked 266 9442555054017852 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34102:Covers book7_34 86 11 88 11:=
  checked 267 10043996781770865 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34103:Covers book7_34 86 10 88 11:=
  byIndex 10 ubook7_34101 ubook7_34102
private theorem ubook7_34104:Covers book7_34 89 10 91 10:=
  checked 267 9723080409455794 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34105:Covers book7_34 89 11 91 11:=
  checked 267 10388512142534358 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34106:Covers book7_34 89 10 91 11:=
  byIndex 10 ubook7_34104 ubook7_34105
private theorem ubook7_34107:Covers book7_34 86 10 91 11:=
  byTotal 88 ubook7_34103 ubook7_34106
private theorem ubook7_34108:Covers book7_34 86 12 91 12:=
  checked 268 16040297984021155 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34109:Covers book7_34 86 10 91 12:=
  byIndex 11 ubook7_34107 ubook7_34108
private theorem ubook7_34110:Covers book7_34 92 10 94 10:=
  checked 267 10045396157497316 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34111:Covers book7_34 92 11 94 11:=
  checked 268 10685791831632366 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34112:Covers book7_34 92 10 94 11:=
  byIndex 10 ubook7_34110 ubook7_34111
private theorem ubook7_34113:Covers book7_34 95 10 96 10:=
  checked 267 10260273322858331 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34114:Covers book7_34 95 11 96 11:=
  checked 268 10914471028441407 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34115:Covers book7_34 95 10 96 11:=
  byIndex 10 ubook7_34113 ubook7_34114
private theorem ubook7_34116:Covers book7_34 92 10 96 11:=
  byTotal 94 ubook7_34112 ubook7_34115
private theorem ubook7_34117:Covers book7_34 92 12 96 12:=
  checked 268 16925135770730884 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34118:Covers book7_34 92 10 96 12:=
  byIndex 11 ubook7_34116 ubook7_34117
private theorem ubook7_34119:Covers book7_34 86 10 96 12:=
  byTotal 91 ubook7_34109 ubook7_34118
private theorem ubook7_34120:Covers book7_34 86 13 96 15:=
  checked 268 26466858900580904 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34121:Covers book7_34 86 10 96 15:=
  byIndex 12 ubook7_34119 ubook7_34120
private theorem ubook7_34122:Covers book7_34 97 10 99 10:=
  checked 268 10536049888304735 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34123:Covers book7_34 97 11 99 11:=
  checked 268 11257489823654968 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34124:Covers book7_34 97 10 99 11:=
  byIndex 10 ubook7_34122 ubook7_34123
private theorem ubook7_34125:Covers book7_34 100 10 102 10:=
  checked 268 10856965181528399 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34126:Covers book7_34 100 11 102 11:=
  checked 269 11549667267489431 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34127:Covers book7_34 100 10 102 11:=
  byIndex 10 ubook7_34125 ubook7_34126
private theorem ubook7_34128:Covers book7_34 97 10 102 11:=
  byTotal 99 ubook7_34124 ubook7_34127
private theorem ubook7_34129:Covers book7_34 97 12 102 12:=
  checked 269 17907815716009978 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34130:Covers book7_34 97 10 102 12:=
  byIndex 11 ubook7_34128 ubook7_34129
private theorem ubook7_34131:Covers book7_34 103 10 105 10:=
  checked 268 11177880474752063 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34132:Covers book7_34 103 11 105 11:=
  checked 269 11891200749525616 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34133:Covers book7_34 103 10 105 11:=
  byIndex 10 ubook7_34131 ubook7_34132
private theorem ubook7_34134:Covers book7_34 106 10 107 10:=
  checked 269 11341928272752488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34135:Covers book7_34 106 11 107 11:=
  checked 269 12118889737549739 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34136:Covers book7_34 106 10 107 11:=
  byIndex 10 ubook7_34134 ubook7_34135
private theorem ubook7_34137:Covers book7_34 103 10 107 11:=
  byTotal 105 ubook7_34133 ubook7_34136
private theorem ubook7_34138:Covers book7_34 103 12 107 12:=
  checked 269 18788819570905893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34139:Covers book7_34 103 10 107 12:=
  byIndex 11 ubook7_34137 ubook7_34138
private theorem ubook7_34140:Covers book7_34 97 10 107 12:=
  byTotal 102 ubook7_34130 ubook7_34139
private theorem ubook7_34141:Covers book7_34 97 13 107 15:=
  checked 269 29377460761730200 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34142:Covers book7_34 97 10 107 15:=
  byIndex 12 ubook7_34140 ubook7_34141
private theorem ubook7_34143:Covers book7_34 86 10 107 15:=
  byTotal 96 ubook7_34121 ubook7_34142
private theorem ubook7_34144:Covers book7_34 86 3 107 15:=
  byIndex 9 ubook7_34100 ubook7_34143
private theorem ubook7_34145:Covers book7_34 108 3 128 9:=
  checked 264 12929580603822736 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34146:Covers book7_34 108 10 110 10:=
  checked 269 11661453640893766 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34147:Covers book7_34 108 11 110 11:=
  checked 269 12460423219585925 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34148:Covers book7_34 108 10 110 11:=
  byIndex 10 ubook7_34146 ubook7_34147
private theorem ubook7_34149:Covers book7_34 111 10 113 10:=
  checked 269 11980979009035044 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34150:Covers book7_34 111 11 113 11:=
  checked 270 12745956291007290 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34151:Covers book7_34 111 10 113 11:=
  byIndex 10 ubook7_34149 ubook7_34150
private theorem ubook7_34152:Covers book7_34 108 10 113 11:=
  byTotal 110 ubook7_34148 ubook7_34151
private theorem ubook7_34153:Covers book7_34 108 12 113 12:=
  checked 270 19759072616645938 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34154:Covers book7_34 108 10 113 12:=
  byIndex 11 ubook7_34152 ubook7_34153
private theorem ubook7_34155:Covers book7_34 114 10 116 10:=
  checked 269 12300504377176322 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34156:Covers book7_34 114 11 116 11:=
  checked 270 13086011871817342 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34157:Covers book7_34 114 10 116 11:=
  byIndex 10 ubook7_34155 ubook7_34156
private theorem ubook7_34158:Covers book7_34 117 10 118 10:=
  checked 270 12458845716585126 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34159:Covers book7_34 117 11 118 11:=
  checked 270 13312715592357376 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34160:Covers book7_34 117 10 118 11:=
  byIndex 10 ubook7_34158 ubook7_34159
private theorem ubook7_34161:Covers book7_34 114 10 118 11:=
  byTotal 116 ubook7_34157 ubook7_34160
private theorem ubook7_34162:Covers book7_34 114 12 118 12:=
  checked 270 20636269083461195 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34163:Covers book7_34 114 10 118 12:=
  byIndex 11 ubook7_34161 ubook7_34162
private theorem ubook7_34164:Covers book7_34 108 10 118 12:=
  byTotal 113 ubook7_34154 ubook7_34163
private theorem ubook7_34165:Covers book7_34 108 13 118 15:=
  checked 270 32262734566318471 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34166:Covers book7_34 108 10 118 15:=
  byIndex 12 ubook7_34164 ubook7_34165
private theorem ubook7_34167:Covers book7_34 119 10 121 10:=
  checked 270 12776989061615613 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34168:Covers book7_34 119 11 121 11:=
  checked 270 13652771173167428 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34169:Covers book7_34 119 10 121 11:=
  byIndex 10 ubook7_34167 ubook7_34168
private theorem ubook7_34170:Covers book7_34 122 10 123 10:=
  checked 270 12989084624969271 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34171:Covers book7_34 122 11 123 11:=
  checked 271 13819149194784110 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34172:Covers book7_34 122 10 123 11:=
  byIndex 10 ubook7_34170 ubook7_34171
private theorem ubook7_34173:Covers book7_34 119 10 123 11:=
  byTotal 121 ubook7_34169 ubook7_34172
private theorem ubook7_34174:Covers book7_34 119 12 123 12:=
  checked 271 21419656481518193 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34175:Covers book7_34 119 10 123 12:=
  byIndex 11 ubook7_34173 ubook7_34174
private theorem ubook7_34176:Covers book7_34 124 10 126 10:=
  checked 270 13307227969999758 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34177:Covers book7_34 124 11 126 11:=
  checked 271 14157741603613644 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34178:Covers book7_34 124 10 126 11:=
  byIndex 10 ubook7_34176 ubook7_34177
private theorem ubook7_34179:Covers book7_34 127 10 128 10:=
  checked 271 13460586975974665 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34180:Covers book7_34 127 11 128 11:=
  checked 271 14383469876166667 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34181:Covers book7_34 127 10 128 11:=
  byIndex 10 ubook7_34179 ubook7_34180
private theorem ubook7_34182:Covers book7_34 124 10 128 11:=
  byTotal 126 ubook7_34178 ubook7_34181
private theorem ubook7_34183:Covers book7_34 124 12 128 12:=
  checked 271 22293076140338748 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34184:Covers book7_34 124 10 128 12:=
  byIndex 11 ubook7_34182 ubook7_34183
private theorem ubook7_34185:Covers book7_34 119 10 128 12:=
  byTotal 123 ubook7_34175 ubook7_34184
private theorem ubook7_34186:Covers book7_34 119 13 128 15:=
  checked 271 34850189121544204 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34187:Covers book7_34 119 10 128 15:=
  byIndex 12 ubook7_34185 ubook7_34186
private theorem ubook7_34188:Covers book7_34 108 10 128 15:=
  byTotal 118 ubook7_34166 ubook7_34187
private theorem ubook7_34189:Covers book7_34 108 3 128 15:=
  byIndex 9 ubook7_34145 ubook7_34188
private theorem ubook7_34190:Covers book7_34 86 3 128 15:=
  byTotal 107 ubook7_34144 ubook7_34189
private theorem ubook7_34191:Covers book7_34 86 16 107 22:=
  checked 270 59239578192837593 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34192:Covers book7_34 86 23 107 28:=
  checked 272 87190368456019038 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34193:Covers book7_34 86 16 107 28:=
  byIndex 22 ubook7_34191 ubook7_34192
private theorem ubook7_34194:Covers book7_34 108 16 128 22:=
  checked 271 70562773456819310 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34195:Covers book7_34 108 23 128 28:=
  checked 274 103388485107813683 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34196:Covers book7_34 108 16 128 28:=
  byIndex 22 ubook7_34194 ubook7_34195
private theorem ubook7_34197:Covers book7_34 86 16 128 28:=
  byTotal 107 ubook7_34193 ubook7_34196
private theorem ubook7_34198:Covers book7_34 86 3 128 28:=
  byIndex 15 ubook7_34190 ubook7_34197
private theorem ubook7_34199:Covers book7_34 129 3 149 9:=
  byTotal 139 (checked 267 13859506841490045 rfl (by decide) (by unfold Allows; decide)) (byIndex 6 (checked 269 6553532505092479 rfl (by decide) (by unfold Allows; decide)) (checked 270 14666030636405744 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook7_34200:Covers book7_34 129 10 131 10:=
  checked 271 13777361111588281 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34201:Covers book7_34 129 11 131 11:=
  checked 271 14722062284996202 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34202:Covers book7_34 129 10 131 11:=
  byIndex 10 ubook7_34200 ubook7_34201
private theorem ubook7_34203:Covers book7_34 132 10 134 10:=
  checked 271 14094135247201897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34204:Covers book7_34 132 11 134 11:=
  checked 271 15060654693825736 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34205:Covers book7_34 132 10 134 11:=
  byIndex 10 ubook7_34203 ubook7_34204
private theorem ubook7_34206:Covers book7_34 129 10 134 11:=
  byTotal 131 ubook7_34202 ubook7_34205
private theorem ubook7_34207:Covers book7_34 129 12 134 12:=
  checked 271 23341179730923414 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34208:Covers book7_34 129 10 134 12:=
  byIndex 11 ubook7_34206 ubook7_34207
private theorem ubook7_34209:Covers book7_34 135 10 137 10:=
  checked 271 14410909382815513 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34210:Covers book7_34 135 11 137 11:=
  checked 272 15332592552840181 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34211:Covers book7_34 135 10 137 11:=
  byIndex 10 ubook7_34209 ubook7_34210
private theorem ubook7_34212:Covers book7_34 138 10 139 10:=
  checked 271 14622092139891257 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34213:Covers book7_34 138 11 139 11:=
  checked 272 15557352629807583 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34214:Covers book7_34 138 10 139 11:=
  byIndex 10 ubook7_34212 ubook7_34213
private theorem ubook7_34215:Covers book7_34 135 10 139 11:=
  byTotal 137 ubook7_34211 ubook7_34214
private theorem ubook7_34216:Covers book7_34 135 12 139 12:=
  checked 272 24109491857739773 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34217:Covers book7_34 135 10 139 12:=
  byIndex 11 ubook7_34215 ubook7_34216
private theorem ubook7_34218:Covers book7_34 129 10 139 12:=
  byTotal 134 ubook7_34208 ubook7_34217
private theorem ubook7_34219:Covers book7_34 129 13 139 15:=
  checked 272 37686965662722253 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34220:Covers book7_34 129 10 139 15:=
  byIndex 12 ubook7_34218 ubook7_34219
private theorem ubook7_34221:Covers book7_34 140 10 142 10:=
  checked 272 14874224283855996 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34222:Covers book7_34 140 11 142 11:=
  checked 272 15894492745258687 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34223:Covers book7_34 140 10 142 11:=
  byIndex 10 ubook7_34221 ubook7_34222
private theorem ubook7_34224:Covers book7_34 143 10 144 10:=
  checked 272 15084501021317602 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34225:Covers book7_34 143 11 144 11:=
  checked 272 16119252822226089 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34226:Covers book7_34 143 10 144 11:=
  byIndex 10 ubook7_34224 ubook7_34225
private theorem ubook7_34227:Covers book7_34 140 10 144 11:=
  byTotal 142 ubook7_34223 ubook7_34226
private theorem ubook7_34228:Covers book7_34 140 12 144 12:=
  checked 272 24979162788922463 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34229:Covers book7_34 140 10 144 12:=
  byIndex 11 ubook7_34227 ubook7_34228
private theorem ubook7_34230:Covers book7_34 145 10 147 10:=
  checked 272 15399916127510012 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34231:Covers book7_34 145 11 147 11:=
  checked 272 16456392937677192 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34232:Covers book7_34 145 10 147 11:=
  byIndex 10 ubook7_34230 ubook7_34231
private theorem ubook7_34233:Covers book7_34 148 10 149 10:=
  checked 272 15610192864971618 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34234:Covers book7_34 148 11 149 11:=
  checked 272 16681153014644594 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34235:Covers book7_34 148 10 149 11:=
  byIndex 10 ubook7_34233 ubook7_34234
private theorem ubook7_34236:Covers book7_34 145 10 149 11:=
  byTotal 147 ubook7_34232 ubook7_34235
private theorem ubook7_34237:Covers book7_34 145 12 149 12:=
  checked 273 25737000473770377 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34238:Covers book7_34 145 10 149 12:=
  byIndex 11 ubook7_34236 ubook7_34237
private theorem ubook7_34239:Covers book7_34 140 10 149 12:=
  byTotal 144 ubook7_34229 ubook7_34238
private theorem ubook7_34240:Covers book7_34 140 13 149 15:=
  checked 273 40228694994739941 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34241:Covers book7_34 140 10 149 15:=
  byIndex 12 ubook7_34239 ubook7_34240
private theorem ubook7_34242:Covers book7_34 129 10 149 15:=
  byTotal 139 ubook7_34220 ubook7_34241
private theorem ubook7_34243:Covers book7_34 129 3 149 15:=
  byIndex 9 ubook7_34199 ubook7_34242
private theorem ubook7_34244:Covers book7_34 150 3 160 6:=
  checked 270 7008601773998143 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34245:Covers book7_34 150 7 160 9:=
  checked 271 15683899941358103 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34246:Covers book7_34 150 3 160 9:=
  byIndex 6 ubook7_34244 ubook7_34245
private theorem ubook7_34247:Covers book7_34 161 3 170 6:=
  checked 271 7416013796623371 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34248:Covers book7_34 161 7 170 9:=
  checked 272 16595063393834653 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34249:Covers book7_34 161 3 170 9:=
  byIndex 6 ubook7_34247 ubook7_34248
private theorem ubook7_34250:Covers book7_34 150 3 170 9:=
  byTotal 160 ubook7_34246 ubook7_34249
private theorem ubook7_34251:Covers book7_34 150 10 152 10:=
  checked 272 15925607971164028 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34252:Covers book7_34 150 11 152 11:=
  checked 273 16944743848791735 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34253:Covers book7_34 150 10 152 11:=
  byIndex 10 ubook7_34251 ubook7_34252
private theorem ubook7_34254:Covers book7_34 153 10 155 10:=
  checked 272 16241023077356437 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34255:Covers book7_34 153 11 155 11:=
  checked 273 17280438755869532 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34256:Covers book7_34 153 10 155 11:=
  byIndex 10 ubook7_34254 ubook7_34255
private theorem ubook7_34257:Covers book7_34 150 10 155 11:=
  byTotal 152 ubook7_34253 ubook7_34256
private theorem ubook7_34258:Covers book7_34 150 12 155 12:=
  checked 273 26776137859217061 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34259:Covers book7_34 150 10 155 12:=
  byIndex 11 ubook7_34257 ubook7_34258
private theorem ubook7_34260:Covers book7_34 156 10 158 10:=
  checked 273 16484953150831043 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34261:Covers book7_34 156 11 158 11:=
  checked 273 17616133662947330 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34262:Covers book7_34 156 10 158 11:=
  byIndex 10 ubook7_34260 ubook7_34261
private theorem ubook7_34263:Covers book7_34 159 10 160 10:=
  checked 273 16694328925555286 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34264:Covers book7_34 159 11 160 11:=
  checked 273 17839930267665861 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34265:Covers book7_34 159 10 160 11:=
  byIndex 10 ubook7_34263 ubook7_34264
private theorem ubook7_34266:Covers book7_34 156 10 160 11:=
  byTotal 158 ubook7_34262 ubook7_34265
private theorem ubook7_34267:Covers book7_34 156 12 160 12:=
  checked 273 27642085680422632 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34268:Covers book7_34 156 10 160 12:=
  byIndex 11 ubook7_34266 ubook7_34267
private theorem ubook7_34269:Covers book7_34 150 10 160 12:=
  byTotal 155 ubook7_34259 ubook7_34268
private theorem ubook7_34270:Covers book7_34 150 13 160 15:=
  checked 273 43204565312406315 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34271:Covers book7_34 150 10 160 15:=
  byIndex 12 ubook7_34269 ubook7_34270
private theorem ubook7_34272:Covers book7_34 161 10 163 10:=
  checked 273 17008392587641650 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34273:Covers book7_34 161 11 163 11:=
  checked 273 18175625174743659 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34274:Covers book7_34 161 10 163 11:=
  byIndex 10 ubook7_34272 ubook7_34273
private theorem ubook7_34275:Covers book7_34 164 10 165 10:=
  checked 273 17217768362365893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34276:Covers book7_34 164 11 165 11:=
  checked 273 18399421779462190 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34277:Covers book7_34 164 10 165 11:=
  byIndex 10 ubook7_34275 ubook7_34276
private theorem ubook7_34278:Covers book7_34 161 10 165 11:=
  byTotal 163 ubook7_34274 ubook7_34277
private theorem ubook7_34279:Covers book7_34 161 12 165 12:=
  checked 273 28508033501628202 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34280:Covers book7_34 161 10 165 12:=
  byIndex 11 ubook7_34278 ubook7_34279
private theorem ubook7_34281:Covers book7_34 166 10 168 10:=
  checked 273 17531832024452257 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34282:Covers book7_34 166 11 168 11:=
  checked 273 18735116686539988 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34283:Covers book7_34 166 10 168 11:=
  byIndex 10 ubook7_34281 ubook7_34282
private theorem ubook7_34284:Covers book7_34 169 10 170 10:=
  checked 273 17741207799176499 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34285:Covers book7_34 169 11 170 11:=
  checked 274 18877501631854402 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34286:Covers book7_34 169 10 170 11:=
  byIndex 10 ubook7_34284 ubook7_34285
private theorem ubook7_34287:Covers book7_34 166 10 170 11:=
  byTotal 168 ubook7_34283 ubook7_34286
private theorem ubook7_34288:Covers book7_34 166 12 170 12:=
  checked 274 29247522894376351 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34289:Covers book7_34 166 10 170 12:=
  byIndex 11 ubook7_34287 ubook7_34288
private theorem ubook7_34290:Covers book7_34 161 10 170 12:=
  byTotal 165 ubook7_34280 ubook7_34289
private theorem ubook7_34291:Covers book7_34 161 13 170 15:=
  checked 274 45711786250570283 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34292:Covers book7_34 161 10 170 15:=
  byIndex 12 ubook7_34290 ubook7_34291
private theorem ubook7_34293:Covers book7_34 150 10 170 15:=
  byTotal 160 ubook7_34271 ubook7_34292
private theorem ubook7_34294:Covers book7_34 150 3 170 15:=
  byIndex 9 ubook7_34250 ubook7_34293
private theorem ubook7_34295:Covers book7_34 129 3 170 15:=
  byTotal 149 ubook7_34243 ubook7_34294
private theorem ubook7_34296:Covers book7_34 129 16 139 22:=
  checked 273 75962374499231174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34297:Covers book7_34 140 16 149 19:=
  checked 273 60099339458851255 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34298:Covers book7_34 140 20 149 22:=
  checked 274 81077886161411525 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34299:Covers book7_34 140 16 149 22:=
  byIndex 19 ubook7_34297 ubook7_34298
private theorem ubook7_34300:Covers book7_34 129 16 149 22:=
  byTotal 139 ubook7_34296 ubook7_34299
private theorem ubook7_34301:Covers book7_34 129 23 139 28:=
  byIndex 25 (checked 275 98038833700639547 rfl (by decide) (by unfold Allows; decide)) (checked 275 111785960215868748 rfl (by decide) (by unfold Allows; decide))
private theorem ubook7_34302:Covers book7_34 140 23 149 25:=
  checked 275 105094210895253467 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34303:Covers book7_34 140 26 149 28:=
  checked 276 119310249881350182 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34304:Covers book7_34 140 23 149 28:=
  byIndex 25 ubook7_34302 ubook7_34303
private theorem ubook7_34305:Covers book7_34 129 23 149 28:=
  byTotal 139 ubook7_34301 ubook7_34304
private theorem ubook7_34306:Covers book7_34 129 16 149 28:=
  byIndex 22 ubook7_34300 ubook7_34305
private theorem ubook7_34307:Covers book7_34 150 16 160 19:=
  checked 274 64263116028438217 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34308:Covers book7_34 150 20 160 22:=
  checked 275 86691804774141029 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34309:Covers book7_34 150 16 160 22:=
  byIndex 19 ubook7_34307 ubook7_34308
private theorem ubook7_34310:Covers book7_34 161 16 170 19:=
  checked 274 68285195354178205 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34311:Covers book7_34 161 20 170 22:=
  checked 275 92114741140422067 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34312:Covers book7_34 161 16 170 22:=
  byIndex 19 ubook7_34310 ubook7_34311
private theorem ubook7_34313:Covers book7_34 150 16 170 22:=
  byTotal 160 ubook7_34309 ubook7_34312
private theorem ubook7_34314:Covers book7_34 150 23 160 25:=
  byTotal 155 (checked 275 109327437212021819 rfl (by decide) (by unfold Allows; decide)) (byIndex 24 (checked 276 109333701609993733 rfl (by decide) (by unfold Allows; decide)) (checked 276 112366895383551925 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook7_34315:Covers book7_34 150 26 160 28:=
  byTotal 155 (dualCheck 282 120956262283277091 Duo.p9 rfl (by decide) (by unfold Allows; decide)) (byIndex 27 (checked 276 118433282930668309 rfl (by decide) (by unfold Allows; decide)) (checked 276 128121520957946004 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook7_34316:Covers book7_34 150 23 160 28:=
  byIndex 25 ubook7_34314 ubook7_34315
private theorem ubook7_34317:Covers book7_34 161 23 165 24:=
  byTotal 163 (byIndex 23 (checked 276 90638913402892835 rfl (by decide) (by unfold Allows; decide)) (checked 276 111384387523400254 rfl (by decide) (by unfold Allows; decide))) (byIndex 23 (checked 276 91752123012360001 rfl (by decide) (by unfold Allows; decide)) (checked 276 112751511465671268 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook7_34318:Covers book7_34 161 25 165 25:=
  checked 276 115879624804529686 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34319:Covers book7_34 161 23 165 25:=
  byIndex 24 ubook7_34317 ubook7_34318
private theorem ubook7_34320:Covers book7_34 166 23 168 23:=
  checked 276 93421937426560750 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34321:Covers book7_34 166 24 168 24:=
  dualCheck 282 111888399015505444 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34322:Covers book7_34 166 23 168 24:=
  byIndex 23 ubook7_34320 ubook7_34321
private theorem ubook7_34323:Covers book7_34 169 23 170 23:=
  checked 276 94535147036027916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34324:Covers book7_34 169 24 170 24:=
  dualCheck 282 113221473724763737 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34325:Covers book7_34 169 23 170 24:=
  byIndex 23 ubook7_34323 ubook7_34324
private theorem ubook7_34326:Covers book7_34 166 23 170 24:=
  byTotal 168 ubook7_34322 ubook7_34325
private theorem ubook7_34327:Covers book7_34 166 25 170 25:=
  dualCheck 282 116361978036351337 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34328:Covers book7_34 166 23 170 25:=
  byIndex 24 ubook7_34326 ubook7_34327
private theorem ubook7_34329:Covers book7_34 161 23 170 25:=
  byTotal 165 ubook7_34319 ubook7_34328
private theorem ubook7_34330:Covers book7_34 161 26 165 27:=
  checked 276 122135851482246523 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34331:Covers book7_34 161 28 165 28:=
  checked 277 131556655319824402 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34332:Covers book7_34 161 26 165 28:=
  byIndex 27 ubook7_34330 ubook7_34331
private theorem ubook7_34333:Covers book7_34 166 26 170 27:=
  dualCheck 282 122642986659526537 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook7_34334:Covers book7_34 166 28 170 28:=
  dualCheck 282 132672380170231934 Duo.p9 rfl (by decide) (by unfold Allows; decide)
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
