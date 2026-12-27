import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy304x3row0 : UnitChain72 465204 502271 12000000000000000 304:=by
 refine unitStep72 2096848 5604 465 433595 518013 465 658 37214 268981 (by decide +kernel) ?_
 refine unitStep72 2091547 12055 456 430369 535589 453 687 45744 265665 (by decide +kernel) ?_
 refine unitStep72 2085096 16500 444 428147 547694 436 749 63113 263742 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy304x3row1 : UnitChain72 467504 497625 12000000000000000 304:=by
 refine unitStep72 2096848 5576 467 433609 513293 467 651 35329 268998 (by decide +kernel) ?_
 refine unitStep72 2091575 12100 458 430347 531068 455 679 43591 265634 (by decide +kernel) ?_
 refine unitStep72 2085051 16500 446 428147 543050 438 740 60618 263748 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy304x3 {l c:ℕ} (lo:304≤c) (hi:c≤329) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-9204),109,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x3row1
private theorem unitBuy304x8row0 : UnitChain72 413205 502135 4400000000000000 304:=by
 refine unitStep72 2096848 4345 413 434224 514393 413 920 110387 269762 (by decide +kernel) ?_
 refine unitStep72 2092806 8707 406 432043 526277 403 980 127701 267575 (by decide +kernel) ?_
 refine unitStep72 2088444 13626 398 429584 539678 392 1059 150353 265090 (by decide +kernel) ?_
 refine unitStep72 2083525 16500 389 428147 547503 380 1183 185917 263941 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy304x8row1 : UnitChain72 415505 497489 4400000000000000 304:=by
 refine unitStep72 2096848 4670 415 434062 510635 415 904 105876 269561 (by decide +kernel) ?_
 refine unitStep72 2092481 9034 408 431880 522524 405 963 122813 267414 (by decide +kernel) ?_
 refine unitStep72 2088117 13916 400 429439 535825 394 1038 144357 264953 (by decide +kernel) ?_
 refine unitStep72 2083235 16500 391 428147 542859 382 1158 178750 263978 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy304x8 {l c:ℕ} (lo:304≤c) (hi:c≤329) (s:8*l≤c):UnitCoupon72 l c 4400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(42795),41,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x8row1
private theorem unitBuy304x36row0 : UnitChain72 388905 502071 2627000000000000 304:=by
 refine unitStep72 2096848 1196 389 435799 505721 389 1158 179053 271722 (by decide +kernel) ?_
 refine unitStep72 2095955 2092 387 435351 508161 387 1177 184592 271280 (by decide +kernel) ?_
 refine unitStep72 2095059 2998 386 434898 510630 385 1197 190403 270831 (by decide +kernel) ?_
 refine unitStep72 2094153 4344 384 434225 514297 382 1228 199401 270110 (by decide +kernel) ?_
 refine unitStep72 2092807 5743 382 433525 518109 379 1262 209228 269413 (by decide +kernel) ?_
 refine unitStep72 2091408 7622 379 432586 523228 375 1309 222855 268427 (by decide +kernel) ?_
 refine unitStep72 2089529 9584 376 431605 528573 371 1361 237895 267451 (by decide +kernel) ?_
 refine unitStep72 2087567 12088 372 430353 535395 366 1432 258396 266152 (by decide +kernel) ?_
 refine unitStep72 2085063 15235 368 428779 543970 360 1529 286325 264526 (by decide +kernel) ?_
 refine unitStep72 2081916 16500 362 428147 547412 352 1724 343189 264145 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy304x36row1 : UnitChain72 391205 497425 2627000000000000 304:=by
 refine unitStep72 2096848 1516 391 435639 501949 391 1133 171757 271523 (by decide +kernel) ?_
 refine unitStep72 2095635 2839 389 434977 505554 388 1160 179640 270855 (by decide +kernel) ?_
 refine unitStep72 2094312 3767 387 434513 508081 386 1180 185437 270448 (by decide +kernel) ?_
 refine unitStep72 2093384 5103 385 433845 511721 383 1211 194380 269737 (by decide +kernel) ?_
 refine unitStep72 2092048 6490 383 433152 515500 380 1243 203674 269048 (by decide +kernel) ?_
 refine unitStep72 2090661 8349 380 432222 520565 376 1289 216977 268071 (by decide +kernel) ?_
 refine unitStep72 2088802 10290 377 431252 525853 372 1339 231445 267107 (by decide +kernel) ?_
 refine unitStep72 2086861 13242 373 429776 533896 366 1422 255372 265528 (by decide +kernel) ?_
 refine unitStep72 2083909 16500 368 428147 542772 359 1540 289376 263893 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy304x36 {l c:ℕ} (lo:304≤c) (hi:c≤329) (s:36*l≤c):UnitCoupon72 l c 2627000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(67095),9,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x36row1
private theorem unitBuy330x3row0 : UnitChain72 466463 502301 12000000000000000 330:=by
 refine unitStep72 2096822 5084 466 433855 516626 466 656 36601 269307 (by decide +kernel) ?_
 refine unitStep72 2092067 11025 458 430884 532814 455 682 44275 266235 (by decide +kernel) ?_
 refine unitStep72 2086126 16500 447 428147 547727 440 731 58115 263612 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy330x3row1 : UnitChain72 468763 497655 12000000000000000 330:=by
 refine unitStep72 2096822 4522 469 434136 510451 469 647 34114 269656 (by decide +kernel) ?_
 refine unitStep72 2092629 10516 461 431139 526783 458 672 41504 266479 (by decide +kernel) ?_
 refine unitStep72 2086635 16500 450 428147 543084 443 717 54336 263548 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy330x3 {l c:ℕ} (lo:330≤c) (hi:c≤374) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-10463),124,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x3row1
private theorem unitBuy330x8row0 : UnitChain72 409342 502145 3586000000000000 330:=by
 refine unitStep72 2096822 842 409 435976 504850 409 966 123451 271947 (by decide +kernel) ?_
 refine unitStep72 2096309 1276 408 435759 506032 408 972 125215 271742 (by decide +kernel) ?_
 refine unitStep72 2095875 1306 408 435744 506114 408 973 125454 271780 (by decide +kernel) ?_
 refine unitStep72 2095845 1707 407 435543 507206 407 979 127205 271533 (by decide +kernel) ?_
 refine unitStep72 2095444 2136 407 435329 508375 406 985 128977 271318 (by decide +kernel) ?_
 refine unitStep72 2095015 2567 406 435113 509549 405 992 130978 271105 (by decide +kernel) ?_
 refine unitStep72 2094584 2999 405 434897 510726 404 999 132987 270891 (by decide +kernel) ?_
 refine unitStep72 2094152 3838 404 434478 513012 402 1012 136783 270425 (by decide +kernel) ?_
 refine unitStep72 2093313 4302 403 434246 514276 401 1020 139054 270245 (by decide +kernel) ?_
 refine unitStep72 2092849 5150 402 433822 516586 399 1034 143115 269777 (by decide +kernel) ?_
 refine unitStep72 2092001 5619 401 433587 517864 398 1042 145410 269594 (by decide +kernel) ?_
 refine unitStep72 2091532 6063 400 433365 519073 397 1049 147469 269379 (by decide +kernel) ?_
 refine unitStep72 2091088 6922 399 432936 521414 395 1065 152038 268903 (by decide +kernel) ?_
 refine unitStep72 2090229 7815 397 432489 523846 393 1081 156658 268458 (by decide +kernel) ?_
 refine unitStep72 2089336 8718 396 432038 526307 391 1097 161311 268013 (by decide +kernel) ?_
 refine unitStep72 2088433 10055 394 431369 529949 388 1123 168785 267299 (by decide +kernel) ?_
 refine unitStep72 2087096 11441 392 430676 533726 385 1151 176818 266612 (by decide +kernel) ?_
 refine unitStep72 2085710 13292 389 429751 538768 381 1190 188020 265644 (by decide +kernel) ?_
 refine unitStep72 2083859 15215 386 428789 544008 377 1232 200098 264691 (by decide +kernel) ?_
 refine unitStep72 2081936 16500 382 428147 547506 372 1299 219409 264143 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy330x8row1 : UnitChain72 411642 497499 3586000000000000 330:=by
 refine unitStep72 2096822 795 412 435999 500079 412 943 116844 271975 (by decide +kernel) ?_
 refine unitStep72 2096356 1223 411 435785 501244 411 949 118582 271769 (by decide +kernel) ?_
 refine unitStep72 2095928 1649 410 435572 502405 410 955 120325 271559 (by decide +kernel) ?_
 refine unitStep72 2095502 2474 409 435160 504653 408 967 123812 271100 (by decide +kernel) ?_
 refine unitStep72 2094677 2929 408 434932 505892 407 974 125810 270923 (by decide +kernel) ?_
 refine unitStep72 2094222 3762 407 434516 508162 405 987 129556 270464 (by decide +kernel) ?_
 refine unitStep72 2093389 4624 405 434085 510510 403 1000 133343 270035 (by decide +kernel) ?_
 refine unitStep72 2092527 5494 404 433650 512880 401 1014 137380 269605 (by decide +kernel) ?_
 refine unitStep72 2091657 6368 402 433213 515261 399 1029 141671 269174 (by decide +kernel) ?_
 refine unitStep72 2090783 7248 401 432773 517659 397 1044 145991 268739 (by decide +kernel) ?_
 refine unitStep72 2089903 8550 399 432122 521206 394 1067 152618 268044 (by decide +kernel) ?_
 refine unitStep72 2088601 9476 397 431659 523728 392 1083 157260 267637 (by decide +kernel) ?_
 refine unitStep72 2087675 10807 395 430993 527354 389 1108 164459 266930 (by decide +kernel) ?_
 refine unitStep72 2086344 12182 393 430306 531101 386 1135 172212 266250 (by decide +kernel) ?_
 refine unitStep72 2084969 14018 390 429388 536103 382 1173 183110 265290 (by decide +kernel) ?_
 refine unitStep72 2083133 15925 387 428434 541298 378 1214 194879 264345 (by decide +kernel) ?_
 refine unitStep72 2081226 16500 383 428147 542861 372 1300 219721 264233 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy330x8 {l c:ℕ} (lo:330≤c) (hi:c≤374) (s:8*l≤c):UnitCoupon72 l c 3586000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_46455,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(46658),46,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x8row1
private theorem unitBuy330x36row0 : UnitChain72 383422 502073 2341000000000000 330:=by
 refine unitStep72 2096822 850 383 435972 504774 383 1236 201886 271942 (by decide +kernel) ?_
 refine unitStep72 2096301 1312 382 435741 506032 382 1248 205332 271721 (by decide +kernel) ?_
 refine unitStep72 2095839 1344 382 435725 506119 382 1248 205363 271761 (by decide +kernel) ?_
 refine unitStep72 2095807 1346 382 435724 506125 382 1248 205365 271764 (by decide +kernel) ?_
 refine unitStep72 2095805 1776 381 435509 507296 381 1259 208551 271496 (by decide +kernel) ?_
 refine unitStep72 2095375 2238 381 435278 508555 380 1270 211777 271264 (by decide +kernel) ?_
 refine unitStep72 2094913 2705 380 435044 509827 379 1282 215253 271032 (by decide +kernel) ?_
 refine unitStep72 2094446 3176 379 434809 511110 378 1294 218742 270800 (by decide +kernel) ?_
 refine unitStep72 2093975 4092 378 434351 513606 376 1318 225721 270290 (by decide +kernel) ?_
 refine unitStep72 2093059 4603 377 434095 514998 375 1332 229757 270090 (by decide +kernel) ?_
 refine unitStep72 2092548 5542 376 433626 517557 373 1357 237051 269572 (by decide +kernel) ?_
 refine unitStep72 2091609 6524 374 433135 520232 371 1385 245149 269083 (by decide +kernel) ?_
 refine unitStep72 2090627 7994 372 432400 524237 368 1428 257604 268296 (by decide +kernel) ?_
 refine unitStep72 2089157 9534 370 431630 528433 365 1474 270951 267530 (by decide +kernel) ?_
 refine unitStep72 2087617 11616 367 430589 534106 361 1541 290302 266437 (by decide +kernel) ?_
 refine unitStep72 2085535 14864 363 428965 542956 355 1653 322606 264695 (by decide +kernel) ?_
 refine unitStep72 2082287 16500 357 428147 547409 347 1882 389425 264098 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy330x36row1 : UnitChain72 385722 497427 2341000000000000 330:=by
 refine unitStep72 2096822 730 386 436032 499803 386 1198 190741 272016 (by decide +kernel) ?_
 refine unitStep72 2096421 1176 385 435809 501018 385 1208 193666 271790 (by decide +kernel) ?_
 refine unitStep72 2095975 1628 384 435583 502249 384 1219 196839 271566 (by decide +kernel) ?_
 refine unitStep72 2095523 2507 383 435143 504645 382 1240 202953 271076 (by decide +kernel) ?_
 refine unitStep72 2094644 2996 382 434899 505977 381 1251 206187 270886 (by decide +kernel) ?_
 refine unitStep72 2094155 3894 381 434450 508424 379 1274 212841 270390 (by decide +kernel) ?_
 refine unitStep72 2093257 4831 379 433981 510976 377 1298 219805 269922 (by decide +kernel) ?_
 refine unitStep72 2092320 5784 378 433505 513573 375 1323 227058 269451 (by decide +kernel) ?_
 refine unitStep72 2091367 7204 376 432795 517442 372 1362 238356 268692 (by decide +kernel) ?_
 refine unitStep72 2089947 9158 373 431818 522765 368 1418 254570 267662 (by decide +kernel) ?_
 refine unitStep72 2087993 11210 370 430792 528356 364 1480 272501 266641 (by decide +kernel) ?_
 refine unitStep72 2085941 13844 366 429475 535532 359 1565 297048 265273 (by decide +kernel) ?_
 refine unitStep72 2083307 16500 361 428147 542767 352 1720 341960 263969 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy330x36 {l c:ℕ} (lo:330≤c) (hi:c≤374) (s:36*l≤c):UnitCoupon72 l c 2341000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_72578,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(72578),10,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x36row1
private theorem unitBuy375x3row0 : UnitChain72 468393 502347 12000000000000000 375:=by
 refine unitStep72 2096777 4036 468 434379 513818 468 652 35380 269964 (by decide +kernel) ?_
 refine unitStep72 2093115 8442 462 432176 525822 460 670 40737 267700 (by decide +kernel) ?_
 refine unitStep72 2088709 14206 454 429294 541527 449 698 48931 264699 (by decide +kernel) ?_
 refine unitStep72 2082945 16500 443 428147 547769 434 760 66105 264015 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy375x3row1 : UnitChain72 470693 497701 12000000000000000 375:=by
 refine unitStep72 2096777 3454 471 434670 507588 471 644 33097 270326 (by decide +kernel) ?_
 refine unitStep72 2093697 7891 465 432451 519677 463 661 38198 267966 (by decide +kernel) ?_
 refine unitStep72 2089260 13742 457 429526 535619 452 687 45911 264915 (by decide +kernel) ?_
 refine unitStep72 2083409 16500 446 428147 543126 437 746 62214 263956 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy375x3 {l c:ℕ} (lo:375≤c) (hi:c≤443) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-12393),147,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x3row1
private theorem unitBuy375x8row0 : UnitChain72 403069 502163 3400000000000000 375:=by
 refine unitStep72 2096777 1914 403 435440 507784 403 1011 136428 271284 (by decide +kernel) ?_
 refine unitStep72 2095237 3639 400 434577 512483 399 1040 144806 270409 (by decide +kernel) ?_
 refine unitStep72 2093512 5398 397 433698 517275 395 1071 153762 269538 (by decide +kernel) ?_
 refine unitStep72 2091753 7187 394 432803 522149 391 1104 163299 268652 (by decide +kernel) ?_
 refine unitStep72 2089964 9436 391 431679 528277 386 1148 176015 267487 (by decide +kernel) ?_
 refine unitStep72 2087715 11771 387 430511 534638 381 1197 190135 266328 (by decide +kernel) ?_
 refine unitStep72 2085380 15089 382 428852 543678 374 1274 212227 264576 (by decide +kernel) ?_
 refine unitStep72 2082062 16500 376 428147 547518 366 1401 248972 264127 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy375x8row1 : UnitChain72 405369 497517 3400000000000000 375:=by
 refine unitStep72 2096777 2256 405 435269 504072 405 992 130962 271071 (by decide +kernel) ?_
 refine unitStep72 2094895 3991 402 434401 508799 401 1020 139048 270234 (by decide +kernel) ?_
 refine unitStep72 2093160 5736 399 433529 513553 397 1049 147466 269373 (by decide +kernel) ?_
 refine unitStep72 2091415 7923 396 432435 519512 392 1089 158982 268239 (by decide +kernel) ?_
 refine unitStep72 2089228 10184 392 431305 525671 387 1133 171637 267118 (by decide +kernel) ?_
 refine unitStep72 2086967 12942 388 429926 533185 381 1190 188059 265700 (by decide +kernel) ?_
 refine unitStep72 2084209 16279 383 428257 542277 374 1266 209875 263990 (by decide +kernel) ?_
 refine unitStep72 2080872 16500 377 428147 542873 366 1403 249596 264278 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy375x8 {l c:ℕ} (lo:375≤c) (hi:c≤443) (s:8*l≤c):UnitCoupon72 l c 3400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_46455,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(52931),55,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x8row1
private theorem unitBuy375x36row0 : UnitChain72 373341 502077 1957000000000000 375:=by
 refine unitStep72 2096777 787 373 436003 504596 373 1392 247680 271986 (by decide +kernel) ?_
 refine unitStep72 2096364 1268 372 435763 505906 372 1406 251774 271740 (by decide +kernel) ?_
 refine unitStep72 2095883 1302 372 435746 505999 372 1407 252056 271781 (by decide +kernel) ?_
 refine unitStep72 2095849 1760 371 435517 507246 371 1421 256133 271500 (by decide +kernel) ?_
 refine unitStep72 2095391 2252 371 435271 508587 370 1436 260501 271253 (by decide +kernel) ?_
 refine unitStep72 2094899 2750 370 435022 509944 369 1451 264887 271006 (by decide +kernel) ?_
 refine unitStep72 2094401 3252 369 434771 511311 368 1467 269532 270758 (by decide +kernel) ?_
 refine unitStep72 2093899 4234 368 434280 513987 366 1499 278825 270212 (by decide +kernel) ?_
 refine unitStep72 2092917 5267 366 433763 516801 364 1532 288466 269695 (by decide +kernel) ?_
 refine unitStep72 2091884 6818 364 432988 521027 361 1586 304118 268865 (by decide +kernel) ?_
 refine unitStep72 2090333 8450 362 432172 525474 358 1644 320963 268051 (by decide +kernel) ?_
 refine unitStep72 2088701 10670 359 431062 531523 354 1728 345292 266884 (by decide +kernel) ?_
 refine unitStep72 2086481 14159 355 429317 541030 348 1871 386600 265010 (by decide +kernel) ?_
 refine unitStep72 2082992 16500 348 428147 547404 339 2209 485445 264009 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy375x36row1 : UnitChain72 375641 497431 1957000000000000 375:=by
 refine unitStep72 2096777 1032 375 435881 500620 375 1356 237040 271834 (by decide +kernel) ?_
 refine unitStep72 2096119 1521 374 435636 501952 374 1369 240870 271614 (by decide +kernel) ?_
 refine unitStep72 2095630 2452 373 435171 504489 372 1397 248992 271097 (by decide +kernel) ?_
 refine unitStep72 2094699 2972 372 434911 505905 371 1412 253370 270894 (by decide +kernel) ?_
 refine unitStep72 2094179 3927 371 434433 508508 369 1441 261818 270366 (by decide +kernel) ?_
 refine unitStep72 2093224 4928 369 433933 511234 367 1472 270848 269867 (by decide +kernel) ?_
 refine unitStep72 2092223 6431 367 433181 515329 364 1521 285077 269061 (by decide +kernel) ?_
 refine unitStep72 2090720 8009 365 432392 519629 361 1575 300726 268275 (by decide +kernel) ?_
 refine unitStep72 2089142 10150 362 431322 525462 357 1651 322776 267150 (by decide +kernel) ?_
 refine unitStep72 2087001 13506 358 429644 534607 351 1781 360349 265347 (by decide +kernel) ?_
 refine unitStep72 2083645 16500 352 428147 542762 343 2027 431926 263926 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy375x36 {l c:ℕ} (lo:375≤c) (hi:c≤443) (s:36*l≤c):UnitCoupon72 l c 1957000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_72578,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(82659),12,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
