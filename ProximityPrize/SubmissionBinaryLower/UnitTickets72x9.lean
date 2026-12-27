import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy444x3row0 : UnitChain72 469289 502369 12000000000000000 444:=by
 refine unitStep72 2096708 3513 469 434640 512415 469 650 34772 270297 (by decide +kernel) ?_
 refine unitStep72 2093638 7890 463 432452 524341 461 668 40109 267975 (by decide +kernel) ?_
 refine unitStep72 2089261 13191 456 429801 538784 451 693 47444 265254 (by decide +kernel) ?_
 refine unitStep72 2083960 16500 446 428147 547794 437 745 61996 263886 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy444x3row1 : UnitChain72 471589 497723 12000000000000000 444:=by
 refine unitStep72 2096708 3455 471 434669 507613 471 644 33098 270333 (by decide +kernel) ?_
 refine unitStep72 2093696 7374 466 432710 518291 464 659 37583 268287 (by decide +kernel) ?_
 refine unitStep72 2089777 12716 459 430039 532846 454 682 44442 265482 (by decide +kernel) ?_
 refine unitStep72 2084435 16500 449 428147 543151 441 727 57033 263826 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy444x3 {l c:ℕ} (lo:444≤c) (hi:c≤475) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-13289),158,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x3row1
private theorem unitBuy444x8row0 : UnitChain72 393091 502171 3400000000000000 444:=by
 refine unitStep72 2096708 6006 393 433394 518937 393 1084 157512 268750 (by decide +kernel) ?_
 refine unitStep72 2091145 12412 383 430191 536390 379 1214 194978 265496 (by decide +kernel) ?_
 refine unitStep72 2084739 16500 371 428147 547521 363 1453 264030 263787 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy444x8row1 : UnitChain72 395391 497525 3400000000000000 444:=by
 refine unitStep72 2096708 6312 395 433241 515127 395 1062 151164 268560 (by decide +kernel) ?_
 refine unitStep72 2090839 12666 385 430064 532438 381 1186 186903 265378 (by decide +kernel) ?_
 refine unitStep72 2084485 16500 373 428147 542877 365 1415 252978 263820 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy444x8 {l c:ℕ} (lo:444≤c) (hi:c≤475) (s:8*l≤c):UnitCoupon72 l c 3400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_46455,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(62909),59,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x8row1
private theorem unitBuy444x36row0 : UnitChain72 358261 502079 1819000000000000 444:=by
 refine unitStep72 2096708 6173 358 433310 519265 358 1656 324676 268645 (by decide +kernel) ?_
 refine unitStep72 2090978 14348 348 429223 541540 344 1999 423893 264324 (by decide +kernel) ?_
 refine unitStep72 2082803 16500 333 428147 547391 323 3473 858313 264033 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy444x36row1 : UnitChain72 360561 497433 1819000000000000 444:=by
 refine unitStep72 2096708 6268 360 433263 514880 360 1604 309373 268587 (by decide +kernel) ?_
 refine unitStep72 2090883 14230 350 429282 536574 346 1925 402218 264409 (by decide +kernel) ?_
 refine unitStep72 2082921 16500 335 428147 542747 326 3130 756961 264018 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy444x36 {l c:ℕ} (lo:444≤c) (hi:c≤475) (s:36*l≤c):UnitCoupon72 l c 1819000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_72578,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(97739),13,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x36row1
private theorem unitBuy476x3row0 : UnitChain72 475303 502513 12394000000000000 476:=by
 refine unitStep72 2096676 973 475 435910 505641 475 637 30909 271883 (by decide +kernel) ?_
 refine unitStep72 2096178 1562 474 435616 507246 474 639 31513 271581 (by decide +kernel) ?_
 refine unitStep72 2095589 2695 473 435049 510333 472 643 32721 270951 (by decide +kernel) ?_
 refine unitStep72 2094456 3860 471 434467 513507 470 647 33940 270372 (by decide +kernel) ?_
 refine unitStep72 2093291 5541 469 433626 518087 467 653 35776 269477 (by decide +kernel) ?_
 refine unitStep72 2091610 7752 466 432521 524111 463 662 38442 268320 (by decide +kernel) ?_
 refine unitStep72 2089399 10966 462 430914 532869 457 676 42588 266612 (by decide +kernel) ?_
 refine unitStep72 2086185 15154 456 428820 544279 449 697 48686 264434 (by decide +kernel) ?_
 refine unitStep72 2081997 16500 449 428147 547941 439 738 59967 264135 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy476x3row1 : UnitChain72 477603 497867 12394000000000000 476:=by
 refine unitStep72 2096676 853 477 435970 500670 477 631 29267 271958 (by decide +kernel) ?_
 refine unitStep72 2096298 886 477 435954 500760 477 631 29271 271987 (by decide +kernel) ?_
 refine unitStep72 2096265 890 477 435952 500771 477 631 29271 271989 (by decide +kernel) ?_
 refine unitStep72 2096261 1444 476 435675 502280 476 633 29866 271644 (by decide +kernel) ?_
 refine unitStep72 2095707 2044 476 435375 503915 475 635 30466 271342 (by decide +kernel) ?_
 refine unitStep72 2095107 3188 474 434803 507032 473 639 31668 270707 (by decide +kernel) ?_
 refine unitStep72 2093963 4900 472 433947 511697 470 645 33485 269789 (by decide +kernel) ?_
 refine unitStep72 2092251 7156 469 432819 517844 466 653 35930 268608 (by decide +kernel) ?_
 refine unitStep72 2089995 10429 465 431182 526762 460 667 40030 266868 (by decide +kernel) ?_
 refine unitStep72 2086722 14681 459 429056 538347 452 686 45671 264657 (by decide +kernel) ?_
 refine unitStep72 2082470 16500 452 428147 543298 442 724 56161 264075 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy476x3 {l c:ℕ} (lo:476≤c) (hi:c≤690) (s:3*l≤c):UnitCoupon72 l c 12394000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-19303),230,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x3row1
private theorem unitBuy476x8row0 : UnitChain72 388587 502225 2561000000000000 476:=by
 refine unitStep72 2096676 952 388 435921 505209 388 1172 183134 271897 (by decide +kernel) ?_
 refine unitStep72 2096199 1402 387 435696 506434 387 1181 185799 271678 (by decide +kernel) ?_
 refine unitStep72 2095749 1434 387 435680 506522 387 1182 186059 271717 (by decide +kernel) ?_
 refine unitStep72 2095717 1856 387 435469 507672 386 1192 188942 271458 (by decide +kernel) ?_
 refine unitStep72 2095295 2307 386 435243 508900 385 1202 191858 271230 (by decide +kernel) ?_
 refine unitStep72 2094844 2763 385 435015 510142 384 1212 194785 271005 (by decide +kernel) ?_
 refine unitStep72 2094388 3222 384 434786 511393 383 1223 197959 270778 (by decide +kernel) ?_
 refine unitStep72 2093929 4115 383 434339 513826 381 1244 204071 270281 (by decide +kernel) ?_
 refine unitStep72 2093036 4612 382 434091 515180 380 1256 207542 270088 (by decide +kernel) ?_
 refine unitStep72 2092539 5524 381 433635 517665 378 1279 214194 269585 (by decide +kernel) ?_
 refine unitStep72 2091627 6477 379 433158 520261 376 1303 221157 269109 (by decide +kernel) ?_
 refine unitStep72 2090674 7900 377 432447 524138 373 1340 231898 268349 (by decide +kernel) ?_
 refine unitStep72 2089251 9386 375 431704 528187 370 1381 243742 267610 (by decide +kernel) ?_
 refine unitStep72 2087765 11389 372 430702 533644 366 1439 260490 266558 (by decide +kernel) ?_
 refine unitStep72 2085762 13494 369 429650 539379 362 1503 278960 265512 (by decide +kernel) ?_
 refine unitStep72 2083657 16500 365 428147 547569 356 1612 310384 263924 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy476x8row1 : UnitChain72 390887 497579 2561000000000000 476:=by
 refine unitStep72 2096676 859 391 435967 500312 391 1137 172957 271954 (by decide +kernel) ?_
 refine unitStep72 2096292 1296 390 435749 501502 390 1146 175581 271732 (by decide +kernel) ?_
 refine unitStep72 2095855 1738 389 435528 502706 389 1156 178450 271513 (by decide +kernel) ?_
 refine unitStep72 2095413 2600 388 435097 505055 387 1174 183724 271033 (by decide +kernel) ?_
 refine unitStep72 2094551 3078 387 434858 506357 386 1185 186880 270847 (by decide +kernel) ?_
 refine unitStep72 2094073 3955 386 434419 508747 384 1205 192680 270362 (by decide +kernel) ?_
 refine unitStep72 2093196 4870 384 433962 511239 382 1226 198780 269907 (by decide +kernel) ?_
 refine unitStep72 2092281 5797 383 433498 513765 380 1248 205159 269448 (by decide +kernel) ?_
 refine unitStep72 2091354 7178 381 432808 517528 377 1282 215016 268710 (by decide +kernel) ?_
 refine unitStep72 2089973 9070 378 431862 522682 373 1331 229195 267713 (by decide +kernel) ?_
 refine unitStep72 2088081 11050 375 430872 528077 369 1385 244803 266728 (by decide +kernel) ?_
 refine unitStep72 2086101 13582 371 429606 534975 364 1460 266388 265415 (by decide +kernel) ?_
 refine unitStep72 2083569 16500 367 428147 542925 358 1564 296375 263936 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy476x8 {l c:ℕ} (lo:476≤c) (hi:c≤690) (s:8*l≤c):UnitCoupon72 l c 2561000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(67413),86,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x8row1
private theorem unitBuy476x36row0 : UnitChain72 351327 502091 1254000000000000 476:=by
 refine unitStep72 2096676 882 351 435956 504847 351 1948 412431 271941 (by decide +kernel) ?_
 refine unitStep72 2096269 1470 350 435662 506449 350 1976 420634 271627 (by decide +kernel) ?_
 refine unitStep72 2095681 2650 349 435072 509664 348 2035 437857 270967 (by decide +kernel) ?_
 refine unitStep72 2094501 3906 347 434444 513086 346 2099 456554 270338 (by decide +kernel) ?_
 refine unitStep72 2093245 5813 345 433490 518283 343 2201 486283 269314 (by decide +kernel) ?_
 refine unitStep72 2091338 9822 341 431486 529207 337 2434 553959 267073 (by decide +kernel) ?_
 refine unitStep72 2087329 16500 334 428147 547404 328 2901 688907 263460 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy476x36row1 : UnitChain72 353627 497445 1254000000000000 476:=by
 refine unitStep72 2096676 888 353 435953 500219 353 1878 391600 271937 (by decide +kernel) ?_
 refine unitStep72 2096263 918 353 435938 500301 353 1879 391907 271972 (by decide +kernel) ?_
 refine unitStep72 2096233 1461 352 435666 501780 352 1904 399224 271636 (by decide +kernel) ?_
 refine unitStep72 2095690 2602 351 435096 504890 350 1959 415270 270996 (by decide +kernel) ?_
 refine unitStep72 2094549 3818 349 434488 508202 348 2018 432516 270387 (by decide +kernel) ?_
 refine unitStep72 2093333 5659 347 433567 513219 345 2112 459930 269398 (by decide +kernel) ?_
 refine unitStep72 2091492 8249 344 432272 520276 341 2253 500946 268027 (by decide +kernel) ?_
 refine unitStep72 2088902 13098 339 429848 533490 334 2546 585801 265358 (by decide +kernel) ?_
 refine unitStep72 2084053 16500 331 428147 542755 322 3585 891329 263874 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy476x36 {l c:ℕ} (lo:476≤c) (hi:c≤690) (s:36*l≤c):UnitCoupon72 l c 1254000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_104493,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(104673),19,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x36row1
private theorem unitBuy691x3row0 : UnitChain72 479779 502619 14004000000000000 691:=by
 refine unitStep72 2096461 1318 479 435738 506691 479 624 27416 271697 (by decide +kernel) ?_
 refine unitStep72 2095833 1949 478 435422 508410 478 626 28009 271384 (by decide +kernel) ?_
 refine unitStep72 2095202 3142 477 434826 511662 476 629 29006 270723 (by decide +kernel) ?_
 refine unitStep72 2094009 4926 475 433934 516523 473 635 30798 269767 (by decide +kernel) ?_
 refine unitStep72 2092225 7812 471 432491 524386 468 645 33812 268204 (by decide +kernel) ?_
 refine unitStep72 2089339 11758 466 430518 535138 461 660 38294 266130 (by decide +kernel) ?_
 refine unitStep72 2085393 16500 459 428147 548057 451 686 45802 263705 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy691x3row1 : UnitChain72 482079 497973 14004000000000000 691:=by
 refine unitStep72 2096461 1112 481 435841 501486 481 619 25996 271825 (by decide +kernel) ?_
 refine unitStep72 2096039 1151 481 435821 501592 481 619 25999 271855 (by decide +kernel) ?_
 refine unitStep72 2096000 1154 481 435820 501600 481 619 25999 271859 (by decide +kernel) ?_
 refine unitStep72 2095997 1739 480 435527 503194 480 620 26395 271494 (by decide +kernel) ?_
 refine unitStep72 2095412 2948 479 434923 506489 478 624 27573 270817 (by decide +kernel) ?_
 refine unitStep72 2094203 4764 477 434015 511437 475 629 29162 269843 (by decide +kernel) ?_
 refine unitStep72 2092387 7150 474 432822 517938 471 637 31555 268594 (by decide +kernel) ?_
 refine unitStep72 2090001 10599 470 431097 527336 465 649 35186 266762 (by decide +kernel) ?_
 refine unitStep72 2086552 15568 463 428613 540875 456 669 41126 264132 (by decide +kernel) ?_
 refine unitStep72 2081583 16500 455 428147 543407 445 712 52838 264187 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy691x3 {l c:ℕ} (lo:691≤c) (hi:c≤850) (s:3*l≤c):UnitCoupon72 l c 14004000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-23779),283,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x3row1
private theorem unitBuy691x8row0 : UnitChain72 358421 502265 2400000000000000 691:=by
 refine unitStep72 2096461 13070 358 429862 538252 358 1573 299133 264418 (by decide +kernel) ?_
 refine unitStep72 2084081 16500 335 428147 547579 326 3122 754381 263871 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy691x8row1 : UnitChain72 360721 497619 2400000000000000 691:=by
 refine unitStep72 2096461 13151 360 429821 533829 360 1526 285420 264368 (by decide +kernel) ?_
 refine unitStep72 2084000 16500 338 428147 542936 329 2847 673206 263881 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy691x8 {l c:ℕ} (lo:691≤c) (hi:c≤850) (s:8*l≤c):UnitCoupon72 l c 2400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(97579),106,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x8row1
private theorem unitBuy691x36row0 : UnitChain72 304151 502099 900000000000000 691:=by
 refine unitStep72 2096461 16500 303 428147 547381 303 12040 3386986 262313 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy691x36row1 : UnitChain72 306451 497453 900000000000000 691:=by
 refine unitStep72 2096461 16500 306 428147 542738 306 8578 2363676 262313 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy691x36 {l c:ℕ} (lo:691≤c) (hi:c≤850) (s:36*l≤c):UnitCoupon72 l c 900000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_104493,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(151849),23,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
