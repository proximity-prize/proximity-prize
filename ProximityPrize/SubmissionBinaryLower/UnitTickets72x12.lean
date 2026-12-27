import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false

section ProofsUnitTickets72x12
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy851x8row0 : UnitChain72 335897 506177 2400000000000000 851:=by
 refine unitStep72 2096301 16500 335 428147 551491 335 2358 528060 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x8row1 : UnitChain72 338197 501531 2400000000000000 851:=by
 refine unitStep72 2096301 16500 337 428147 546847 337 2250 496383 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x8 {l c:ℕ} (lo:851≤c) (s:8*l≤c):UnitCoupon72 l c 2400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(120103),2062,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x8row1
private theorem unitBuy851x7row0 : UnitChain72 349000 506767 3000000000000000 851:=by
 refine unitStep72 2096301 16500 348 428147 552094 348 2358 528060 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x7row1 : UnitChain72 351300 502121 3000000000000000 851:=by
 refine unitStep72 2096301 16500 350 428147 547450 350 2250 496383 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x7 {l c:ℕ} (lo:851≤c) (s:7*l≤c):UnitCoupon72 l c 3000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(107000),2357,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x7row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x7row1
private theorem unitBuy851x36row0 : UnitChain72 268667 502969 90000010000 851:=by
 refine unitStep72 2096301 16500 268 428147 548216 268 80000000000 26101818495241 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x36row1 : UnitChain72 270967 498323 90000010000 851:=by
 refine unitStep72 2096301 16500 270 428147 543572 270 80000000000 25908488392633 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x36 {l c:ℕ} (lo:851≤c) (s:36*l≤c):UnitCoupon72 l c 90000010000:=by
 refine ⟨⟨_,?_,_,ticket54_186596,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(187333),458,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x12

section ProofsUnitTickets72x9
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
end ProofsUnitTickets72x9

section ProofsUnitTickets72x6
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
end ProofsUnitTickets72x6

section ProofsUnitTickets72x3
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy222x3row0 : UnitChain72 462575 502209 12000000000000000 222:=by
 refine unitStep72 2096930 6636 463 433079 520762 463 662 38443 268331 (by decide +kernel) ?_
 refine unitStep72 2090515 15052 451 428871 543692 447 703 50389 263949 (by decide +kernel) ?_
 refine unitStep72 2082099 16500 436 428147 547624 426 802 77707 264122 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x3row1 : UnitChain72 464875 497563 12000000000000000 222:=by
 refine unitStep72 2096930 6622 465 433086 516080 465 655 36548 268339 (by decide +kernel) ?_
 refine unitStep72 2090529 15126 453 428834 539250 449 694 48000 263902 (by decide +kernel) ?_
 refine unitStep72 2082025 16500 438 428147 542980 428 791 74673 264131 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x3 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6575),78,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x3row1
private theorem unitBuy222x8row0 : UnitChain72 424467 502111 5250000000000000 222:=by
 refine unitStep72 2096930 3876 425 434459 513102 425 843 88532 270043 (by decide +kernel) ?_
 refine unitStep72 2093275 7823 418 432485 523855 416 887 101168 268062 (by decide +kernel) ?_
 refine unitStep72 2089328 12240 411 430277 535889 406 943 117203 265833 (by decide +kernel) ?_
 refine unitStep72 2084911 16500 403 428147 547493 395 1018 138672 263766 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x8row1 : UnitChain72 426767 497465 5250000000000000 222:=by
 refine unitStep72 2096930 4178 427 434308 509282 427 830 84896 269856 (by decide +kernel) ?_
 refine unitStep72 2092973 8143 420 432325 520083 418 873 97206 267903 (by decide +kernel) ?_
 refine unitStep72 2089008 12546 413 430124 532079 408 926 112439 265685 (by decide +kernel) ?_
 refine unitStep72 2084605 16500 405 428147 542849 397 1001 133785 263804 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x8 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:8*l≤c):UnitCoupon72 l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_25057,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(31533),29,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x8row1
private theorem unitBuy222x36row0 : UnitChain72 407131 502065 3743000000000000 222:=by
 refine unitStep72 2096930 2724 407 435035 509898 407 973 125512 270760 (by decide +kernel) ?_
 refine unitStep72 2094427 4918 403 433938 515875 402 1006 135083 269718 (by decide +kernel) ?_
 refine unitStep72 2092233 7536 399 432629 523008 396 1050 147742 268374 (by decide +kernel) ?_
 refine unitStep72 2089615 10664 394 431065 531530 389 1107 164132 266771 (by decide +kernel) ?_
 refine unitStep72 2086487 14366 388 429214 541615 381 1181 185394 264882 (by decide +kernel) ?_
 refine unitStep72 2082785 16500 382 428147 547426 372 1297 218847 264035 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x36row1 : UnitChain72 409431 497419 3743000000000000 222:=by
 refine unitStep72 2096930 2662 410 435066 505086 410 949 118667 270799 (by decide +kernel) ?_
 refine unitStep72 2094489 5239 405 433777 512106 404 988 129863 269510 (by decide +kernel) ?_
 refine unitStep72 2091912 8276 400 432259 520380 397 1037 143991 267957 (by decide +kernel) ?_
 refine unitStep72 2088875 11414 395 430690 528929 390 1092 159841 266402 (by decide +kernel) ?_
 refine unitStep72 2085737 15090 389 428852 538944 382 1164 180509 264530 (by decide +kernel) ?_
 refine unitStep72 2082061 16500 383 428147 542781 373 1283 214795 264127 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x36 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:36*l≤c):UnitCoupon72 l c 3743000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_39514,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(48869),6,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x36row1
private theorem unitBuy236x3row0 : UnitChain72 463582 502233 12000000000000000 236:=by
 refine unitStep72 2096916 6121 464 433336 519383 464 660 37827 268651 (by decide +kernel) ?_
 refine unitStep72 2091030 14045 453 429374 540973 449 697 48699 264503 (by decide +kernel) ?_
 refine unitStep72 2083106 16500 439 428147 547651 430 780 71627 263994 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x3row1 : UnitChain72 465882 497587 12000000000000000 236:=by
 refine unitStep72 2096916 6100 466 433347 514682 466 653 35937 268665 (by decide +kernel) ?_
 refine unitStep72 2091051 14110 455 429342 536506 451 689 46520 264461 (by decide +kernel) ?_
 refine unitStep72 2083041 16500 441 428147 543007 432 770 68853 264002 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x3 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-7582),90,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x3row1
private theorem unitBuy236x8row0 : UnitChain72 422373 502119 4421000000000000 236:=by
 refine unitStep72 2096916 842 422 435976 504837 422 874 97089 271934 (by decide +kernel) ?_
 refine unitStep72 2096309 1286 421 435754 506046 421 879 98540 271736 (by decide +kernel) ?_
 refine unitStep72 2095865 1316 421 435739 506128 421 879 98554 271775 (by decide +kernel) ?_
 refine unitStep72 2095835 1318 421 435738 506133 421 879 98555 271778 (by decide +kernel) ?_
 refine unitStep72 2095833 1720 420 435537 507228 420 884 99991 271527 (by decide +kernel) ?_
 refine unitStep72 2095431 2149 420 435322 508398 419 889 101445 271311 (by decide +kernel) ?_
 refine unitStep72 2095002 2581 419 435106 509574 418 894 102905 271098 (by decide +kernel) ?_
 refine unitStep72 2094570 3013 418 434890 510751 417 899 104370 270884 (by decide +kernel) ?_
 refine unitStep72 2094138 3849 417 434472 513029 415 910 107516 270420 (by decide +kernel) ?_
 refine unitStep72 2093302 4311 416 434241 514287 414 916 109228 270240 (by decide +kernel) ?_
 refine unitStep72 2092840 5152 415 433821 516579 412 927 112407 269777 (by decide +kernel) ?_
 refine unitStep72 2091999 5617 414 433588 517845 411 933 114136 269596 (by decide +kernel) ?_
 refine unitStep72 2091534 6055 413 433369 519038 410 939 115857 269383 (by decide +kernel) ?_
 refine unitStep72 2091096 6900 412 432947 521341 408 951 119298 268915 (by decide +kernel) ?_
 refine unitStep72 2090251 7778 410 432508 523732 406 963 122777 268479 (by decide +kernel) ?_
 refine unitStep72 2089373 8661 409 432066 526138 404 976 126502 268043 (by decide +kernel) ?_
 refine unitStep72 2088490 9963 407 431415 529686 401 995 132008 267349 (by decide +kernel) ?_
 refine unitStep72 2087188 10888 405 430953 532205 399 1010 136259 266943 (by decide +kernel) ?_
 refine unitStep72 2086263 12210 403 430292 535807 396 1031 142310 266243 (by decide +kernel) ?_
 refine unitStep72 2084941 13575 401 429609 539526 393 1054 148889 265566 (by decide +kernel) ?_
 refine unitStep72 2083576 15389 398 428702 544468 389 1085 157820 264619 (by decide +kernel) ?_
 refine unitStep72 2081762 16500 395 428147 547493 385 1125 169249 264165 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x8row1 : UnitChain72 424673 497473 4421000000000000 236:=by
 refine unitStep72 2096916 775 425 436009 500011 425 855 91725 271976 (by decide +kernel) ?_
 refine unitStep72 2096376 1212 424 435791 501201 424 860 93155 271774 (by decide +kernel) ?_
 refine unitStep72 2095939 1644 423 435575 502378 423 865 94586 271561 (by decide +kernel) ?_
 refine unitStep72 2095507 2474 422 435160 504640 421 875 97450 271100 (by decide +kernel) ?_
 refine unitStep72 2094677 2933 421 434930 505890 420 880 98908 270920 (by decide +kernel) ?_
 refine unitStep72 2094218 3768 420 434513 508165 418 890 101800 270460 (by decide +kernel) ?_
 refine unitStep72 2093383 4630 418 434082 510513 416 900 104724 270032 (by decide +kernel) ?_
 refine unitStep72 2092521 5496 417 433649 512873 414 911 107885 269604 (by decide +kernel) ?_
 refine unitStep72 2091655 6365 415 433214 515239 412 923 111285 269175 (by decide +kernel) ?_
 refine unitStep72 2090786 7236 414 432779 517613 410 934 114491 268746 (by decide +kernel) ?_
 refine unitStep72 2089915 8518 412 432138 521106 407 952 119651 268063 (by decide +kernel) ?_
 refine unitStep72 2088633 9428 410 431683 523584 405 965 123367 267663 (by decide +kernel) ?_
 refine unitStep72 2087723 10726 408 431034 527121 402 984 128839 266975 (by decide +kernel) ?_
 refine unitStep72 2086425 12062 406 430366 530761 399 1004 134603 266313 (by decide +kernel) ?_
 refine unitStep72 2085089 13834 403 429480 535588 395 1033 142884 265388 (by decide +kernel) ?_
 refine unitStep72 2083317 15660 400 428567 540563 391 1063 151522 264486 (by decide +kernel) ?_
 refine unitStep72 2081491 16500 397 428147 542849 387 1103 162935 264199 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x8 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:8*l≤c):UnitCoupon72 l c 4421000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(33627),33,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x8row1
private theorem unitBuy236x36row0 : UnitChain72 403743 502067 3269000000000000 236:=by
 refine unitStep72 2096916 547 404 436123 503963 404 1009 135835 272118 (by decide +kernel) ?_
 refine unitStep72 2096604 968 403 435913 505109 403 1016 137860 271896 (by decide +kernel) ?_
 refine unitStep72 2096183 1398 402 435698 506280 402 1023 139897 271683 (by decide +kernel) ?_
 refine unitStep72 2095753 1428 402 435683 506362 402 1023 139916 271720 (by decide +kernel) ?_
 refine unitStep72 2095723 1832 402 435481 507464 401 1030 141942 271472 (by decide +kernel) ?_
 refine unitStep72 2095319 2264 401 435265 508640 400 1038 144217 271255 (by decide +kernel) ?_
 refine unitStep72 2094887 2699 400 435047 509825 399 1045 146275 271039 (by decide +kernel) ?_
 refine unitStep72 2094452 3136 399 434829 511015 398 1053 148568 270824 (by decide +kernel) ?_
 refine unitStep72 2094015 3574 399 434610 512209 397 1061 150868 270607 (by decide +kernel) ?_
 refine unitStep72 2093577 4014 398 434390 513408 396 1069 153176 270390 (by decide +kernel) ?_
 refine unitStep72 2093137 4455 397 434169 514609 395 1077 155492 270172 (by decide +kernel) ?_
 refine unitStep72 2092696 5313 396 433740 516947 393 1093 160125 269695 (by decide +kernel) ?_
 refine unitStep72 2091838 5788 395 433503 518241 392 1101 162486 269511 (by decide +kernel) ?_
 refine unitStep72 2091363 6659 394 433067 520614 390 1118 167397 269030 (by decide +kernel) ?_
 refine unitStep72 2090492 7564 392 432615 523079 388 1136 172593 268581 (by decide +kernel) ?_
 refine unitStep72 2089587 8481 391 432156 525578 386 1155 178057 268127 (by decide +kernel) ?_
 refine unitStep72 2088670 9407 389 431693 528100 384 1174 183559 267670 (by decide +kernel) ?_
 refine unitStep72 2087744 10782 387 431006 531846 381 1204 192205 266937 (by decide +kernel) ?_
 refine unitStep72 2086369 12212 385 430291 535742 378 1237 201667 266228 (by decide +kernel) ?_
 refine unitStep72 2084939 14128 382 429333 540962 374 1282 214639 265225 (by decide +kernel) ?_
 refine unitStep72 2083023 16127 379 428333 546409 370 1332 229003 264234 (by decide +kernel) ?_
 refine unitStep72 2081024 16500 375 428147 547421 364 1441 260629 264258 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x36row1 : UnitChain72 406043 497421 3269000000000000 236:=by
 refine unitStep72 2096916 898 406 435948 500275 406 990 130369 271899 (by decide +kernel) ?_
 refine unitStep72 2096253 1340 405 435727 501479 405 997 132389 271710 (by decide +kernel) ?_
 refine unitStep72 2095811 1768 404 435513 502645 404 1004 134406 271500 (by decide +kernel) ?_
 refine unitStep72 2095383 2598 403 435098 504907 402 1018 138441 271038 (by decide +kernel) ?_
 refine unitStep72 2094553 3056 402 434869 506154 401 1025 140496 270860 (by decide +kernel) ?_
 refine unitStep72 2094095 3896 401 434449 508443 399 1040 144799 270397 (by decide +kernel) ?_
 refine unitStep72 2093255 4358 400 434218 509701 398 1047 146877 270218 (by decide +kernel) ?_
 refine unitStep72 2092793 5206 399 433794 512012 396 1063 151451 269750 (by decide +kernel) ?_
 refine unitStep72 2091945 6087 397 433353 514412 394 1079 156073 269311 (by decide +kernel) ?_
 refine unitStep72 2091064 6976 396 432909 516834 392 1095 160729 268872 (by decide +kernel) ?_
 refine unitStep72 2090175 7874 394 432460 519280 390 1112 165646 268429 (by decide +kernel) ?_
 refine unitStep72 2089277 9204 392 431795 522904 387 1139 173407 267719 (by decide +kernel) ?_
 refine unitStep72 2087947 10582 390 431106 526658 384 1167 181501 267035 (by decide +kernel) ?_
 refine unitStep72 2086569 12425 387 430184 531679 380 1208 193251 266070 (by decide +kernel) ?_
 refine unitStep72 2084726 14342 384 429226 536902 376 1251 205657 265120 (by decide +kernel) ?_
 refine unitStep72 2082809 16500 381 428147 542781 371 1313 223467 264032 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x36 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:36*l≤c):UnitCoupon72 l c 3269000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(52257),7,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x36row1
private theorem unitBuy272x3row0 : UnitChain72 464477 502255 12000000000000000 272:=by
 refine unitStep72 2096880 6119 464 433337 519400 464 660 37828 268657 (by decide +kernel) ?_
 refine unitStep72 2091032 13558 454 429618 539669 450 695 48057 264804 (by decide +kernel) ?_
 refine unitStep72 2083593 16500 441 428147 547675 432 770 68834 263933 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x3row1 : UnitChain72 466777 497609 12000000000000000 272:=by
 refine unitStep72 2096880 5576 467 433609 513277 467 651 35328 268994 (by decide +kernel) ?_
 refine unitStep72 2091575 12596 457 430099 532403 454 682 44416 265328 (by decide +kernel) ?_
 refine unitStep72 2084555 16500 445 428147 543033 437 745 61979 263811 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x3 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-8477),101,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x3row1
private theorem unitBuy272x8row0 : UnitChain72 417710 502127 4400000000000000 272:=by
 refine unitStep72 2096880 2330 418 435232 508897 418 894 102872 271012 (by decide +kernel) ?_
 refine unitStep72 2094821 4488 414 434153 514776 413 921 110676 269935 (by decide +kernel) ?_
 refine unitStep72 2092663 7077 410 432858 521829 407 956 120773 268603 (by decide +kernel) ?_
 refine unitStep72 2090074 9728 405 431533 529051 401 995 131980 267292 (by decide +kernel) ?_
 refine unitStep72 2087423 12426 401 430184 536402 395 1038 144315 265961 (by decide +kernel) ?_
 refine unitStep72 2084725 15614 396 428590 545087 388 1093 160100 264335 (by decide +kernel) ?_
 refine unitStep72 2081537 16500 390 428147 547496 380 1186 186790 264193 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x8row1 : UnitChain72 420010 497481 4400000000000000 272:=by
 refine unitStep72 2096880 2661 420 435066 505155 420 879 98651 270805 (by decide +kernel) ?_
 refine unitStep72 2094490 4836 416 433979 511080 415 905 106171 269761 (by decide +kernel) ?_
 refine unitStep72 2092315 7414 412 432690 518104 409 939 115952 268440 (by decide +kernel) ?_
 refine unitStep72 2089737 10462 407 431166 526408 402 983 128572 266881 (by decide +kernel) ?_
 refine unitStep72 2086689 13596 402 429599 534946 395 1032 142630 265332 (by decide +kernel) ?_
 refine unitStep72 2083555 16500 396 428147 542856 387 1100 162091 263937 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x8 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:8*l≤c):UnitCoupon72 l c 4400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(38290),37,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x8row1
private theorem unitBuy272x36row0 : UnitChain72 395840 502069 2875000000000000 272:=by
 refine unitStep72 2096880 570 396 436112 504019 396 1085 157814 272109 (by decide +kernel) ?_
 refine unitStep72 2096581 998 395 435898 505185 395 1093 160146 271881 (by decide +kernel) ?_
 refine unitStep72 2096153 1026 395 435884 505261 395 1093 160168 271919 (by decide +kernel) ?_
 refine unitStep72 2096125 1436 394 435679 506378 394 1101 162495 271667 (by decide +kernel) ?_
 refine unitStep72 2095715 1874 394 435460 507572 393 1110 165079 271447 (by decide +kernel) ?_
 refine unitStep72 2095277 2316 393 435239 508776 392 1118 167442 271228 (by decide +kernel) ?_
 refine unitStep72 2094835 2760 392 435017 509985 391 1127 170045 271008 (by decide +kernel) ?_
 refine unitStep72 2094391 3206 391 434794 511200 390 1136 172657 270788 (by decide +kernel) ?_
 refine unitStep72 2093945 3654 391 434570 512421 389 1146 175509 270567 (by decide +kernel) ?_
 refine unitStep72 2093497 4105 390 434344 513650 388 1155 178139 270343 (by decide +kernel) ?_
 refine unitStep72 2093046 4558 389 434118 514884 387 1165 181011 270120 (by decide +kernel) ?_
 refine unitStep72 2092593 5438 388 433678 517281 385 1184 186524 269631 (by decide +kernel) ?_
 refine unitStep72 2091713 5928 387 433433 518616 384 1194 189450 269440 (by decide +kernel) ?_
 refine unitStep72 2091223 6825 386 432984 521060 382 1215 195490 268945 (by decide +kernel) ?_
 refine unitStep72 2090326 7761 384 432516 523610 380 1236 201595 268479 (by decide +kernel) ?_
 refine unitStep72 2089390 9157 382 431818 527413 377 1270 211394 267733 (by decide +kernel) ?_
 refine unitStep72 2087994 10610 380 431092 531372 374 1306 221797 267012 (by decide +kernel) ?_
 refine unitStep72 2086541 12564 377 430115 536696 370 1357 236514 265988 (by decide +kernel) ?_
 refine unitStep72 2084587 14611 374 429091 542273 366 1414 252906 264971 (by decide +kernel) ?_
 refine unitStep72 2082540 16500 370 428147 547418 360 1521 283872 264066 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x36row1 : UnitChain72 398140 497423 2875000000000000 272:=by
 refine unitStep72 2096880 911 398 435941 500305 398 1063 151433 271895 (by decide +kernel) ?_
 refine unitStep72 2096240 1357 397 435718 501520 397 1071 153758 271700 (by decide +kernel) ?_
 refine unitStep72 2095794 1792 396 435501 502704 396 1079 156083 271487 (by decide +kernel) ?_
 refine unitStep72 2095359 2634 395 435080 504999 394 1095 160732 271019 (by decide +kernel) ?_
 refine unitStep72 2094517 3100 394 434847 506268 393 1104 163330 270838 (by decide +kernel) ?_
 refine unitStep72 2094051 3956 393 434419 508601 391 1121 168258 270365 (by decide +kernel) ?_
 refine unitStep72 2093195 4429 392 434182 509889 390 1130 170884 270180 (by decide +kernel) ?_
 refine unitStep72 2092722 5296 391 433749 512251 388 1148 176095 269703 (by decide +kernel) ?_
 refine unitStep72 2091855 6199 389 433297 514711 386 1167 181595 269253 (by decide +kernel) ?_
 refine unitStep72 2090952 7542 387 432626 518370 383 1197 190242 268535 (by decide +kernel) ?_
 refine unitStep72 2089609 8938 385 431928 522173 380 1229 199472 267841 (by decide +kernel) ?_
 refine unitStep72 2088213 10361 383 431216 526051 377 1262 209034 267138 (by decide +kernel) ?_
 refine unitStep72 2086790 12268 380 430263 531246 373 1310 222854 266139 (by decide +kernel) ?_
 refine unitStep72 2084883 14260 377 429267 536673 369 1362 237846 265151 (by decide +kernel) ?_
 refine unitStep72 2082891 16500 373 428147 542775 364 1437 259428 264021 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x36 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:36*l≤c):UnitCoupon72 l c 2875000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(60160),8,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x3
