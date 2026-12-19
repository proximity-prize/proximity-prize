import ProximityPrize.SubmissionBinaryLower.Sphere51
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
/- A certificate for the diagonal and pair bounds. The parameter a is the
   reduction in the pair bound in thousandths. Intervals are closed. -/
def Covers54 (a:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo≤z → z≤28150 →
  ∃ (s d m e:ℤ) (x y p:ℝ),m≤725000∧s≤516∧2*d+z≤871000 ∧
   493550000+2690*z≤m*1000∧10000*s≤10000*e+7*z ∧
   474000-a-8*z≤1000*s∧406000-a-z≤1000*s ∧
   Sphere51.level (B-7251) d e m x y p
def Ticket54 (a:ℤ) (B:ℕ):Prop:=
 7251≤B∧∀z:ℤ,0≤z → 4*a≤1000*z → z≤28150 →
  ∃ (s d m e:ℤ) (x y p:ℝ),m≤725000∧s≤516∧2*d+z≤871000 ∧
   493550000+2690*z≤m*1000∧10000*s≤10000*e+7*z ∧
   474000-a-8*z≤1000*s∧406000-a-z≤1000*s ∧
   Sphere51.level (B-7251) d e m x y p
def Credit54 (a:ℤ) (l c:ℕ):Prop:=
 4*l≤c+300∧4*a≤1000*(c:ℤ) ∧
 8451200000*(l:ℤ)+10000000*a≤2667780000*(c:ℤ) ∧
 8451200000*(l:ℤ)+10000000*a≤460000000000+2132780000*(c:ℤ)
def Coupon54 (l c B:ℕ):Prop:=
 (∃a:ℤ,Ticket54 a B∧Credit54 a l c) ∨
 (850<c∧36*l≤c∧B=90000010000)
private theorem start54 {a:ℤ} {B:ℕ} (lo:ℤ) (b:7251≤B)
  (h:lo=0∨1000*(lo-1)<4*a) (t:Covers54 a B lo):Ticket54 a B:=
 ⟨b,fun z zn za zu=>t z (by omega) zu⟩
private theorem end54 {a:ℤ} {B:ℕ}:Covers54 a B 28151:=by
 intro z l u
 omega
private def check54 (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (m≤725000∧s≤516∧2*d+hi≤871000 ∧
  493550000+2690*hi≤m*1000∧10000*s≤10000*e+7*lo ∧
  474000-a-8*lo≤1000*s∧406000-a-lo≤1000*s ∧
  0<d∧0≤e∧0≤m∧0≤x∧0≤y∧2097154*p≤3*d^2 ∧
  0≤c4∧0≤c3∧0≤c2∧0≤c1 ∧
  2097152*(m*(m^2+x*m+y)^2)<((B-7251:ℕ):ℤ)*(c2*d^2-2097152*e*y^2))
private theorem step54 {a:ℤ} {B:ℕ} {lo:ℤ} (hi s d m e x y p:ℤ)
  (v:check54 a B lo hi s d m e x y p=true) (t:Covers54 a B (hi+1)):Covers54 a B lo:=by
 intro z hz zu
 by_cases h:z≤hi
 case neg=>exact t z (by omega) zu
 simp only [check54,decide_eq_true_eq] at v
 obtain ⟨u1,u2,u3,u4,u5,u6,u7,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by omega,by omega,?_⟩
 unfold Sphere51.level Sphere51.cap Sphere51.c1 Sphere51.c2 Sphere51.c3 Sphere51.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact_mod_cast en
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·exact_mod_cast c4
 ·exact_mod_cast c3
 ·exact_mod_cast c2
 ·exact_mod_cast c1
 ·exact_mod_cast top
theorem ticket54_neg:Ticket54 (-13000) 16050000000000000:=by
 refine start54 0 (by decide) (by decide) ?_
 refine step54 257 487 435371 494242 487 600 20924 271150 (by decide +kernel) ?_
 refine step54 1537 485 434731 497685 485 602 21816 270353 (by decide +kernel) ?_
 refine step54 8255 475 431372 515756 474 619 27097 266191 (by decide +kernel) ?_
 refine step54 28150 421 421425 569274 416 797 77624 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_0:Ticket54 (0) 11100000000000000:=by
 refine start54 0 (by decide) (by decide) ?_
 refine step54 387 474 435306 494592 474 638 31208 271069 (by decide +kernel) ?_
 refine step54 2002 471 434499 498936 471 643 32933 270065 (by decide +kernel) ?_
 refine step54 9211 458 430894 518328 457 673 41762 265602 (by decide +kernel) ?_
 refine step54 28150 401 421425 569274 395 938 116373 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_14985:Ticket54 (14985) 7890000000000000:=by
 refine start54 60 (by decide) (by decide) ?_
 refine step54 386 459 435307 494589 459 689 45349 271070 (by decide +kernel) ?_
 refine step54 1792 456 434604 498371 456 697 47572 270195 (by decide +kernel) ?_
 refine step54 7276 445 431862 513123 444 730 57253 266796 (by decide +kernel) ?_
 refine step54 28150 401 421425 569274 396 930 114168 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_22627:Ticket54 (22627) 6780000000000000:=by
 refine start54 91 (by decide) (by decide) ?_
 refine step54 547 451 435226 495022 451 720 53971 270969 (by decide +kernel) ?_
 refine step54 2322 447 434339 499797 447 732 57367 269866 (by decide +kernel) ?_
 refine step54 8842 433 431079 517335 432 781 71607 265830 (by decide +kernel) ?_
 refine step54 28150 381 421425 569274 375 1135 171724 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_23203:Ticket54 (23203) 6760000000000000:=by
 refine start54 93 (by decide) (by decide) ?_
 refine step54 478 451 435261 494836 451 721 54022 271013 (by decide +kernel) ?_
 refine step54 2252 447 434374 499608 447 732 57419 269909 (by decide +kernel) ?_
 refine step54 8769 433 431115 517139 432 781 71669 265874 (by decide +kernel) ?_
 refine step54 28150 381 421425 569274 375 1135 171724 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_35035:Ticket54 (35035) 5370000000000000:=by
 refine start54 141 (by decide) (by decide) ?_
 refine step54 621 438 435189 495221 438 779 70334 270923 (by decide +kernel) ?_
 refine step54 2289 434 434355 499708 434 794 74543 269886 (by decide +kernel) ?_
 refine step54 8089 421 431455 515310 420 851 91053 266294 (by decide +kernel) ?_
 refine step54 28150 375 421425 569274 370 1200 190016 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_28682:Ticket54 (28682) 6070000000000000:=by
 refine start54 115 (by decide) (by decide) ?_
 refine step54 575 445 435212 495097 445 746 61152 270952 (by decide +kernel) ?_
 refine step54 2293 441 434353 499719 441 759 64899 269883 (by decide +kernel) ?_
 refine step54 8648 427 431176 516814 426 814 80674 265950 (by decide +kernel) ?_
 refine step54 28150 377 421425 569274 371 1187 186172 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_43307:Ticket54 (43307) 4680000000000000:=by
 refine start54 174 (by decide) (by decide) ?_
 refine step54 594 430 435203 495148 430 821 82154 270940 (by decide +kernel) ?_
 refine step54 2220 426 434390 499522 426 838 86981 269929 (by decide +kernel) ?_
 refine step54 7924 413 431538 514866 412 904 106030 266396 (by decide +kernel) ?_
 refine step54 28150 368 421425 569274 363 1306 219952 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_32711:Ticket54 (32711) 5650000000000000:=by
 refine start54 131 (by decide) (by decide) ?_
 refine step54 577 441 435211 495103 441 765 66304 270950 (by decide +kernel) ?_
 refine step54 2264 437 434368 499641 437 779 70310 269902 (by decide +kernel) ?_
 refine step54 8115 424 431442 515380 423 833 85983 266278 (by decide +kernel) ?_
 refine step54 28150 377 421425 569274 372 1173 182424 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_49390:Ticket54 (49390) 4240000000000000:=by
 refine start54 198 (by decide) (by decide) ?_
 refine step54 609 424 435195 495189 424 856 92016 270931 (by decide +kernel) ?_
 refine step54 2215 420 434392 499509 420 875 97379 269932 (by decide +kernel) ?_
 refine step54 7886 407 431557 514764 406 948 118657 266420 (by decide +kernel) ?_
 refine step54 28150 362 421425 569274 357 1414 250727 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_35933:Ticket54 (35933) 5290000000000000:=by
 refine start54 144 (by decide) (by decide) ?_
 refine step54 678 437 435161 495374 437 784 71682 270888 (by decide +kernel) ?_
 refine step54 2340 433 434330 499845 433 799 75960 269855 (by decide +kernel) ?_
 refine step54 8126 420 431437 515409 419 857 92753 266272 (by decide +kernel) ?_
 refine step54 28150 374 421425 569274 369 1214 193960 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_54256:Ticket54 (54256) 3870000000000000:=by
 refine start54 218 (by decide) (by decide) ?_
 refine step54 765 418 435117 495608 418 894 102747 270833 (by decide +kernel) ?_
 refine step54 2362 414 434319 499904 414 914 108717 269841 (by decide +kernel) ?_
 refine step54 8034 401 431483 515162 400 997 132532 266328 (by decide +kernel) ?_
 refine step54 28150 356 421425 569274 351 1544 287722 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_39317:Ticket54 (39317) 5010000000000000:=by
 refine start54 158 (by decide) (by decide) ?_
 refine step54 608 434 435196 495186 434 800 76062 270932 (by decide +kernel) ?_
 refine step54 2253 430 434373 499611 430 815 80566 269908 (by decide +kernel) ?_
 refine step54 7998 417 431501 515065 416 877 98290 266351 (by decide +kernel) ?_
 refine step54 28150 371 421425 569274 366 1258 206430 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_59365:Ticket54 (59365) 3570000000000000:=by
 refine start54 238 (by decide) (by decide) ?_
 refine step54 763 413 435118 495603 413 929 112739 270835 (by decide +kernel) ?_
 refine step54 2356 409 434322 499888 409 951 119296 269845 (by decide +kernel) ?_
 refine step54 8052 396 431474 515210 395 1043 145585 266317 (by decide +kernel) ?_
 refine step54 28150 351 421425 569274 346 1673 324771 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_42379:Ticket54 (42379) 4760000000000000:=by
 refine start54 170 (by decide) (by decide) ?_
 refine step54 598 431 435201 495159 431 816 80594 270938 (by decide +kernel) ?_
 refine step54 2228 427 434386 499544 427 832 85339 269924 (by decide +kernel) ?_
 refine step54 7942 414 431529 514914 413 897 104043 266385 (by decide +kernel) ?_
 refine step54 28150 369 421425 569274 364 1289 215320 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_63988:Ticket54 (63988) 3300000000000000:=by
 refine start54 256 (by decide) (by decide) ?_
 refine step54 804 408 435098 495713 408 967 123623 270810 (by decide +kernel) ?_
 refine step54 2400 404 434300 500006 404 992 130841 269817 (by decide +kernel) ?_
 refine step54 8142 391 431429 515452 390 1093 159953 266262 (by decide +kernel) ?_
 refine step54 28150 345 421425 569274 340 1863 379287 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_45763:Ticket54 (45763) 4470000000000000:=by
 refine start54 184 (by decide) (by decide) ?_
 refine step54 692 427 435154 495412 427 838 86874 270879 (by decide +kernel) ?_
 refine step54 2308 423 434346 499759 423 855 91955 269874 (by decide +kernel) ?_
 refine step54 7994 410 431503 515054 409 925 112057 266353 (by decide +kernel) ?_
 refine step54 28150 365 421425 569274 360 1358 234664 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_69097:Ticket54 (69097) 3040000000000000:=by
 refine start54 277 (by decide) (by decide) ?_
 refine step54 760 403 435120 495595 403 1009 135711 270837 (by decide +kernel) ?_
 refine step54 2366 399 434317 499915 399 1036 143693 269838 (by decide +kernel) ?_
 refine step54 8175 386 431412 515541 385 1149 176092 266241 (by decide +kernel) ?_
 refine step54 28150 340 421425 569274 335 2060 436148 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_49630:Ticket54 (49630) 4190000000000000:=by
 refine start54 199 (by decide) (by decide) ?_
 refine step54 720 423 435140 495487 423 862 93640 270862 (by decide +kernel) ?_
 refine step54 2324 419 434338 499802 419 881 99095 269865 (by decide +kernel) ?_
 refine step54 7996 406 431502 515060 405 956 120746 266352 (by decide +kernel) ?_
 refine step54 28150 361 421425 569274 356 1434 256415 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_74937:Ticket54 (74937) 2760000000000000:=by
 refine start54 300 (by decide) (by decide) ?_
 refine step54 768 397 435116 495616 397 1065 151809 270832 (by decide +kernel) ?_
 refine step54 2394 393 434303 499990 393 1096 160857 269821 (by decide +kernel) ?_
 refine step54 8319 380 431340 515929 379 1224 197891 266152 (by decide +kernel) ?_
 refine step54 28150 333 421425 569274 328 2426 541710 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_54625:Ticket54 (54625) 3860000000000000:=by
 refine start54 219 (by decide) (by decide) ?_
 refine step54 702 418 435149 495439 418 894 102821 270873 (by decide +kernel) ?_
 refine step54 2298 414 434351 499732 414 915 108795 269881 (by decide +kernel) ?_
 refine step54 7969 401 431515 514987 400 997 132626 266368 (by decide +kernel) ?_
 refine step54 28150 356 421425 569274 351 1544 287722 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_82479:Ticket54 (82479) 2420000000000000:=by
 refine start54 330 (by decide) (by decide) ?_
 refine step54 766 389 435117 495611 389 1151 176750 270833 (by decide +kernel) ?_
 refine step54 2014 386 434493 498968 386 1178 184782 270057 (by decide +kernel) ?_
 refine step54 6767 376 432116 511754 375 1294 218304 267110 (by decide +kernel) ?_
 refine step54 28150 338 421425 569274 334 2105 449115 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_62038:Ticket54 (62038) 3400000000000000:=by
 refine start54 249 (by decide) (by decide) ?_
 refine step54 748 410 435126 495563 410 951 119201 270845 (by decide +kernel) ?_
 refine step54 2342 406 434329 499850 406 975 126146 269853 (by decide +kernel) ?_
 refine step54 7644 394 431678 514113 393 1065 151887 266569 (by decide +kernel) ?_
 refine step54 28150 351 421425 569274 346 1673 324771 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_93671:Ticket54 (93671) 2000000000000000:=by
 refine start54 375 (by decide) (by decide) ?_
 refine step54 694 378 435153 495417 378 1298 219752 270878 (by decide +kernel) ?_
 refine step54 2009 375 434495 498955 375 1334 230250 270060 (by decide +kernel) ?_
 refine step54 7081 365 431959 512598 364 1488 274786 266916 (by decide +kernel) ?_
 refine step54 28150 324 421425 569274 320 3060 725023 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_74929:Ticket54 (74929) 2760000000000000:=by
 refine start54 300 (by decide) (by decide) ?_
 refine step54 768 397 435116 495616 397 1065 151809 270832 (by decide +kernel) ?_
 refine step54 2394 393 434303 499990 393 1096 160857 269821 (by decide +kernel) ?_
 refine step54 8319 380 431340 515929 379 1224 197891 266152 (by decide +kernel) ?_
 refine step54 28150 333 421425 569274 328 2426 541710 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_113135:Ticket54 (113135) 1370000000000000:=by
 refine start54 453 (by decide) (by decide) ?_
 refine step54 763 358 435118 495603 358 1706 339975 270835 (by decide +kernel) ?_
 refine step54 2306 355 434347 499754 355 1771 358803 269876 (by decide +kernel) ?_
 refine step54 9638 343 430681 519477 342 2121 460186 265339 (by decide +kernel) ?_
 refine step54 28150 284 421425 569274 278 8108 2000000 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_108768:Ticket54 (108768) 1490000000000000:=by
 refine start54 436 (by decide) (by decide) ?_
 refine step54 807 362 435096 495721 362 1603 309416 270807 (by decide +kernel) ?_
 refine step54 2291 359 434354 499713 359 1660 325928 269884 (by decide +kernel) ?_
 refine step54 9284 347 430858 518524 346 1964 413819 265557 (by decide +kernel) ?_
 refine step54 28150 291 421425 569274 285 7909 2000000 254057 (by decide +kernel) ?_
 exact end54
theorem ticket54_164229:Ticket54 (164229) 140000000000000:=by
 refine start54 657 (by decide) (by decide) ?_
 refine step54 4175 305 433412 504781 305 15823 4557369 268715 (by decide +kernel) ?_
 refine step54 22927 277 424036 555224 275 8208 2000000 257215 (by decide +kernel) ?_
 refine step54 28150 219 421425 569274 265 8506 2000000 254057 (by decide +kernel) ?_
 exact end54
