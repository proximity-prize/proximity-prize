import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private def pB_g5_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1805 3650 5535) (quad 9221 12984 16824 22458)) (n (quad 28203 34059 41699 49481) (quad 57405 67100 76965 87000))) (n (n (quad 98790 110775 122955 136871) (quad 151004 165354 181418 197718)) (n (quad 214254 232479 250956 269685) (quad 290075 310730 331650 354200)))) (n (n (n (quad 377025 400125 424821 449799) (quad 475059 501878 528983 556374)) (n (quad 585284 614481 643965 674926) (quad 706173 737708 770677 803932))) (n (n (quad 837475 872410 907630 943139) (quad 979997 1017140 1054572 1093311)) (n (quad 1132334 1171647 1212224 1253085) (quad 1294236 1336609 1379265 1422212))))) (n (n (n (n (quad 1466338 1510747 1555447 1601284) (quad 1647403 1693814 1741319 1789106)) (n (quad 1837185 1886316 1935728 1985433) (quad 2036147 2087142 2138430 2190685))) (n (n (quad 2243220 2296049 2349802 2403835) (quad 2458162 2513371 2568859 2624642)) (n (quad 2681264 2738165 2795361 2853354) (quad 2911625 2970192 3029513 3089112)))) (n (n (n (quad 3149007 3209614 3270498 3331679) (quad 3393529 3455656 3518080 3581131)) (n (quad 3644458 3708083 3772292 3836777) (quad 3901560 3966885 4032485 4098384))) (n (n (quad 4164782 4231455 4298427 4365856) (quad 4433559 4501562 4569979 4638670)) (n (quad 4707661 4777024 4846660 4916597) (quad 4986863 5057402 5128242 5199369)))))) (n (n (n (n (n (quad 5270769 5342429 5414336 5486477) (quad 5558840 5631413 5704184 5777142)) (n (quad 5850276 5923575 5997029 6070628) (quad 6144362 6218222 6292199 6366284))) (n (n (quad 6440469 6514746 6589107 6663545) (quad 6738053 6812624 6887252 6961931)) (n (quad 7036655 7111419 7186218 7261047) (quad 7335902 7410779 7485674 7560584)))) (n (n (n (quad 7635506 7710437 7785375 7860318) (quad 7935264 8010212 8085161 8160110)) (n (quad 8235059 8310008 8384957 8459906) (quad 8534855 8609804 8684753 8759702))) (n (n (quad 8834651 8909600 8984549 9059498) (quad 9134447 9209396 9284345 9359294)) (n (quad 9434243 9509192 9584141 9659090) (quad 9734039 9808988 9883937 9958886))))) (n (n (n (n (quad 10033835 10108784 10183733 10258682) (quad 10333631 10408580 10483529 10558478)) (n (quad 10633427 10708376 10783325 10858274) (quad 10933223 11008172 11083121 11158070))) (n (n (quad 11233019 11307968 11382917 11457866) (quad 11532815 11607764 11682713 11757662)) (n (quad 11832611 11907560 11982509 12057458) (quad 12132407 12207356 12282305 12357254)))) (n (n (n (quad 12432203 12507152 12582101 12657050) (quad 12731999 12806948 12881897 12956846)) (n (quad 13031795 13106744 13181693 13256642) (quad 13331591 13406540 13481489 13556438))) (n (n (quad 13631387 13706336 13781285 13856234) (quad 13931183 14006132 14081081 14156030)) (n (quad 14230979 14305928 14380877 14455826) (quad 14530775 14605724 14680673 14755622))))))) (n (n (n (n (n (n (quad 14830571 14905520 14980469 15055418) (quad 15130367 15205316 15280265 15355214)) (n (quad 15430163 15505112 15580061 15655010) (quad 15729959 15804908 15879857 15954806))) (n (n (quad 16029755 16104704 16179653 16254602) (quad 16329551 16404500 16479449 16554398)) (n (quad 16629347 16704296 16779245 16854194) (quad 16929143 17004092 17079041 17153990)))) (n (n (n (quad 17228939 17303888 17378837 17453786) (quad 17528735 17603684 17678633 17753582)) (n (quad 17828531 17903480 17978429 18053378) (quad 18128327 18203276 18278225 18353174))) (n (n (quad 18428123 18503072 18578021 18652970) (quad 18727919 18802868 18877817 18952766)) (n (quad 19027715 19102664 19177613 19252562) (quad 19327511 19402460 19477409 19552358))))) (n (n (n (n (quad 19627307 19702256 19777205 19852154) (quad 19927103 20002052 20077001 20151950)) (n (quad 20226899 20301848 20376797 20451746) (quad 20526695 20601644 20676593 20751542))) (n (n (quad 20826491 20901440 20976389 21051338) (quad 21126287 21201236 21276185 21351134)) (n (quad 21426083 21501032 21575981 21650930) (quad 21725879 21800828 21875777 21950726)))) (n (n (n (quad 22025675 22100624 22175573 22250522) (quad 22325471 22400420 22475369 22550318)) (n (quad 22625267 22700216 22775165 22850114) (quad 22925063 23000012 23074961 23149910))) (n (n (quad 23224859 23299808 23374757 23449706) (quad 23524655 23599604 23674553 23749502)) (n (quad 23824451 23899400 23974349 24049298) (quad 24124247 24199196 24274145 24349094)))))) (n (n (n (n (n (quad 24424043 24498992 24573941 24648890) (quad 24723839 24798788 24873737 24948686)) (n (quad 25023635 25098584 25173533 25248482) (quad 25323431 25398380 25473329 25548278))) (n (n (quad 25623227 25698176 25773125 25848074) (quad 25923023 25997972 26072921 26147870)) (n (quad 26222819 26297768 26372717 26447666) (quad 26522615 26597564 26672513 26747462)))) (n (n (n (quad 26822411 26897360 26972309 27047258) (quad 27122207 27197156 27272105 27347054)) (n (quad 27422003 27496952 27571901 27646850) (quad 27721799 27796748 27871697 27946646))) (n (n (quad 28021595 28096544 28171493 28246442) (quad 28321391 28396340 28471289 28546238)) (n (quad 28621187 28696136 28771085 28846034) (quad 28920983 28995932 29070881 29145830))))) (n (n (n (n (quad 29220779 29295728 29370677 29445626) (quad 29520575 29595524 29670473 29745422)) (n (quad 29820371 29895320 29970269 30045218) (quad 30120167 30195116 30270065 30345014))) (n (n (quad 30419963 30494912 30569861 30644810) (quad 30719759 30794708 30869657 30944606)) (n (quad 31019555 31094504 31169453 31244402) (quad 31319351 31394300 31469249 31544198)))) (n (n (n (quad 31619147 31694096 31769045 31843994) (quad 31918943 31993892 32068841 32143790)) (n (quad 32218739 32293688 32368637 32443586) (quad 32518535 32593484 32668433 32743382))) (n (n (quad 32818331 32893280 32968229 33043178) (quad 33118127 33193076 33268025 33342974)) (n (quad 33417923 33492872 33567821 33642770) (quad 33717719 33792668 33867617 33942566))))))))
private def pT_g5_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76619 83132))) (n (n (quad 90045 97372 105128 113326) (quad 121981 131107 140718 150828)) (n (quad 161452 172603 184296 196545) (quad 209364 222767 236769 251383))))) (n (n (n (n (quad 266624 282506 299043 316249) (quad 334139 352726 372025 392050)) (n (quad 412815 434334 456622 479692) (quad 503559 528237 553740 580082))) (n (n (quad 607278 635341 664286 694127) (quad 724878 756553 789167 822733)) (n (quad 857266 892780 929289 966807) (quad 1005349 1044928 1085559 1127256)))) (n (n (n (quad 1170033 1213904 1258884 1304986) (quad 1352225 1400615 1450170 1500904)) (n (quad 1552832 1605967 1660324 1715917) (quad 1772760 1830867 1890253 1950931))) (n (n (quad 2012916 2076222 2140863 2206853) (quad 2274207 2342938 2413061 2484590)) (n (quad 2557539 2631922 2707754 2785048) (quad 2863819 2944081 3025848 3109134)))))) (n (n (n (n (n (quad 3193953 3280318 3368242 3457738) (quad 3548818 3641494 3735778 3831681)) (n (quad 3929214 4028388 4129213 4231699) (quad 4335856 4441693 4549219 4658443))) (n (n (quad 4769373 4882017 4996383 5112478) (quad 5230309 5349883 5471206 5594284)) (n (quad 5719123 5845728 5974104 6104256) (quad 6236188 6369904 6505408 6642703)))) (n (n (n (quad 6781792 6922678 7065363 7209849) (quad 7356138 7504231 7654129 7805833)) (n (quad 7959343 8114659 8271781 8430709) (quad 8591443 8753983 8918329 9084481))) (n (n (quad 9252439 9422203 9593773 9767149) (quad 9942331 10119319 10298113 10478713)) (n (quad 10661119 10845331 11031349 11219173) (quad 11408803 11600239 11793481 11988529))))) (n (n (n (n (quad 12185383 12384043 12584509 12786781) (quad 12990859 13196743 13404433 13613929)) (n (quad 13825231 14038339 14253253 14469973) (quad 14688499 14908831 15130969 15354913))) (n (n (quad 15580663 15808219 16037581 16268749) (quad 16501723 16736503 16973089 17211481)) (n (quad 17451679 17693683 17937493 18183109) (quad 18430531 18679759 18930793 19183633)))) (n (n (n (quad 19438279 19694731 19952989 20213053) (quad 20474923 20738599 21004081 21271369)) (n (quad 21540463 21811363 22084069 22358581) (quad 22634899 22913023 23192953 23474689))) (n (n (quad 23758231 24043579 24330733 24619693) (quad 24910459 25203031 25497409 25793593)) (n (quad 26091583 26391379 26692981 26996389) (quad 27301603 27608623 27917449 28228081))))))) (n (n (n (n (n (n (quad 28540519 28854763 29170813 29488669) (quad 29808331 30129799 30453073 30778153)) (n (quad 31105039 31433731 31764229 32096533) (quad 32430643 32766559 33104281 33443809))) (n (n (quad 33785143 34128283 34473229 34819981) (quad 35168539 35518903 35871073 36225049)) (n (quad 36580831 36938419 37297813 37659013) (quad 38022019 38386831 38753449 39121873)))) (n (n (n (quad 39492103 39864139 40237981 40613629) (quad 40991083 41370343 41751409 42134281)) (n (quad 42518959 42905443 43293733 43683829) (quad 44075731 44469439 44864953 45262273))) (n (n (quad 45661399 46062331 46465069 46869613) (quad 47275963 47684119 48094081 48505849)) (n (quad 48919423 49334803 49751989 50170981) (quad 50591779 51014383 51438793 51865009))))) (n (n (n (n (quad 52293031 52722859 53154493 53587933) (quad 54023179 54460231 54899089 55339753)) (n (quad 55782223 56226499 56672581 57120469) (quad 57570163 58021663 58474969 58930081))) (n (n (quad 59386999 59845723 60306253 60768589) (quad 61232731 61698679 62166433 62635993)) (n (quad 63107359 63580531 64055509 64532293) (quad 65010883 65491279 65973481 66457489)))) (n (n (n (quad 66943303 67430923 67920349 68411581) (quad 68904619 69399463 69896113 70394569)) (n (quad 70894831 71396899 71900773 72406453) (quad 72913939 73423231 73934329 74447233))) (n (n (quad 74961943 75478459 75996781 76516909) (quad 77038843 77562583 78088129 78615481)) (n (quad 79144639 79675603 80208373 80742949) (quad 81279331 81817519 82357513 82899313)))))) (n (n (n (n (n (quad 83442919 83988331 84535549 85084573) (quad 85635403 86188039 86742481 87298729)) (n (quad 87856783 88416643 88978309 89541781) (quad 90107059 90674143 91243033 91813729))) (n (n (quad 92386231 92960539 93536653 94114573) (quad 94694299 95275831 95859169 96444313)) (n (quad 97031263 97620019 98210581 98802949) (quad 99397123 99993103 100590889 101190481)))) (n (n (n (quad 101791879 102395083 103000093 103606909) (quad 104215531 104825959 105438193 106052233)) (n (quad 106668079 107285731 107905189 108526453) (quad 109149523 109774399 110401081 111029569))) (n (n (quad 111659863 112291963 112925869 113561581) (quad 114199099 114838423 115479553 116122489)) (n (quad 116767231 117413779 118062133 118712293) (quad 119364259 120018031 120673609 121330993))))) (n (n (n (n (quad 121990183 122651179 123313981 123978589) (quad 124645003 125313223 125983249 126655081)) (n (quad 127328719 128004163 128681413 129360469) (quad 130041331 130723999 131408473 132094753))) (n (n (quad 132782839 133472731 134164429 134857933) (quad 135553243 136250359 136949281 137650009)) (n (quad 138352543 139056883 139763029 140470981) (quad 141180739 141892303 142605673 143320849)))) (n (n (n (quad 144037831 144756619 145477213 146199613) (quad 146923819 147649831 148377649 149107273)) (n (quad 149838703 150571939 151306981 152043829) (quad 152782483 153522943 154265209 155009281))) (n (n (quad 155755159 156502843 157252333 158003629) (quad 158756731 159511639 160268353 161026873)) (n (quad 161787199 162549331 163313269 164079013) (quad 164846563 165615919 166387081 167160049))))))))
private theorem hpT_g5_1_10 : buildWUTables 83 42 = (pB_g5_1_10, pT_g5_1_10) := by decide +kernel
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g5_1_10, pT_g5_1_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_10 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) := by decide +kernel
private def ivs_g5_1_4 : List AQInterval := [⟨10, 238, 7, 519079, 1006966, 67956585090, 65816249544, 0⟩, ⟨10, 252, 7, 1006967, 1413301, 0, 0, 0⟩, ⟨10, 229, 3, 1413302, 2546483, 271524271060, 270858636956, 0⟩, ⟨10, 174, 0, 2546484, 3930000, 0, 0, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon false 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_10 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) := by decide +kernel
private def ivs_g5_1_5 : List AQInterval := [⟨10, 246, 7, 650150, 1208032, 40042691448, 38329259728, 0⟩, ⟨10, 251, 6, 1208033, 1687574, 36894257716, 35028907862, 0⟩, ⟨10, 197, 0, 1687575, 3930000, 520942362607, 520868416854, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon false 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_10 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := by decide +kernel
private def ivs_g5_1_6 : List AQInterval := [⟨10, 252, 7, 781221, 1358958, 11877628543, 10013969566, 0⟩, ⟨10, 256, 6, 1358959, 1847210, 2742879844, 1556242862, 0⟩, ⟨10, 198, 0, 1847211, 3930000, 511884990758, 511789944134, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon false 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_10 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := by decide +kernel
private def ivs_g5_1_7 : List AQInterval := [⟨10, 259, 7, 912292, 1460666, 503737408, 0, 0⟩, ⟨10, 261, 6, 1460667, 1952617, 13264312033, 12033269956, 0⟩, ⟨10, 224, 2, 1952618, 3930000, 289056009862, 288595746779, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon false 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_10 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := by decide +kernel
private def ivs_g5_1_8 : List AQInterval := [⟨10, 256, 7, 1043363, 1368996, 0, 0, 0⟩, ⟨10, 258, 6, 1368997, 1841605, 22696445318, 20364166972, 0⟩, ⟨10, 261, 5, 1841606, 2447410, 35866124346, 34006071433, 0⟩, ⟨10, 186, 0, 2447411, 3930000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon false 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_8_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_10 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) := by decide +kernel
private def ivs_g5_1_9 : List AQInterval := [⟨10, 255, 6, 1174434, 1689386, 49929051424, 47022956409, 0⟩, ⟨10, 255, 5, 1689387, 2170608, 68689833941, 66602910001, 0⟩, ⟨10, 241, 3, 2170609, 3136426, 211418888499, 210560031175, 0⟩, ⟨10, 174, 0, 3136427, 3930000, 0, 0, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon false 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_10 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) := by decide +kernel
private def ivs_g5_1_10 : List AQInterval := [⟨10, 262, 6, 1305505, 1874102, 31188263680, 29443430704, 0⟩, ⟨10, 262, 5, 1874103, 2425664, 48058411092, 45889305053, 0⟩, ⟨10, 227, 2, 2425665, 3930000, 273406096660, 272976267810, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon false 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_10_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_10 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := by decide +kernel
private def ivs_g5_1_11 : List AQInterval := [⟨10, 268, 6, 1436576, 2023636, 12620371314, 11416404235, 0⟩, ⟨10, 267, 5, 2023637, 2603662, 28403570858, 26926956719, 0⟩, ⟨10, 227, 2, 2603663, 3930000, 262021045738, 261613003222, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon false 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_11_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_10 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := by decide +kernel
private def ivs_g5_1_12 : List AQInterval := [⟨10, 273, 6, 1567647, 2094922, 0, 0, 0⟩, ⟨10, 269, 5, 2094923, 2678254, 12155772872, 11149510301, 0⟩, ⟨10, 251, 3, 2678255, 3765913, 158351553902, 157730806137, 0⟩, ⟨10, 174, 0, 3765914, 3930000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon false 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_12_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_10 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) := by decide +kernel
private def ivs_g5_1_13 : List AQInterval := [⟨10, 268, 6, 1698718, 1963069, 0, 0, 0⟩, ⟨10, 265, 5, 1963070, 2488073, 35728391538, 34421502510, 0⟩, ⟨10, 263, 4, 2488074, 3163905, 75662472939, 74222322394, 0⟩, ⟨10, 192, 0, 3163906, 3930000, 472525898518, 472716411444, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon false 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_13_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_10 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) := by decide +kernel
private def ivs_g5_1_14 : List AQInterval := [⟨10, 262, 5, 1829789, 2300185, 63680320507, 61881310353, 0⟩, ⟨10, 276, 5, 2300186, 2879186, 0, 0, 0⟩, ⟨10, 253, 3, 2879187, 3803371, 145197369347, 144432959944, 0⟩, ⟨10, 176, 0, 3803372, 3930000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (414477, 64283065, 22321859, 11851310023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon false 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_14_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_10 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) := by decide +kernel
private def ivs_g5_1_15 : List AQInterval := [⟨10, 269, 5, 1960860, 2543831, 44401740176, 43084233220, 0⟩, ⟨10, 263, 4, 2543832, 3159100, 58003164607, 56963512255, 0⟩, ⟨10, 235, 2, 3159101, 3930000, 257232438419, 256161042668, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon false 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_15_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_10 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) := by decide +kernel
private def ivs_g5_1_16 : List AQInterval := [⟨10, 274, 5, 2091931, 2725313, 21930549139, 20914835375, 0⟩, ⟨10, 269, 4, 2725314, 3431475, 44383277335, 43456133509, 0⟩, ⟨10, 233, 2, 3431476, 3930000, 224921537034, 224453270438, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon false 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_16_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_10 : statsWU 267 83 42 = (409059, 62825623, 22022966, 11459254513) := by decide +kernel
private def ivs_g5_1_17 : List AQInterval := [⟨10, 279, 5, 2223002, 2874528, 7334611959, 5775154147, 0⟩, ⟨10, 273, 4, 2874529, 3619970, 24701079282, 23790119378, 0⟩, ⟨10, 218, 1, 3619971, 3930000, 354411245228, 354097637929, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon false 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_17_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_10 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := by decide +kernel
private def ivs_g5_1_18 : List AQInterval := [⟨10, 284, 5, 2354073, 2972166, 329688004, 0, 0⟩, ⟨10, 276, 4, 2972167, 3724079, 23777436718, 22798522828, 0⟩, ⟨10, 237, 2, 3724080, 3930000, 187145628500, 186774236879, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon false 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_18_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_10 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) := by decide +kernel
private def ivs_g5_1_19 : List AQInterval := [⟨10, 283, 5, 2485144, 2890892, 0, 0, 0⟩, ⟨10, 273, 4, 2890893, 3577381, 26521594590, 25603852106, 0⟩, ⟨10, 257, 3, 3577382, 3930000, 32330659684, 31751295143, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon false 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_10 : statsWU 264 83 42 = (403641, 61384435, 21724073, 11075894893) := by decide +kernel
private def ivs_g5_1_20 : List AQInterval := [⟨10, 282, 5, 2616215, 2759386, 0, 0, 0⟩, ⟨10, 269, 4, 2759387, 3297784, 60785893211, 59136216993, 0⟩, ⟨10, 281, 4, 3297785, 3930000, 0, 0, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (403641, 61384435, 21724073, 11075894893)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon false 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_10 : statsWU 263 83 42 = (401835, 60907651, 21624442, 10950023917) := by decide +kernel
private def ivs_g5_1_21 : List AQInterval := [⟨10, 268, 4, 2747286, 3206713, 66397955214, 64845261307, 0⟩, ⟨10, 282, 4, 3206714, 3930000, 0, 0, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (401835, 60907651, 21624442, 10950023917)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon false 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_10 : statsWU 262 83 42 = (400029, 60432673, 21524811, 10825104703) := by decide +kernel
private def ivs_g5_1_22 : List AQInterval := [⟨10, 275, 4, 2878357, 3513472, 53340043704, 51988989562, 0⟩, ⟨10, 258, 3, 3513473, 3930000, 72778246716, 71750119905, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (400029, 60432673, 21524811, 10825104703)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon false 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_10 : statsWU 261 83 42 = (398223, 59959501, 21425180, 10701133639) := by decide +kernel
private def ivs_g5_1_23 : List AQInterval := [⟨10, 280, 4, 3009428, 3727563, 38045765007, 37015819509, 0⟩, ⟨10, 259, 3, 3727564, 3930000, 38352121215, 37680998742, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon false 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_10 : statsWU 260 83 42 = (396417, 59488135, 21325549, 10578107113) := by decide +kernel
private def ivs_g5_1_24 : List AQInterval := [⟨10, 284, 4, 3140499, 3908784, 19600875437, 18783502030, 0⟩, ⟨10, 259, 3, 3908785, 3930000, 51528350802, 50767440895, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon false 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_10 : statsWU 259 83 42 = (394611, 59018575, 21225918, 10456021513) := by decide +kernel
private def ivs_g5_1_25 : List AQInterval := [⟨10, 284, 4, 3271570, 3930000, 0, 0, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon false 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_10 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) := by decide +kernel
private def ivs_g5_1_26 : List AQInterval := [⟨10, 285, 4, 3402641, 3930000, 0, 0, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon false 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_10 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) := by decide +kernel
private def ivs_g5_1_27 : List AQInterval := [⟨10, 286, 4, 3533712, 3930000, 0, 0, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon false 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_10.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_10 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) := by decide +kernel
private def ivs_g5_1_28 : List AQInterval := [⟨10, 287, 4, 3664783, 3930000, 0, 0, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 10)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon false 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_10.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_10.symm)
    (by decide +kernel)

theorem groupLo_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g5_1_4, hpr_g5_1_4⟩
  | 5 => exact ⟨ivs_g5_1_5, hpr_g5_1_5⟩
  | 6 => exact ⟨ivs_g5_1_6, hpr_g5_1_6⟩
  | 7 => exact ⟨ivs_g5_1_7, hpr_g5_1_7⟩
  | 8 => exact ⟨ivs_g5_1_8, hpr_g5_1_8⟩
  | 9 => exact ⟨ivs_g5_1_9, hpr_g5_1_9⟩
  | 10 => exact ⟨ivs_g5_1_10, hpr_g5_1_10⟩
  | 11 => exact ⟨ivs_g5_1_11, hpr_g5_1_11⟩
  | 12 => exact ⟨ivs_g5_1_12, hpr_g5_1_12⟩
  | 13 => exact ⟨ivs_g5_1_13, hpr_g5_1_13⟩
  | 14 => exact ⟨ivs_g5_1_14, hpr_g5_1_14⟩
  | 15 => exact ⟨ivs_g5_1_15, hpr_g5_1_15⟩
  | 16 => exact ⟨ivs_g5_1_16, hpr_g5_1_16⟩
  | 17 => exact ⟨ivs_g5_1_17, hpr_g5_1_17⟩
  | 18 => exact ⟨ivs_g5_1_18, hpr_g5_1_18⟩
  | 19 => exact ⟨ivs_g5_1_19, hpr_g5_1_19⟩
  | 20 => exact ⟨ivs_g5_1_20, hpr_g5_1_20⟩
  | 21 => exact ⟨ivs_g5_1_21, hpr_g5_1_21⟩
  | 22 => exact ⟨ivs_g5_1_22, hpr_g5_1_22⟩
  | 23 => exact ⟨ivs_g5_1_23, hpr_g5_1_23⟩
  | 24 => exact ⟨ivs_g5_1_24, hpr_g5_1_24⟩
  | 25 => exact ⟨ivs_g5_1_25, hpr_g5_1_25⟩
  | 26 => exact ⟨ivs_g5_1_26, hpr_g5_1_26⟩
  | 27 => exact ⟨ivs_g5_1_27, hpr_g5_1_27⟩
  | 28 => exact ⟨ivs_g5_1_28, hpr_g5_1_28⟩
  | _ + 29 => omega

private def pB_g6_1_0 : BTree Nat := (n (n (n (n (n (n (n (quad 0 724 1471 2244) (quad 3734 5270 6853 9145)) (n (quad 11502 13925 17046 20248) (quad 23532 27500 31562 35719))) (n (n (quad 40543 45471 50504 56184) (quad 61975 67878 74405 81047)) (n (quad 87805 95161 102634 110225) (quad 118388 126668 135069 144013)))) (n (n (n (quad 153076 162259 171959 181776) (quad 191716 202143 212689 223357)) (n (quad 234486 245732 257103 268905) (quad 280826 292871 305321 317888))) (n (n (quad 330582 343651 356839 370153) (quad 383816 397596 411505 425733)) (n (quad 440080 454555 469323 484208) (quad 499224 514503 529901 545429))))) (n (n (n (n (quad 561194 577076 593091 609313) (quad 625654 642127 658781 675552)) (n (quad 692458 709515 726691 744001) (quad 761436 778989 796650 814436))) (n (n (quad 832314 850300 868386 886564) (quad 904826 923165 941574 960046)) (n (quad 978575 997155 1015780 1034445) (quad 1053145 1071875 1090631 1109409)))) (n (n (n (quad 1128205 1147016 1165839 1184671) (quad 1203510 1222354 1241201 1260050)) (n (quad 1278900 1297750 1316600 1335450) (quad 1354300 1373150 1392000 1410850))) (n (n (quad 1429700 1448550 1467400 1486250) (quad 1505100 1523950 1542800 1561650)) (n (quad 1580500 1599350 1618200 1637050) (quad 1655900 1674750 1693600 1712450)))))) (n (n (n (n (n (quad 1731300 1750150 1769000 1787850) (quad 1806700 1825550 1844400 1863250)) (n (quad 1882100 1900950 1919800 1938650) (quad 1957500 1976350 1995200 2014050))) (n (n (quad 2032900 2051750 2070600 2089450) (quad 2108300 2127150 2146000 2164850)) (n (quad 2183700 2202550 2221400 2240250) (quad 2259100 2277950 2296800 2315650)))) (n (n (n (quad 2334500 2353350 2372200 2391050) (quad 2409900 2428750 2447600 2466450)) (n (quad 2485300 2504150 2523000 2541850) (quad 2560700 2579550 2598400 2617250))) (n (n (quad 2636100 2654950 2673800 2692650) (quad 2711500 2730350 2749200 2768050)) (n (quad 2786900 2805750 2824600 2843450) (quad 2862300 2881150 2900000 2918850))))) (n (n (n (n (quad 2937700 2956550 2975400 2994250) (quad 3013100 3031950 3050800 3069650)) (n (quad 3088500 3107350 3126200 3145050) (quad 3163900 3182750 3201600 3220450))) (n (n (quad 3239300 3258150 3277000 3295850) (quad 3314700 3333550 3352400 3371250)) (n (quad 3390100 3408950 3427800 3446650) (quad 3465500 3484350 3503200 3522050)))) (n (n (n (quad 3540900 3559750 3578600 3597450) (quad 3616300 3635150 3654000 3672850)) (n (quad 3691700 3710550 3729400 3748250) (quad 3767100 3785950 3804800 3823650))) (n (n (quad 3842500 3861350 3880200 3899050) (quad 3917900 3936750 3955600 3974450)) (n (quad 3993300 4012150 4031000 4049850) (quad 4068700 4087550 4106400 4125250))))))) (n (n (n (n (n (n (quad 4144100 4162950 4181800 4200650) (quad 4219500 4238350 4257200 4276050)) (n (quad 4294900 4313750 4332600 4351450) (quad 4370300 4389150 4408000 4426850))) (n (n (quad 4445700 4464550 4483400 4502250) (quad 4521100 4539950 4558800 4577650)) (n (quad 4596500 4615350 4634200 4653050) (quad 4671900 4690750 4709600 4728450)))) (n (n (n (quad 4747300 4766150 4785000 4803850) (quad 4822700 4841550 4860400 4879250)) (n (quad 4898100 4916950 4935800 4954650) (quad 4973500 4992350 5011200 5030050))) (n (n (quad 5048900 5067750 5086600 5105450) (quad 5124300 5143150 5162000 5180850)) (n (quad 5199700 5218550 5237400 5256250) (quad 5275100 5293950 5312800 5331650))))) (n (n (n (n (quad 5350500 5369350 5388200 5407050) (quad 5425900 5444750 5463600 5482450)) (n (quad 5501300 5520150 5539000 5557850) (quad 5576700 5595550 5614400 5633250))) (n (n (quad 5652100 5670950 5689800 5708650) (quad 5727500 5746350 5765200 5784050)) (n (quad 5802900 5821750 5840600 5859450) (quad 5878300 5897150 5916000 5934850)))) (n (n (n (quad 5953700 5972550 5991400 6010250) (quad 6029100 6047950 6066800 6085650)) (n (quad 6104500 6123350 6142200 6161050) (quad 6179900 6198750 6217600 6236450))) (n (n (quad 6255300 6274150 6293000 6311850) (quad 6330700 6349550 6368400 6387250)) (n (quad 6406100 6424950 6443800 6462650) (quad 6481500 6500350 6519200 6538050)))))) (n (n (n (n (n (quad 6556900 6575750 6594600 6613450) (quad 6632300 6651150 6670000 6688850)) (n (quad 6707700 6726550 6745400 6764250) (quad 6783100 6801950 6820800 6839650))) (n (n (quad 6858500 6877350 6896200 6915050) (quad 6933900 6952750 6971600 6990450)) (n (quad 7009300 7028150 7047000 7065850) (quad 7084700 7103550 7122400 7141250)))) (n (n (n (quad 7160100 7178950 7197800 7216650) (quad 7235500 7254350 7273200 7292050)) (n (quad 7310900 7329750 7348600 7367450) (quad 7386300 7405150 7424000 7442850))) (n (n (quad 7461700 7480550 7499400 7518250) (quad 7537100 7555950 7574800 7593650)) (n (quad 7612500 7631350 7650200 7669050) (quad 7687900 7706750 7725600 7744450))))) (n (n (n (n (quad 7763300 7782150 7801000 7819850) (quad 7838700 7857550 7876400 7895250)) (n (quad 7914100 7932950 7951800 7970650) (quad 7989500 8008350 8027200 8046050))) (n (n (quad 8064900 8083750 8102600 8121450) (quad 8140300 8159150 8178000 8196850)) (n (quad 8215700 8234550 8253400 8272250) (quad 8291100 8309950 8328800 8347650)))) (n (n (n (quad 8366500 8385350 8404200 8423050) (quad 8441900 8460750 8479600 8498450)) (n (quad 8517300 8536150 8555000 8573850) (quad 8592700 8611550 8630400 8649250))) (n (n (quad 8668100 8686950 8705800 8724650) (quad 8743500 8762350 8781200 8800050)) (n (quad 8818900 8837750 8856600 8875450) (quad 8894300 8913150 8932000 8950850))))))))
private def pT_g6_1_0 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13569 15370 17341)))) (n (n (n (quad 19489 21825 24356 27093) (quad 30043 33217 36622 40269)) (n (quad 44165 48321 52744 57445) (quad 62431 67713 73298 79197))) (n (n (quad 85417 91969 98860 106101) (quad 113699 121665 130006 138733)) (n (quad 147853 157377 167312 177669) (quad 188455 199681 211354 223485))))) (n (n (n (n (quad 236081 249153 262708 276757) (quad 291307 306369 321950 338061)) (n (quad 354709 371905 389656 407973) (quad 426863 446336 466400 487064))) (n (n (quad 508336 530225 552739 575886) (quad 599674 624110 649201 674954)) (n (quad 701375 728470 756245 784705) (quad 813855 843700 874244 905491)))) (n (n (n (quad 937445 970109 1003486 1037579) (quad 1072390 1107921 1144174 1181150)) (n (quad 1218850 1257275 1296425 1336300) (quad 1376900 1418225 1460275 1503050))) (n (n (quad 1546550 1590775 1635725 1681400) (quad 1727800 1774925 1822775 1871350)) (n (quad 1920650 1970675 2021425 2072900) (quad 2125100 2178025 2231675 2286050)))))) (n (n (n (n (n (quad 2341150 2396975 2453525 2510800) (quad 2568800 2627525 2686975 2747150)) (n (quad 2808050 2869675 2932025 2995100) (quad 3058900 3123425 3188675 3254650))) (n (n (quad 3321350 3388775 3456925 3525800) (quad 3595400 3665725 3736775 3808550)) (n (quad 3881050 3954275 4028225 4102900) (quad 4178300 4254425 4331275 4408850)))) (n (n (n (quad 4487150 4566175 4645925 4726400) (quad 4807600 4889525 4972175 5055550)) (n (quad 5139650 5224475 5310025 5396300) (quad 5483300 5571025 5659475 5748650))) (n (n (quad 5838550 5929175 6020525 6112600) (quad 6205400 6298925 6393175 6488150)) (n (quad 6583850 6680275 6777425 6875300) (quad 6973900 7073225 7173275 7274050))))) (n (n (n (n (quad 7375550 7477775 7580725 7684400) (quad 7788800 7893925 7999775 8106350)) (n (quad 8213650 8321675 8430425 8539900) (quad 8650100 8761025 8872675 8985050))) (n (n (quad 9098150 9211975 9326525 9441800) (quad 9557800 9674525 9791975 9910150)) (n (quad 10029050 10148675 10269025 10390100) (quad 10511900 10634425 10757675 10881650)))) (n (n (n (quad 11006350 11131775 11257925 11384800) (quad 11512400 11640725 11769775 11899550)) (n (quad 12030050 12161275 12293225 12425900) (quad 12559300 12693425 12828275 12963850))) (n (n (quad 13100150 13237175 13374925 13513400) (quad 13652600 13792525 13933175 14074550)) (n (quad 14216650 14359475 14503025 14647300) (quad 14792300 14938025 15084475 15231650))))))) (n (n (n (n (n (n (quad 15379550 15528175 15677525 15827600) (quad 15978400 16129925 16282175 16435150)) (n (quad 16588850 16743275 16898425 17054300) (quad 17210900 17368225 17526275 17685050))) (n (n (quad 17844550 18004775 18165725 18327400) (quad 18489800 18652925 18816775 18981350)) (n (quad 19146650 19312675 19479425 19646900) (quad 19815100 19984025 20153675 20324050)))) (n (n (n (quad 20495150 20666975 20839525 21012800) (quad 21186800 21361525 21536975 21713150)) (n (quad 21890050 22067675 22246025 22425100) (quad 22604900 22785425 22966675 23148650))) (n (n (quad 23331350 23514775 23698925 23883800) (quad 24069400 24255725 24442775 24630550)) (n (quad 24819050 25008275 25198225 25388900) (quad 25580300 25772425 25965275 26158850))))) (n (n (n (n (quad 26353150 26548175 26743925 26940400) (quad 27137600 27335525 27534175 27733550)) (n (quad 27933650 28134475 28336025 28538300) (quad 28741300 28945025 29149475 29354650))) (n (n (quad 29560550 29767175 29974525 30182600) (quad 30391400 30600925 30811175 31022150)) (n (quad 31233850 31446275 31659425 31873300) (quad 32087900 32303225 32519275 32736050)))) (n (n (n (quad 32953550 33171775 33390725 33610400) (quad 33830800 34051925 34273775 34496350)) (n (quad 34719650 34943675 35168425 35393900) (quad 35620100 35847025 36074675 36303050))) (n (n (quad 36532150 36761975 36992525 37223800) (quad 37455800 37688525 37921975 38156150)) (n (quad 38391050 38626675 38863025 39100100) (quad 39337900 39576425 39815675 40055650)))))) (n (n (n (n (n (quad 40296350 40537775 40779925 41022800) (quad 41266400 41510725 41755775 42001550)) (n (quad 42248050 42495275 42743225 42991900) (quad 43241300 43491425 43742275 43993850))) (n (n (quad 44246150 44499175 44752925 45007400) (quad 45262600 45518525 45775175 46032550)) (n (quad 46290650 46549475 46809025 47069300) (quad 47330300 47592025 47854475 48117650)))) (n (n (n (quad 48381550 48646175 48911525 49177600) (quad 49444400 49711925 49980175 50249150)) (n (quad 50518850 50789275 51060425 51332300) (quad 51604900 51878225 52152275 52427050))) (n (n (quad 52702550 52978775 53255725 53533400) (quad 53811800 54090925 54370775 54651350)) (n (quad 54932650 55214675 55497425 55780900) (quad 56065100 56350025 56635675 56922050))))) (n (n (n (n (quad 57209150 57496975 57785525 58074800) (quad 58364800 58655525 58946975 59239150)) (n (quad 59532050 59825675 60120025 60415100) (quad 60710900 61007425 61304675 61602650))) (n (n (quad 61901350 62200775 62500925 62801800) (quad 63103400 63405725 63708775 64012550)) (n (quad 64317050 64622275 64928225 65234900) (quad 65542300 65850425 66159275 66468850)))) (n (n (n (quad 66779150 67090175 67401925 67714400) (quad 68027600 68341525 68656175 68971550)) (n (quad 69287650 69604475 69922025 70240300) (quad 70559300 70879025 71199475 71520650))) (n (n (quad 71842550 72165175 72488525 72812600) (quad 73137400 73462925 73789175 74116150)) (n (quad 74443850 74772275 75101425 75431300) (quad 75761900 76093225 76425275 76758050))))))))
private theorem hpT_g6_1_0 : buildWUTables 52 24 = (pB_g6_1_0, pT_g6_1_0) := by decide +kernel
private def pB_g6_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1763 3566 5408) (quad 9009 12687 16440 21945)) (n (quad 27561 33285 40751 48359) (quad 56105 65580 75225 85035))) (n (n (quad 96558 108276 120183 133784) (quad 147602 161630 177330 193266)) (n (quad 209430 227241 245304 263610) (quad 283535 303725 324170 346203)))) (n (n (n (quad 368511 391083 415209 439617) (quad 464295 490490 516971 543725)) (n (quad 571956 600474 629265 659491) (quad 690004 720790 752969 785435))) (n (n (quad 818174 852264 886641 921291) (quad 957250 993496 1030015 1067801)) (n (quad 1105874 1144220 1183791 1223649) (quad 1263780 1305094 1346695 1388569))))) (n (n (n (n (quad 1431584 1474886 1518461 1563135) (quad 1608096 1653330 1699621 1746199)) (n (quad 1793050 1840916 1889069 1937495) (quad 1986894 2036580 2086539 2137429))) (n (n (quad 2188606 2240056 2292395 2345021) (quad 2397920 2451666 2505699 2560005)) (n (quad 2615116 2670514 2726185 2782619) (quad 2839340 2896334 2954049 3012051)))) (n (n (n (quad 3070326 3129280 3188521 3248035) (quad 3308186 3368624 3429335 3490641)) (n (quad 3552234 3614100 3676519 3739225) (quad 3802204 3865694 3929471 3993521))) (n (n (quad 4058040 4122846 4187925 4253431) (quad 4319224 4385290 4451741 4518479)) (n (quad 4585490 4652844 4720485 4788399) (quad 4856614 4925116 4993891 5062926)))))) (n (n (n (n (n (quad 5132208 5201724 5271462 5341410) (quad 5411556 5481889 5552398 5623072)) (n (quad 5693901 5764875 5835984 5907219) (quad 5978571 6050031 6121591 6193243))) (n (n (quad 6264979 6336792 6408675 6480621) (quad 6552624 6624678 6696777 6768916)) (n (quad 6841090 6913294 6985524 7057776) (quad 7130046 7202331 7274628 7346934)))) (n (n (n (quad 7419247 7491565 7563886 7636209) (quad 7708533 7780857 7853181 7925505)) (n (quad 7997829 8070153 8142477 8214801) (quad 8287125 8359449 8431773 8504097))) (n (n (quad 8576421 8648745 8721069 8793393) (quad 8865717 8938041 9010365 9082689)) (n (quad 9155013 9227337 9299661 9371985) (quad 9444309 9516633 9588957 9661281))))) (n (n (n (n (quad 9733605 9805929 9878253 9950577) (quad 10022901 10095225 10167549 10239873)) (n (quad 10312197 10384521 10456845 10529169) (quad 10601493 10673817 10746141 10818465))) (n (n (quad 10890789 10963113 11035437 11107761) (quad 11180085 11252409 11324733 11397057)) (n (quad 11469381 11541705 11614029 11686353) (quad 11758677 11831001 11903325 11975649)))) (n (n (n (quad 12047973 12120297 12192621 12264945) (quad 12337269 12409593 12481917 12554241)) (n (quad 12626565 12698889 12771213 12843537) (quad 12915861 12988185 13060509 13132833))) (n (n (quad 13205157 13277481 13349805 13422129) (quad 13494453 13566777 13639101 13711425)) (n (quad 13783749 13856073 13928397 14000721) (quad 14073045 14145369 14217693 14290017))))))) (n (n (n (n (n (n (quad 14362341 14434665 14506989 14579313) (quad 14651637 14723961 14796285 14868609)) (n (quad 14940933 15013257 15085581 15157905) (quad 15230229 15302553 15374877 15447201))) (n (n (quad 15519525 15591849 15664173 15736497) (quad 15808821 15881145 15953469 16025793)) (n (quad 16098117 16170441 16242765 16315089) (quad 16387413 16459737 16532061 16604385)))) (n (n (n (quad 16676709 16749033 16821357 16893681) (quad 16966005 17038329 17110653 17182977)) (n (quad 17255301 17327625 17399949 17472273) (quad 17544597 17616921 17689245 17761569))) (n (n (quad 17833893 17906217 17978541 18050865) (quad 18123189 18195513 18267837 18340161)) (n (quad 18412485 18484809 18557133 18629457) (quad 18701781 18774105 18846429 18918753))))) (n (n (n (n (quad 18991077 19063401 19135725 19208049) (quad 19280373 19352697 19425021 19497345)) (n (quad 19569669 19641993 19714317 19786641) (quad 19858965 19931289 20003613 20075937))) (n (n (quad 20148261 20220585 20292909 20365233) (quad 20437557 20509881 20582205 20654529)) (n (quad 20726853 20799177 20871501 20943825) (quad 21016149 21088473 21160797 21233121)))) (n (n (n (quad 21305445 21377769 21450093 21522417) (quad 21594741 21667065 21739389 21811713)) (n (quad 21884037 21956361 22028685 22101009) (quad 22173333 22245657 22317981 22390305))) (n (n (quad 22462629 22534953 22607277 22679601) (quad 22751925 22824249 22896573 22968897)) (n (quad 23041221 23113545 23185869 23258193) (quad 23330517 23402841 23475165 23547489)))))) (n (n (n (n (n (quad 23619813 23692137 23764461 23836785) (quad 23909109 23981433 24053757 24126081)) (n (quad 24198405 24270729 24343053 24415377) (quad 24487701 24560025 24632349 24704673))) (n (n (quad 24776997 24849321 24921645 24993969) (quad 25066293 25138617 25210941 25283265)) (n (quad 25355589 25427913 25500237 25572561) (quad 25644885 25717209 25789533 25861857)))) (n (n (n (quad 25934181 26006505 26078829 26151153) (quad 26223477 26295801 26368125 26440449)) (n (quad 26512773 26585097 26657421 26729745) (quad 26802069 26874393 26946717 27019041))) (n (n (quad 27091365 27163689 27236013 27308337) (quad 27380661 27452985 27525309 27597633)) (n (quad 27669957 27742281 27814605 27886929) (quad 27959253 28031577 28103901 28176225))))) (n (n (n (n (quad 28248549 28320873 28393197 28465521) (quad 28537845 28610169 28682493 28754817)) (n (quad 28827141 28899465 28971789 29044113) (quad 29116437 29188761 29261085 29333409))) (n (n (quad 29405733 29478057 29550381 29622705) (quad 29695029 29767353 29839677 29912001)) (n (quad 29984325 30056649 30128973 30201297) (quad 30273621 30345945 30418269 30490593)))) (n (n (n (quad 30562917 30635241 30707565 30779889) (quad 30852213 30924537 30996861 31069185)) (n (quad 31141509 31213833 31286157 31358481) (quad 31430805 31503129 31575453 31647777))) (n (n (quad 31720101 31792425 31864749 31937073) (quad 32009397 32081721 32154045 32226369)) (n (quad 32298693 32371017 32443341 32515665) (quad 32587989 32660313 32732637 32804961))))))))
private def pT_g6_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64736 70490 76615 83125))) (n (n (quad 90034 97356 105105 113295) (quad 121940 131054 140651 150745)) (n (quad 161350 172480 184149 196371) (quad 209160 222530 236495 251069))))) (n (n (n (n (quad 266266 282100 298585 315735) (quad 333564 352086 371315 391265)) (n (quad 411950 433384 455581 478555) (quad 502320 526890 552279 578501))) (n (n (quad 605570 633500 662305 691999) (quad 722596 754110 786555 819945)) (n (quad 854294 889616 925925 963235) (quad 1001560 1040914 1081311 1122765)))) (n (n (n (quad 1165290 1208900 1253609 1299431) (quad 1346380 1394470 1443715 1494129)) (n (quad 1545726 1598520 1652525 1707755) (quad 1764224 1821946 1880935 1941205))) (n (n (quad 2002770 2065644 2129841 2195375) (quad 2262260 2330510 2400139 2471161)) (n (quad 2543590 2617440 2692725 2769459) (quad 2847656 2927330 3008495 3091164)))))) (n (n (n (n (n (quad 3175350 3261066 3348324 3437136) (quad 3527514 3619469 3713012 3808154)) (n (quad 3904905 4003275 4103274 4204911) (quad 4308195 4413135 4519739 4628015))) (n (n (quad 4737971 4849614 4962951 5077989) (quad 5194734 5313192 5433369 5555270)) (n (quad 5678900 5804264 5931366 6060210) (quad 6190800 6323139 6457230 6593076)))) (n (n (n (quad 6730679 6870041 7011164 7154049) (quad 7298697 7445109 7593285 7743225)) (n (quad 7894929 8048397 8203629 8360625) (quad 8519385 8679909 8842197 9006249))) (n (n (quad 9172065 9339645 9508989 9680097) (quad 9852969 10027605 10204005 10382169)) (n (quad 10562097 10743789 10927245 11112465) (quad 11299449 11488197 11678709 11870985))))) (n (n (n (n (quad 12065025 12260829 12458397 12657729) (quad 12858825 13061685 13266309 13472697)) (n (quad 13680849 13890765 14102445 14315889) (quad 14531097 14748069 14966805 15187305))) (n (n (quad 15409569 15633597 15859389 16086945) (quad 16316265 16547349 16780197 17014809)) (n (quad 17251185 17489325 17729229 17970897) (quad 18214329 18459525 18706485 18955209)))) (n (n (n (quad 19205697 19457949 19711965 19967745) (quad 20225289 20484597 20745669 21008505)) (n (quad 21273105 21539469 21807597 22077489) (quad 22349145 22622565 22897749 23174697))) (n (n (quad 23453409 23733885 24016125 24300129) (quad 24585897 24873429 25162725 25453785)) (n (quad 25746609 26041197 26337549 26635665) (quad 26935545 27237189 27540597 27845769))))))) (n (n (n (n (n (n (quad 28152705 28461405 28771869 29084097) (quad 29398089 29713845 30031365 30350649)) (n (quad 30671697 30994509 31319085 31645425) (quad 31973529 32303397 32635029 32968425))) (n (n (quad 33303585 33640509 33979197 34319649) (quad 34661865 35005845 35351589 35699097)) (n (quad 36048369 36399405 36752205 37106769) (quad 37463097 37821189 38181045 38542665)))) (n (n (n (quad 38906049 39271197 39638109 40006785) (quad 40377225 40749429 41123397 41499129)) (n (quad 41876625 42255885 42636909 43019697) (quad 43404249 43790565 44178645 44568489))) (n (n (quad 44960097 45353469 45748605 46145505) (quad 46544169 46944597 47346789 47750745)) (n (quad 48156465 48563949 48973197 49384209) (quad 49796985 50211525 50627829 51045897))))) (n (n (n (n (quad 51465729 51887325 52310685 52735809) (quad 53162697 53591349 54021765 54453945)) (n (quad 54887889 55323597 55761069 56200305) (quad 56641305 57084069 57528597 57974889))) (n (n (quad 58422945 58872765 59324349 59777697) (quad 60232809 60689685 61148325 61608729)) (n (quad 62070897 62534829 63000525 63467985) (quad 63937209 64408197 64880949 65355465)))) (n (n (n (quad 65831745 66309789 66789597 67271169) (quad 67754505 68239605 68726469 69215097)) (n (quad 69705489 70197645 70691565 71187249) (quad 71684697 72183909 72684885 73187625))) (n (n (quad 73692129 74198397 74706429 75216225) (quad 75727785 76241109 76756197 77273049)) (n (quad 77791665 78312045 78834189 79358097) (quad 79883769 80411205 80940405 81471369)))))) (n (n (n (n (n (quad 82004097 82538589 83074845 83612865) (quad 84152649 84694197 85237509 85782585)) (n (quad 86329425 86878029 87428397 87980529) (quad 88534425 89090085 89647509 90206697))) (n (n (quad 90767649 91330365 91894845 92461089) (quad 93029097 93598869 94170405 94743705)) (n (quad 95318769 95895597 96474189 97054545) (quad 97636665 98220549 98806197 99393609)))) (n (n (n (quad 99982785 100573725 101166429 101760897) (quad 102357129 102955125 103554885 104156409)) (n (quad 104759697 105364749 105971565 106580145) (quad 107190489 107802597 108416469 109032105))) (n (n (quad 109649505 110268669 110889597 111512289) (quad 112136745 112762965 113390949 114020697)) (n (quad 114652209 115285485 115920525 116557329) (quad 117195897 117836229 118478325 119122185))))) (n (n (n (n (quad 119767809 120415197 121064349 121715265) (quad 122367945 123022389 123678597 124336569)) (n (quad 124996305 125657805 126321069 126986097) (quad 127652889 128321445 128991765 129663849))) (n (n (quad 130337697 131013309 131690685 132369825) (quad 133050729 133733397 134417829 135104025)) (n (quad 135791985 136481709 137173197 137866449) (quad 138561465 139258245 139956789 140657097)))) (n (n (n (quad 141359169 142063005 142768605 143475969) (quad 144185097 144895989 145608645 146323065)) (n (quad 147039249 147757197 148476909 149198385) (quad 149921625 150646629 151373397 152101929))) (n (n (quad 152832225 153564285 154298109 155033697) (quad 155771049 156510165 157251045 157993689)) (n (quad 158738097 159484269 160232205 160981905) (quad 161733369 162486597 163241589 163998345))))))))
private theorem hpT_g6_1_10 : buildWUTables 82 42 = (pB_g6_1_10, pT_g6_1_10) := by decide +kernel
private def pB_g6_1_16 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1977 3995 6056) (quad 10088 14201 18396 24554)) (n (quad 30830 37224 45570 54068) (quad 62717 73304 84074 95025))) (n (n (quad 107897 120980 134271 149463) (quad 164891 180551 198089 215885)) (n (quad 233934 253835 274013 294462) (quad 316734 339299 362150 386792)))) (n (n (n (quad 411740 436986 463988 491306) (quad 518931 548274 577940 607919)) (n (quad 639575 671558 703857 737789) (quad 772050 806628 842795 879291))) (n (n (quad 916106 954463 993151 1032157) (quad 1072661 1113495 1154649 1197254)) (n (quad 1240191 1283447 1328110 1373104) (quad 1418419 1465094 1512102 1559430))))) (n (n (n (n (quad 1608074 1657050 1706348 1756915) (quad 1807816 1859038 1911485 1964265)) (n (quad 2017368 2071649 2126265 2181203) (quad 2237275 2293681 2350411 2408228))) (n (n (quad 2466381 2524857 2584376 2644230) (quad 2704409 2765584 2827096 2888932)) (n (quad 2951720 3014844 3078294 3142649) (quad 3207342 3272360 3338239 3404455)))) (n (n (n (quad 3470998 3538355 3606051 3674073) (quad 3742865 3811995 3881453 3951634)) (n (quad 4022155 4093003 4164530 4236396) (quad 4308591 4381418 4454586 4528082))) (n (n (quad 4602166 4676590 4751344 4826639) (quad 4902276 4978242 5054705 5131509)) (n (quad 5208644 5286229 5364157 5442415) (quad 5521079 5600085 5679423 5759120)))))) (n (n (n (n (n (quad 5839161 5919533 6000220 6081251) (quad 6162569 6244202 6326136 6408357)) (n (quad 6490851 6573605 6656606 6739841) (quad 6823298 6906965 6990830 7074882))) (n (n (quad 7159110 7243503 7328051 7412744) (quad 7497572 7582526 7667597 7752776)) (n (quad 7838055 7923426 8008881 8094413) (quad 8180015 8265680 8351402 8437175)))) (n (n (n (quad 8522993 8608851 8694744 8780667) (quad 8866616 8952587 9038576 9124580)) (n (quad 9210596 9296621 9382653 9468690) (quad 9554730 9640772 9726815 9812858))) (n (n (quad 9898901 9984944 10070987 10157030) (quad 10243073 10329116 10415159 10501202)) (n (quad 10587245 10673288 10759331 10845374) (quad 10931417 11017460 11103503 11189546))))) (n (n (n (n (quad 11275589 11361632 11447675 11533718) (quad 11619761 11705804 11791847 11877890)) (n (quad 11963933 12049976 12136019 12222062) (quad 12308105 12394148 12480191 12566234))) (n (n (quad 12652277 12738320 12824363 12910406) (quad 12996449 13082492 13168535 13254578)) (n (quad 13340621 13426664 13512707 13598750) (quad 13684793 13770836 13856879 13942922)))) (n (n (n (quad 14028965 14115008 14201051 14287094) (quad 14373137 14459180 14545223 14631266)) (n (quad 14717309 14803352 14889395 14975438) (quad 15061481 15147524 15233567 15319610))) (n (n (quad 15405653 15491696 15577739 15663782) (quad 15749825 15835868 15921911 16007954)) (n (quad 16093997 16180040 16266083 16352126) (quad 16438169 16524212 16610255 16696298))))))) (n (n (n (n (n (n (quad 16782341 16868384 16954427 17040470) (quad 17126513 17212556 17298599 17384642)) (n (quad 17470685 17556728 17642771 17728814) (quad 17814857 17900900 17986943 18072986))) (n (n (quad 18159029 18245072 18331115 18417158) (quad 18503201 18589244 18675287 18761330)) (n (quad 18847373 18933416 19019459 19105502) (quad 19191545 19277588 19363631 19449674)))) (n (n (n (quad 19535717 19621760 19707803 19793846) (quad 19879889 19965932 20051975 20138018)) (n (quad 20224061 20310104 20396147 20482190) (quad 20568233 20654276 20740319 20826362))) (n (n (quad 20912405 20998448 21084491 21170534) (quad 21256577 21342620 21428663 21514706)) (n (quad 21600749 21686792 21772835 21858878) (quad 21944921 22030964 22117007 22203050))))) (n (n (n (n (quad 22289093 22375136 22461179 22547222) (quad 22633265 22719308 22805351 22891394)) (n (quad 22977437 23063480 23149523 23235566) (quad 23321609 23407652 23493695 23579738))) (n (n (quad 23665781 23751824 23837867 23923910) (quad 24009953 24095996 24182039 24268082)) (n (quad 24354125 24440168 24526211 24612254) (quad 24698297 24784340 24870383 24956426)))) (n (n (n (quad 25042469 25128512 25214555 25300598) (quad 25386641 25472684 25558727 25644770)) (n (quad 25730813 25816856 25902899 25988942) (quad 26074985 26161028 26247071 26333114))) (n (n (quad 26419157 26505200 26591243 26677286) (quad 26763329 26849372 26935415 27021458)) (n (quad 27107501 27193544 27279587 27365630) (quad 27451673 27537716 27623759 27709802)))))) (n (n (n (n (n (quad 27795845 27881888 27967931 28053974) (quad 28140017 28226060 28312103 28398146)) (n (quad 28484189 28570232 28656275 28742318) (quad 28828361 28914404 29000447 29086490))) (n (n (quad 29172533 29258576 29344619 29430662) (quad 29516705 29602748 29688791 29774834)) (n (quad 29860877 29946920 30032963 30119006) (quad 30205049 30291092 30377135 30463178)))) (n (n (n (quad 30549221 30635264 30721307 30807350) (quad 30893393 30979436 31065479 31151522)) (n (quad 31237565 31323608 31409651 31495694) (quad 31581737 31667780 31753823 31839866))) (n (n (quad 31925909 32011952 32097995 32184038) (quad 32270081 32356124 32442167 32528210)) (n (quad 32614253 32700296 32786339 32872382) (quad 32958425 33044468 33130511 33216554))))) (n (n (n (n (quad 33302597 33388640 33474683 33560726) (quad 33646769 33732812 33818855 33904898)) (n (quad 33990941 34076984 34163027 34249070) (quad 34335113 34421156 34507199 34593242))) (n (n (quad 34679285 34765328 34851371 34937414) (quad 35023457 35109500 35195543 35281586)) (n (quad 35367629 35453672 35539715 35625758) (quad 35711801 35797844 35883887 35969930)))) (n (n (n (quad 36055973 36142016 36228059 36314102) (quad 36400145 36486188 36572231 36658274)) (n (quad 36744317 36830360 36916403 37002446) (quad 37088489 37174532 37260575 37346618))) (n (n (quad 37432661 37518704 37604747 37690790) (quad 37776833 37862876 37948919 38034962)) (n (quad 38121005 38207048 38293091 38379134) (quad 38465177 38551220 38637263 38723306))))))))
private def pT_g6_1_16 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113405) (quad 122088 131249 140901 151061)) (n (quad 161742 172960 184729 197065) (quad 209981 223494 237617 252366))))) (n (n (n (n (quad 267755 283800 300514 317914) (quad 336013 354827 374370 394658)) (n (quad 415704 437525 460134 483547) (quad 507778 532843 558755 585531))) (n (n (quad 613184 641730 671183 701559) (quad 732871 765136 798367 832580)) (n (quad 867789 904010 941256 979544) (quad 1018887 1059301 1100800 1143400)))) (n (n (n (quad 1187114 1231959 1277948 1325097) (quad 1373420 1422933 1473649 1525585)) (n (quad 1578754 1633172 1688853 1745813) (quad 1804065 1863626 1924509 1986730))) (n (n (quad 2050303 2115244 2181566 2249286) (quad 2318417 2388975 2460974 2534430)) (n (quad 2609356 2685769 2763682 2843111) (quad 2924070 3006575 3090639 3176279)))))) (n (n (n (n (n (quad 3263508 3352342 3442795 3534882) (quad 3628617 3724015 3821090 3919856)) (n (quad 4020327 4122516 4226436 4332100) (quad 4439520 4548708 4659676 4772435))) (n (n (quad 4886996 5003370 5121567 5241597) (quad 5363470 5487195 5612781 5740237)) (n (quad 5869571 6000791 6133905 6268920) (quad 6405843 6544681 6685440 6828126)))) (n (n (n (quad 6972745 7119302 7267802 7418250) (quad 7570650 7725006 7881322 8039601)) (n (quad 8199846 8362060 8526245 8692403) (quad 8860536 9030645 9202731 9376795))) (n (n (quad 9552837 9730857 9910855 10092831) (quad 10276785 10462717 10650627 10840515)) (n (quad 11032381 11226225 11422047 11619847) (quad 11819625 12021381 12225115 12430827))))) (n (n (n (n (quad 12638517 12848185 13059831 13273455) (quad 13489057 13706637 13926195 14147731)) (n (quad 14371245 14596737 14824207 15053655) (quad 15285081 15518485 15753867 15991227))) (n (n (quad 16230565 16471881 16715175 16960447) (quad 17207697 17456925 17708131 17961315)) (n (quad 18216477 18473617 18732735 18993831) (quad 19256905 19521957 19788987 20057995)))) (n (n (n (quad 20328981 20601945 20876887 21153807) (quad 21432705 21713581 21996435 22281267)) (n (quad 22568077 22856865 23147631 23440375) (quad 23735097 24031797 24330475 24631131))) (n (n (quad 24933765 25238377 25544967 25853535) (quad 26164081 26476605 26791107 27107587)) (n (quad 27426045 27746481 28068895 28393287) (quad 28719657 29048005 29378331 29710635))))))) (n (n (n (n (n (n (quad 30044917 30381177 30719415 31059631) (quad 31401825 31745997 32092147 32440275)) (n (quad 32790381 33142465 33496527 33852567) (quad 34210585 34570581 34932555 35296507))) (n (n (quad 35662437 36030345 36400231 36772095) (quad 37145937 37521757 37899555 38279331)) (n (quad 38661085 39044817 39430527 39818215) (quad 40207881 40599525 40993147 41388747)))) (n (n (n (quad 41786325 42185881 42587415 42990927) (quad 43396417 43803885 44213331 44624755)) (n (quad 45038157 45453537 45870895 46290231) (quad 46711545 47134837 47560107 47987355))) (n (n (quad 48416581 48847785 49280967 49716127) (quad 50153265 50592381 51033475 51476547)) (n (quad 51921597 52368625 52817631 53268615) (quad 53721577 54176517 54633435 55092331))))) (n (n (n (n (quad 55553205 56016057 56480887 56947695) (quad 57416481 57887245 58359987 58834707)) (n (quad 59311405 59790081 60270735 60753367) (quad 61237977 61724565 62213131 62703675))) (n (n (quad 63196197 63690697 64187175 64685631) (quad 65186065 65688477 66192867 66699235)) (n (quad 67207581 67717905 68230207 68744487) (quad 69260745 69778981 70299195 70821387)))) (n (n (n (quad 71345557 71871705 72399831 72929935) (quad 73462017 73996077 74532115 75070131)) (n (quad 75610125 76152097 76696047 77241975) (quad 77789881 78339765 78891627 79445467))) (n (n (quad 80001285 80559081 81118855 81680607) (quad 82244337 82810045 83377731 83947395)) (n (quad 84519037 85092657 85668255 86245831) (quad 86825385 87406917 87990427 88575915)))))) (n (n (n (n (n (quad 89163381 89752825 90344247 90937647) (quad 91533025 92130381 92729715 93331027)) (n (quad 93934317 94539585 95146831 95756055) (quad 96367257 96980437 97595595 98212731))) (n (n (quad 98831845 99452937 100076007 100701055) (quad 101328081 101957085 102588067 103221027)) (n (quad 103855965 104492881 105131775 105772647) (quad 106415497 107060325 107707131 108355915)))) (n (n (n (quad 109006677 109659417 110314135 110970831) (quad 111629505 112290157 112952787 113617395)) (n (quad 114283981 114952545 115623087 116295607) (quad 116970105 117646581 118325035 119005467))) (n (n (quad 119687877 120372265 121058631 121746975) (quad 122437297 123129597 123823875 124520131)) (n (quad 125218365 125918577 126620767 127324935) (quad 128031081 128739205 129449307 130161387))))) (n (n (n (n (quad 130875445 131591481 132309495 133029487) (quad 133751457 134475405 135201331 135929235)) (n (quad 136659117 137390977 138124815 138860631) (quad 139598425 140338197 141079947 141823675))) (n (n (quad 142569381 143317065 144066727 144818367) (quad 145571985 146327581 147085155 147844707)) (n (quad 148606237 149369745 150135231 150902695) (quad 151672137 152443557 153216955 153992331)))) (n (n (n (quad 154769685 155549017 156330327 157113615) (quad 157898881 158686125 159475347 160266547)) (n (quad 161059725 161854881 162652015 163451127) (quad 164252217 165055285 165860331 166667355))) (n (n (quad 167476357 168287337 169100295 169915231) (quad 170732145 171551037 172371907 173194755)) (n (quad 174019581 174846385 175675167 176505927) (quad 177338665 178173381 179010075 179848747))))))))
private theorem hpT_g6_1_16 : buildWUTables 87 42 = (pB_g6_1_16, pT_g6_1_16) := by decide +kernel
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_1_0, pT_g6_1_0)
  | 10 => (pB_g6_1_10, pT_g6_1_10)
  | 16 => (pB_g6_1_16, pT_g6_1_16)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_10 : statsWU 279 82 42 = (421596, 67196199, 22460333, 12778662519) := by decide +kernel
private def ivs_g6_1_5 : List AQInterval := [⟨10, 246, 6, 647549, 1362603, 35870396762, 34411860237, 0⟩, ⟨10, 249, 5, 1362604, 1978455, 31010305890, 29792115138, 0⟩, ⟨10, 192, 0, 1978456, 3930000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon false 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_10 : statsWU 278 82 42 = (419832, 66704043, 22364188, 12641350995) := by decide +kernel
private def ivs_g6_1_6 : List AQInterval := [⟨10, 251, 6, 778620, 1503222, 12595792153, 11412158083, 0⟩, ⟨10, 253, 5, 1503223, 2129821, 5629409865, 4634579517, 0⟩, ⟨10, 193, 0, 2129822, 3930000, 297322410425, 297953626464, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon false 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_10 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := by decide +kernel
private def ivs_g6_1_7 : List AQInterval := [⟨10, 255, 6, 909691, 1552765, 0, 0, 0⟩, ⟨10, 255, 5, 1552766, 2174965, 7588730668, 6580718447, 0⟩, ⟨10, 198, 0, 2174966, 3930000, 493329821301, 493237174009, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon false 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_10 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := by decide +kernel
private def ivs_g6_1_8 : List AQInterval := [⟨10, 252, 6, 1040762, 1467361, 0, 0, 0⟩, ⟨10, 253, 5, 1467362, 2062000, 25858040847, 24442968869, 0⟩, ⟨10, 239, 3, 2062001, 2923691, 175909225014, 175166070156, 0⟩, ⟨10, 177, 0, 2923692, 3930000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon false 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_10 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := by decide +kernel
private def ivs_g6_1_9 : List AQInterval := [⟨10, 247, 5, 1171833, 1729648, 73996256110, 70957631325, 0⟩, ⟨10, 261, 5, 1729649, 2335305, 0, 0, 0⟩, ⟨10, 228, 2, 2335306, 3815639, 277436497969, 276856966134, 0⟩, ⟨10, 174, 0, 3815640, 3930000, 0, 0, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon false 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_10 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := by decide +kernel
private def ivs_g6_1_10 : List AQInterval := [⟨10, 254, 5, 1302904, 1972902, 53589472792, 51714073986, 0⟩, ⟨10, 251, 4, 1972903, 2587202, 68890277150, 67369239552, 0⟩, ⟨10, 227, 2, 2587203, 3930000, 217234578488, 216833592403, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon false 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_10 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := by decide +kernel
private def ivs_g6_1_11 : List AQInterval := [⟨10, 259, 5, 1433975, 2154790, 31448910018, 30122725612, 0⟩, ⟨10, 257, 4, 2154791, 2862066, 54287209761, 52969352463, 0⟩, ⟨10, 197, 0, 2862067, 3930000, 487051893243, 486971936071, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon false 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_11_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_10 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := by decide +kernel
private def ivs_g6_1_12 : List AQInterval := [⟨10, 264, 5, 1565046, 2308355, 14986177590, 13984243675, 0⟩, ⟨10, 261, 4, 2308356, 3060760, 30716390252, 29471304047, 0⟩, ⟨10, 196, 0, 3060761, 3930000, 460643101851, 460585374414, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon false 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_12_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_10 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := by decide +kernel
private def ivs_g6_1_13 : List AQInterval := [⟨10, 269, 5, 1696117, 2433562, 2374757288, 1380701279, 0⟩, ⟨10, 265, 4, 2433563, 3203037, 30504613189, 29520965143, 0⟩, ⟨10, 197, 0, 3203038, 3930000, 474756561182, 474677606557, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon false 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_13_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_10 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := by decide +kernel
private def ivs_g6_1_14 : List AQInterval := [⟨10, 269, 5, 1827188, 2387516, 0, 0, 0⟩, ⟨10, 263, 4, 2387517, 3110929, 27422428087, 26478248486, 0⟩, ⟨10, 234, 2, 3110930, 3930000, 219734993545, 218956991264, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon false 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_14_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_10 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) := by decide +kernel
private def ivs_g6_1_15 : List AQInterval := [⟨10, 267, 5, 1958259, 2278134, 0, 0, 0⟩, ⟨10, 260, 4, 2278135, 2918691, 47693526078, 46511654060, 0⟩, ⟨10, 254, 3, 2918692, 3735869, 105790813573, 104881875635, 0⟩, ⟨10, 191, 0, 3735870, 3930000, 120429633110, 121174717351, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon false 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_15_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_10 : statsWU 268 82 42 = (402192, 61879503, 21402738, 11321693775) := by decide +kernel
private def ivs_g6_1_16 : List AQInterval := [⟨10, 270, 5, 2089330, 2214338, 0, 0, 0⟩, ⟨10, 258, 4, 2214339, 2760751, 63933397632, 62098380305, 0⟩, ⟨10, 273, 4, 2760752, 3523969, 0, 0, 0⟩, ⟨10, 235, 2, 3523970, 3930000, 172647304624, 172276141738, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon false 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_16_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_10 : statsWU 267 82 42 = (400428, 61406751, 21306593, 11194996239) := by decide +kernel
private def ivs_g6_1_17 : List AQInterval := [⟨10, 260, 4, 2220401, 2785713, 71012843481, 68970074282, 0⟩, ⟨10, 274, 4, 2785714, 3541418, 0, 0, 0⟩, ⟨10, 238, 2, 3541419, 3930000, 196043789211, 195461834002, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon false 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_17_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_10 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := by decide +kernel
private def ivs_g6_1_18 : List AQInterval := [⟨10, 266, 4, 2351472, 3052788, 53435611396, 52036582672, 0⟩, ⟨10, 280, 4, 3052789, 3720640, 0, 0, 0⟩, ⟨10, 239, 2, 3720641, 3930000, 171461401132, 170897623413, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon false 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_18_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_10 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := by decide +kernel
private def ivs_g6_1_19 : List AQInterval := [⟨10, 271, 4, 2482543, 3259738, 38467905103, 37424655899, 0⟩, ⟨10, 257, 3, 3259739, 3930000, 40474168751, 39790194783, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon false 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_10 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := by decide +kernel
private def ivs_g6_1_20 : List AQInterval := [⟨10, 275, 4, 2613614, 3431750, 21717299028, 20726905291, 0⟩, ⟨10, 257, 3, 3431751, 3930000, 8815975366, 8281029664, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon false 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_10 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := by decide +kernel
private def ivs_g6_1_21 : List AQInterval := [⟨10, 278, 4, 2744685, 3574612, 2526648881, 1718412892, 0⟩, ⟨10, 258, 3, 3574613, 3930000, 0, 0, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon false 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_21_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_10 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := by decide +kernel
private def ivs_g6_1_22 : List AQInterval := [⟨10, 283, 4, 2875756, 3662576, 4198421723, 3389637617, 0⟩, ⟨10, 258, 3, 3662577, 3930000, 43032277, 0, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon false 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_10 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := by decide +kernel
private def ivs_g6_1_23 : List AQInterval := [⟨10, 284, 4, 3006827, 3640741, 0, 0, 0⟩, ⟨10, 259, 3, 3640742, 3930000, 0, 0, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon false 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_10 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) := by decide +kernel
private def ivs_g6_1_24 : List AQInterval := [⟨10, 281, 4, 3137898, 3517823, 0, 0, 0⟩, ⟨10, 259, 3, 3517824, 3930000, 24755712260, 24133743118, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon false 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_16 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) := by decide +kernel
private def ivs_g6_1_25 : List AQInterval := [⟨16, 297, 4, 3268969, 3930000, 0, 0, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 16)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (459885, 72910069, 25930118, 13706453089)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon false 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_16.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_16.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_0 : statsWU 154 52 24 = (93525, 8373025, 3130100, 884985025) := by decide +kernel
private def ivs_g6_1_26 : List AQInterval := [⟨0, 169, 2, 3400040, 3930000, 17996856486, 17857017387, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (93525, 8373025, 3130100, 884985025)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon false 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_0 : statsWU 153 52 24 = (92800, 8261375, 3105150, 867790925) := by decide +kernel
private def ivs_g6_1_27 : List AQInterval := [⟨0, 168, 2, 3531111, 3930000, 146973258, 46207985, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92800, 8261375, 3105150, 867790925)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon false 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_0.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_10 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) := by decide +kernel
private def ivs_g6_1_28 : List AQInterval := [⟨10, 262, 3, 3662182, 3930000, 38824908277, 38042872045, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 10)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon false 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_10.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_10.symm)
    (by decide +kernel)

theorem groupLo_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact ⟨ivs_g6_1_5, hpr_g6_1_5⟩
  | 6 => exact ⟨ivs_g6_1_6, hpr_g6_1_6⟩
  | 7 => exact ⟨ivs_g6_1_7, hpr_g6_1_7⟩
  | 8 => exact ⟨ivs_g6_1_8, hpr_g6_1_8⟩
  | 9 => exact ⟨ivs_g6_1_9, hpr_g6_1_9⟩
  | 10 => exact ⟨ivs_g6_1_10, hpr_g6_1_10⟩
  | 11 => exact ⟨ivs_g6_1_11, hpr_g6_1_11⟩
  | 12 => exact ⟨ivs_g6_1_12, hpr_g6_1_12⟩
  | 13 => exact ⟨ivs_g6_1_13, hpr_g6_1_13⟩
  | 14 => exact ⟨ivs_g6_1_14, hpr_g6_1_14⟩
  | 15 => exact ⟨ivs_g6_1_15, hpr_g6_1_15⟩
  | 16 => exact ⟨ivs_g6_1_16, hpr_g6_1_16⟩
  | 17 => exact ⟨ivs_g6_1_17, hpr_g6_1_17⟩
  | 18 => exact ⟨ivs_g6_1_18, hpr_g6_1_18⟩
  | 19 => exact ⟨ivs_g6_1_19, hpr_g6_1_19⟩
  | 20 => exact ⟨ivs_g6_1_20, hpr_g6_1_20⟩
  | 21 => exact ⟨ivs_g6_1_21, hpr_g6_1_21⟩
  | 22 => exact ⟨ivs_g6_1_22, hpr_g6_1_22⟩
  | 23 => exact ⟨ivs_g6_1_23, hpr_g6_1_23⟩
  | 24 => exact ⟨ivs_g6_1_24, hpr_g6_1_24⟩
  | 25 => exact ⟨ivs_g6_1_25, hpr_g6_1_25⟩
  | 26 => exact ⟨ivs_g6_1_26, hpr_g6_1_26⟩
  | 27 => exact ⟨ivs_g6_1_27, hpr_g6_1_27⟩
  | 28 => exact ⟨ivs_g6_1_28, hpr_g6_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
