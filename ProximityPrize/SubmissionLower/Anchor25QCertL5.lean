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

private def pB_g5_2_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1805 3650 5535) (quad 9221 12984 16824 22458)) (n (quad 28203 34059 41699 49481) (quad 57405 67100 76965 87000))) (n (n (quad 98790 110775 122955 136871) (quad 151004 165354 181418 197718)) (n (quad 214254 232479 250956 269685) (quad 290075 310730 331650 354200)))) (n (n (n (quad 377025 400125 424821 449799) (quad 475059 501878 528983 556374)) (n (quad 585284 614481 643965 674926) (quad 706173 737708 770677 803932))) (n (n (quad 837475 872410 907630 943139) (quad 979997 1017140 1054572 1093311)) (n (quad 1132334 1171647 1212224 1253085) (quad 1294236 1336609 1379265 1422212))))) (n (n (n (n (quad 1466338 1510747 1555447 1601284) (quad 1647403 1693814 1741319 1789106)) (n (quad 1837185 1886316 1935728 1985433) (quad 2036147 2087142 2138430 2190685))) (n (n (quad 2243220 2296049 2349802 2403835) (quad 2458162 2513371 2568859 2624642)) (n (quad 2681264 2738165 2795361 2853354) (quad 2911625 2970192 3029513 3089112)))) (n (n (n (quad 3149007 3209614 3270498 3331679) (quad 3393529 3455656 3518080 3581131)) (n (quad 3644458 3708083 3772292 3836777) (quad 3901560 3966885 4032485 4098384))) (n (n (quad 4164782 4231455 4298427 4365856) (quad 4433559 4501562 4569979 4638670)) (n (quad 4707661 4777024 4846660 4916597) (quad 4986863 5057402 5128242 5199369)))))) (n (n (n (n (n (quad 5270769 5342429 5414336 5486477) (quad 5558840 5631413 5704184 5777142)) (n (quad 5850276 5923575 5997029 6070628) (quad 6144362 6218222 6292199 6366284))) (n (n (quad 6440469 6514746 6589107 6663545) (quad 6738053 6812624 6887252 6961931)) (n (quad 7036655 7111419 7186218 7261047) (quad 7335902 7410779 7485674 7560584)))) (n (n (n (quad 7635506 7710437 7785375 7860318) (quad 7935264 8010212 8085161 8160110)) (n (quad 8235059 8310008 8384957 8459906) (quad 8534855 8609804 8684753 8759702))) (n (n (quad 8834651 8909600 8984549 9059498) (quad 9134447 9209396 9284345 9359294)) (n (quad 9434243 9509192 9584141 9659090) (quad 9734039 9808988 9883937 9958886))))) (n (n (n (n (quad 10033835 10108784 10183733 10258682) (quad 10333631 10408580 10483529 10558478)) (n (quad 10633427 10708376 10783325 10858274) (quad 10933223 11008172 11083121 11158070))) (n (n (quad 11233019 11307968 11382917 11457866) (quad 11532815 11607764 11682713 11757662)) (n (quad 11832611 11907560 11982509 12057458) (quad 12132407 12207356 12282305 12357254)))) (n (n (n (quad 12432203 12507152 12582101 12657050) (quad 12731999 12806948 12881897 12956846)) (n (quad 13031795 13106744 13181693 13256642) (quad 13331591 13406540 13481489 13556438))) (n (n (quad 13631387 13706336 13781285 13856234) (quad 13931183 14006132 14081081 14156030)) (n (quad 14230979 14305928 14380877 14455826) (quad 14530775 14605724 14680673 14755622))))))) (n (n (n (n (n (n (quad 14830571 14905520 14980469 15055418) (quad 15130367 15205316 15280265 15355214)) (n (quad 15430163 15505112 15580061 15655010) (quad 15729959 15804908 15879857 15954806))) (n (n (quad 16029755 16104704 16179653 16254602) (quad 16329551 16404500 16479449 16554398)) (n (quad 16629347 16704296 16779245 16854194) (quad 16929143 17004092 17079041 17153990)))) (n (n (n (quad 17228939 17303888 17378837 17453786) (quad 17528735 17603684 17678633 17753582)) (n (quad 17828531 17903480 17978429 18053378) (quad 18128327 18203276 18278225 18353174))) (n (n (quad 18428123 18503072 18578021 18652970) (quad 18727919 18802868 18877817 18952766)) (n (quad 19027715 19102664 19177613 19252562) (quad 19327511 19402460 19477409 19552358))))) (n (n (n (n (quad 19627307 19702256 19777205 19852154) (quad 19927103 20002052 20077001 20151950)) (n (quad 20226899 20301848 20376797 20451746) (quad 20526695 20601644 20676593 20751542))) (n (n (quad 20826491 20901440 20976389 21051338) (quad 21126287 21201236 21276185 21351134)) (n (quad 21426083 21501032 21575981 21650930) (quad 21725879 21800828 21875777 21950726)))) (n (n (n (quad 22025675 22100624 22175573 22250522) (quad 22325471 22400420 22475369 22550318)) (n (quad 22625267 22700216 22775165 22850114) (quad 22925063 23000012 23074961 23149910))) (n (n (quad 23224859 23299808 23374757 23449706) (quad 23524655 23599604 23674553 23749502)) (n (quad 23824451 23899400 23974349 24049298) (quad 24124247 24199196 24274145 24349094)))))) (n (n (n (n (n (quad 24424043 24498992 24573941 24648890) (quad 24723839 24798788 24873737 24948686)) (n (quad 25023635 25098584 25173533 25248482) (quad 25323431 25398380 25473329 25548278))) (n (n (quad 25623227 25698176 25773125 25848074) (quad 25923023 25997972 26072921 26147870)) (n (quad 26222819 26297768 26372717 26447666) (quad 26522615 26597564 26672513 26747462)))) (n (n (n (quad 26822411 26897360 26972309 27047258) (quad 27122207 27197156 27272105 27347054)) (n (quad 27422003 27496952 27571901 27646850) (quad 27721799 27796748 27871697 27946646))) (n (n (quad 28021595 28096544 28171493 28246442) (quad 28321391 28396340 28471289 28546238)) (n (quad 28621187 28696136 28771085 28846034) (quad 28920983 28995932 29070881 29145830))))) (n (n (n (n (quad 29220779 29295728 29370677 29445626) (quad 29520575 29595524 29670473 29745422)) (n (quad 29820371 29895320 29970269 30045218) (quad 30120167 30195116 30270065 30345014))) (n (n (quad 30419963 30494912 30569861 30644810) (quad 30719759 30794708 30869657 30944606)) (n (quad 31019555 31094504 31169453 31244402) (quad 31319351 31394300 31469249 31544198)))) (n (n (n (quad 31619147 31694096 31769045 31843994) (quad 31918943 31993892 32068841 32143790)) (n (quad 32218739 32293688 32368637 32443586) (quad 32518535 32593484 32668433 32743382))) (n (n (quad 32818331 32893280 32968229 33043178) (quad 33118127 33193076 33268025 33342974)) (n (quad 33417923 33492872 33567821 33642770) (quad 33717719 33792668 33867617 33942566))))))))
private def pT_g5_2_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76619 83132))) (n (n (quad 90045 97372 105128 113326) (quad 121981 131107 140718 150828)) (n (quad 161452 172603 184296 196545) (quad 209364 222767 236769 251383))))) (n (n (n (n (quad 266624 282506 299043 316249) (quad 334139 352726 372025 392050)) (n (quad 412815 434334 456622 479692) (quad 503559 528237 553740 580082))) (n (n (quad 607278 635341 664286 694127) (quad 724878 756553 789167 822733)) (n (quad 857266 892780 929289 966807) (quad 1005349 1044928 1085559 1127256)))) (n (n (n (quad 1170033 1213904 1258884 1304986) (quad 1352225 1400615 1450170 1500904)) (n (quad 1552832 1605967 1660324 1715917) (quad 1772760 1830867 1890253 1950931))) (n (n (quad 2012916 2076222 2140863 2206853) (quad 2274207 2342938 2413061 2484590)) (n (quad 2557539 2631922 2707754 2785048) (quad 2863819 2944081 3025848 3109134)))))) (n (n (n (n (n (quad 3193953 3280318 3368242 3457738) (quad 3548818 3641494 3735778 3831681)) (n (quad 3929214 4028388 4129213 4231699) (quad 4335856 4441693 4549219 4658443))) (n (n (quad 4769373 4882017 4996383 5112478) (quad 5230309 5349883 5471206 5594284)) (n (quad 5719123 5845728 5974104 6104256) (quad 6236188 6369904 6505408 6642703)))) (n (n (n (quad 6781792 6922678 7065363 7209849) (quad 7356138 7504231 7654129 7805833)) (n (quad 7959343 8114659 8271781 8430709) (quad 8591443 8753983 8918329 9084481))) (n (n (quad 9252439 9422203 9593773 9767149) (quad 9942331 10119319 10298113 10478713)) (n (quad 10661119 10845331 11031349 11219173) (quad 11408803 11600239 11793481 11988529))))) (n (n (n (n (quad 12185383 12384043 12584509 12786781) (quad 12990859 13196743 13404433 13613929)) (n (quad 13825231 14038339 14253253 14469973) (quad 14688499 14908831 15130969 15354913))) (n (n (quad 15580663 15808219 16037581 16268749) (quad 16501723 16736503 16973089 17211481)) (n (quad 17451679 17693683 17937493 18183109) (quad 18430531 18679759 18930793 19183633)))) (n (n (n (quad 19438279 19694731 19952989 20213053) (quad 20474923 20738599 21004081 21271369)) (n (quad 21540463 21811363 22084069 22358581) (quad 22634899 22913023 23192953 23474689))) (n (n (quad 23758231 24043579 24330733 24619693) (quad 24910459 25203031 25497409 25793593)) (n (quad 26091583 26391379 26692981 26996389) (quad 27301603 27608623 27917449 28228081))))))) (n (n (n (n (n (n (quad 28540519 28854763 29170813 29488669) (quad 29808331 30129799 30453073 30778153)) (n (quad 31105039 31433731 31764229 32096533) (quad 32430643 32766559 33104281 33443809))) (n (n (quad 33785143 34128283 34473229 34819981) (quad 35168539 35518903 35871073 36225049)) (n (quad 36580831 36938419 37297813 37659013) (quad 38022019 38386831 38753449 39121873)))) (n (n (n (quad 39492103 39864139 40237981 40613629) (quad 40991083 41370343 41751409 42134281)) (n (quad 42518959 42905443 43293733 43683829) (quad 44075731 44469439 44864953 45262273))) (n (n (quad 45661399 46062331 46465069 46869613) (quad 47275963 47684119 48094081 48505849)) (n (quad 48919423 49334803 49751989 50170981) (quad 50591779 51014383 51438793 51865009))))) (n (n (n (n (quad 52293031 52722859 53154493 53587933) (quad 54023179 54460231 54899089 55339753)) (n (quad 55782223 56226499 56672581 57120469) (quad 57570163 58021663 58474969 58930081))) (n (n (quad 59386999 59845723 60306253 60768589) (quad 61232731 61698679 62166433 62635993)) (n (quad 63107359 63580531 64055509 64532293) (quad 65010883 65491279 65973481 66457489)))) (n (n (n (quad 66943303 67430923 67920349 68411581) (quad 68904619 69399463 69896113 70394569)) (n (quad 70894831 71396899 71900773 72406453) (quad 72913939 73423231 73934329 74447233))) (n (n (quad 74961943 75478459 75996781 76516909) (quad 77038843 77562583 78088129 78615481)) (n (quad 79144639 79675603 80208373 80742949) (quad 81279331 81817519 82357513 82899313)))))) (n (n (n (n (n (quad 83442919 83988331 84535549 85084573) (quad 85635403 86188039 86742481 87298729)) (n (quad 87856783 88416643 88978309 89541781) (quad 90107059 90674143 91243033 91813729))) (n (n (quad 92386231 92960539 93536653 94114573) (quad 94694299 95275831 95859169 96444313)) (n (quad 97031263 97620019 98210581 98802949) (quad 99397123 99993103 100590889 101190481)))) (n (n (n (quad 101791879 102395083 103000093 103606909) (quad 104215531 104825959 105438193 106052233)) (n (quad 106668079 107285731 107905189 108526453) (quad 109149523 109774399 110401081 111029569))) (n (n (quad 111659863 112291963 112925869 113561581) (quad 114199099 114838423 115479553 116122489)) (n (quad 116767231 117413779 118062133 118712293) (quad 119364259 120018031 120673609 121330993))))) (n (n (n (n (quad 121990183 122651179 123313981 123978589) (quad 124645003 125313223 125983249 126655081)) (n (quad 127328719 128004163 128681413 129360469) (quad 130041331 130723999 131408473 132094753))) (n (n (quad 132782839 133472731 134164429 134857933) (quad 135553243 136250359 136949281 137650009)) (n (quad 138352543 139056883 139763029 140470981) (quad 141180739 141892303 142605673 143320849)))) (n (n (n (quad 144037831 144756619 145477213 146199613) (quad 146923819 147649831 148377649 149107273)) (n (quad 149838703 150571939 151306981 152043829) (quad 152782483 153522943 154265209 155009281))) (n (n (quad 155755159 156502843 157252333 158003629) (quad 158756731 159511639 160268353 161026873)) (n (quad 161787199 162549331 163313269 164079013) (quad 164846563 165615919 166387081 167160049))))))))
private theorem hpT_g5_2_10 : buildWUTables 83 41 = (pB_g5_2_10, pT_g5_2_10) := by decide +kernel
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g5_2_10, pT_g5_2_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_10 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) := by decide +kernel
private def ivs_g5_2_3 : List AQInterval := [⟨10, 243, 8, 388008, 956048, 1780896635, 240696054, 0⟩, ⟨10, 250, 7, 956049, 1385710, 2120402732, 678053638, 0⟩, ⟨10, 196, 0, 1385711, 3930000, 396929695769, 396966737316, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (434343, 69766081, 23417800, 13364821099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon false 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_10 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) := by decide +kernel
private def ivs_g5_2_4 : List AQInterval := [⟨10, 238, 7, 519079, 1006966, 67956585090, 65816249544, 0⟩, ⟨10, 252, 7, 1006967, 1413301, 0, 0, 0⟩, ⟨10, 229, 3, 1413302, 2546483, 271524271060, 270858636956, 0⟩, ⟨10, 174, 0, 2546484, 3930000, 0, 0, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (432537, 69258595, 23318169, 13222217533)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon false 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_10 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := by decide +kernel
private def ivs_g5_2_5 : List AQInterval := [⟨10, 246, 7, 650150, 1208032, 40042691448, 38329259728, 0⟩, ⟨10, 251, 6, 1208033, 1687574, 36894257716, 35028907862, 0⟩, ⟨10, 197, 0, 1687575, 3930000, 520942362607, 520868416854, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon false 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_5_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_10 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := by decide +kernel
private def ivs_g5_2_6 : List AQInterval := [⟨10, 252, 7, 781221, 1358958, 11877628543, 10013969566, 0⟩, ⟨10, 256, 6, 1358959, 1847210, 2742879844, 1556242862, 0⟩, ⟨10, 198, 0, 1847211, 3930000, 511884990758, 511789944134, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon false 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_6_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_10 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := by decide +kernel
private def ivs_g5_2_7 : List AQInterval := [⟨10, 259, 7, 912292, 1460666, 503737408, 0, 0⟩, ⟨10, 261, 6, 1460667, 1952617, 13264312033, 12033269956, 0⟩, ⟨10, 224, 2, 1952618, 3930000, 289056009862, 288595746779, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon false 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_7_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_10 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) := by decide +kernel
private def ivs_g5_2_8 : List AQInterval := [⟨10, 256, 7, 1043363, 1368996, 0, 0, 0⟩, ⟨10, 258, 6, 1368997, 1841605, 22696445318, 20364166972, 0⟩, ⟨10, 261, 5, 1841606, 2447410, 35866124346, 34006071433, 0⟩, ⟨10, 186, 0, 2447411, 3930000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon false 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_8_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_10 : statsWU 275 83 41 = (423507, 66748255, 22820014, 12524324953) := by decide +kernel
private def ivs_g5_2_9 : List AQInterval := [⟨10, 255, 6, 1174434, 1689386, 49929051424, 47022956409, 0⟩, ⟨10, 255, 5, 1689387, 2170608, 68689833941, 66602910001, 0⟩, ⟨10, 241, 3, 2170609, 3136426, 211418888499, 210560031175, 0⟩, ⟨10, 174, 0, 3136427, 3930000, 0, 0, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon false 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_9_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_10 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) := by decide +kernel
private def ivs_g5_2_10 : List AQInterval := [⟨10, 262, 6, 1305505, 1874102, 31188263680, 29443430704, 0⟩, ⟨10, 262, 5, 1874103, 2425664, 48058411092, 45889305053, 0⟩, ⟨10, 227, 2, 2425665, 3930000, 273406096660, 272976267810, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon false 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_10_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_10 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) := by decide +kernel
private def ivs_g5_2_11 : List AQInterval := [⟨10, 268, 6, 1436576, 2023636, 12620371314, 11416404235, 0⟩, ⟨10, 267, 5, 2023637, 2603662, 28403570858, 26926956719, 0⟩, ⟨10, 227, 2, 2603663, 3930000, 262021045738, 261613003222, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon false 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_11_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_10 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) := by decide +kernel
private def ivs_g5_2_12 : List AQInterval := [⟨10, 273, 6, 1567647, 2094922, 0, 0, 0⟩, ⟨10, 269, 5, 2094923, 2678254, 12155772872, 11149510301, 0⟩, ⟨10, 251, 3, 2678255, 3765913, 158351553902, 157730806137, 0⟩, ⟨10, 174, 0, 3765914, 3930000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon false 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_12_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_10 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) := by decide +kernel
private def ivs_g5_2_13 : List AQInterval := [⟨10, 268, 6, 1698718, 1963069, 0, 0, 0⟩, ⟨10, 265, 5, 1963070, 2488073, 35728391538, 34421502510, 0⟩, ⟨10, 263, 4, 2488074, 3163905, 75662472939, 74222322394, 0⟩, ⟨10, 192, 0, 3163906, 3930000, 472525898518, 472716411444, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon false 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_13_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_10 : statsWU 270 83 41 = (414477, 64283065, 22321859, 11851310023) := by decide +kernel
private def ivs_g5_2_14 : List AQInterval := [⟨10, 262, 5, 1829789, 2300185, 63680320507, 61881310353, 0⟩, ⟨10, 276, 5, 2300186, 2879186, 0, 0, 0⟩, ⟨10, 253, 3, 2879187, 3803371, 145197369347, 144432959944, 0⟩, ⟨10, 176, 0, 3803372, 3930000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (414477, 64283065, 22321859, 11851310023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon false 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_14_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_10 : statsWU 269 83 41 = (412671, 63795445, 22222228, 11719652623) := by decide +kernel
private def ivs_g5_2_15 : List AQInterval := [⟨10, 269, 5, 1960860, 2543831, 44401740176, 43084233220, 0⟩, ⟨10, 263, 4, 2543832, 3159100, 58003164607, 56963512255, 0⟩, ⟨10, 235, 2, 3159101, 3930000, 257232438419, 256161042668, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon false 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_15_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_10 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) := by decide +kernel
private def ivs_g5_2_16 : List AQInterval := [⟨10, 274, 5, 2091931, 2725313, 21930549139, 20914835375, 0⟩, ⟨10, 269, 4, 2725314, 3431475, 44383277335, 43456133509, 0⟩, ⟨10, 233, 2, 3431476, 3930000, 224921537034, 224453270438, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon false 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_16_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_10 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) := by decide +kernel
private def ivs_g5_2_17 : List AQInterval := [⟨10, 279, 5, 2223002, 2874528, 7334611959, 5775154147, 0⟩, ⟨10, 273, 4, 2874529, 3619970, 24701079282, 23790119378, 0⟩, ⟨10, 218, 1, 3619971, 3930000, 354411245228, 354097637929, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon false 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_17_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_10 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) := by decide +kernel
private def ivs_g5_2_18 : List AQInterval := [⟨10, 284, 5, 2354073, 2972166, 329688004, 0, 0⟩, ⟨10, 276, 4, 2972167, 3724079, 23777436718, 22798522828, 0⟩, ⟨10, 237, 2, 3724080, 3930000, 187145628500, 186774236879, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon false 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_18_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_10 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) := by decide +kernel
private def ivs_g5_2_19 : List AQInterval := [⟨10, 283, 5, 2485144, 2890892, 0, 0, 0⟩, ⟨10, 273, 4, 2890893, 3577381, 26521594590, 25603852106, 0⟩, ⟨10, 257, 3, 3577382, 3930000, 32330659684, 31751295143, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon false 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_19_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_10 : statsWU 264 83 41 = (403641, 61384435, 21724073, 11075894893) := by decide +kernel
private def ivs_g5_2_20 : List AQInterval := [⟨10, 282, 5, 2616215, 2759386, 0, 0, 0⟩, ⟨10, 269, 4, 2759387, 3297784, 60785893211, 59136216993, 0⟩, ⟨10, 281, 4, 3297785, 3930000, 0, 0, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (403641, 61384435, 21724073, 11075894893)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon false 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_20_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_10 : statsWU 263 83 41 = (401835, 60907651, 21624442, 10950023917) := by decide +kernel
private def ivs_g5_2_21 : List AQInterval := [⟨10, 268, 4, 2747286, 3206713, 66397955214, 64845261307, 0⟩, ⟨10, 282, 4, 3206714, 3930000, 0, 0, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (401835, 60907651, 21624442, 10950023917)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon false 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_10 : statsWU 262 83 41 = (400029, 60432673, 21524811, 10825104703) := by decide +kernel
private def ivs_g5_2_22 : List AQInterval := [⟨10, 275, 4, 2878357, 3513472, 53340043704, 51988989562, 0⟩, ⟨10, 258, 3, 3513473, 3930000, 72778246716, 71750119905, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (400029, 60432673, 21524811, 10825104703)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon false 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_10 : statsWU 261 83 41 = (398223, 59959501, 21425180, 10701133639) := by decide +kernel
private def ivs_g5_2_23 : List AQInterval := [⟨10, 280, 4, 3009428, 3727563, 38045765007, 37015819509, 0⟩, ⟨10, 259, 3, 3727564, 3930000, 38352121215, 37680998742, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon false 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_10 : statsWU 260 83 41 = (396417, 59488135, 21325549, 10578107113) := by decide +kernel
private def ivs_g5_2_24 : List AQInterval := [⟨10, 284, 4, 3140499, 3908784, 19600875437, 18783502030, 0⟩, ⟨10, 259, 3, 3908785, 3930000, 51528350802, 50767440895, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon false 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_10 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := by decide +kernel
private def ivs_g5_2_25 : List AQInterval := [⟨10, 284, 4, 3271570, 3930000, 0, 0, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon false 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_25_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_10 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) := by decide +kernel
private def ivs_g5_2_26 : List AQInterval := [⟨10, 285, 4, 3402641, 3930000, 0, 0, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon false 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_10 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) := by decide +kernel
private def ivs_g5_2_27 : List AQInterval := [⟨10, 286, 4, 3533712, 3930000, 0, 0, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon false 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_10.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_10 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) := by decide +kernel
private def ivs_g5_2_28 : List AQInterval := [⟨10, 287, 4, 3664783, 3930000, 0, 0, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 10)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon false 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_10.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_10.symm)
    (by decide +kernel)

theorem groupLo_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 5 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g5_2_3, hpr_g5_2_3⟩
  | 4 => exact ⟨ivs_g5_2_4, hpr_g5_2_4⟩
  | 5 => exact ⟨ivs_g5_2_5, hpr_g5_2_5⟩
  | 6 => exact ⟨ivs_g5_2_6, hpr_g5_2_6⟩
  | 7 => exact ⟨ivs_g5_2_7, hpr_g5_2_7⟩
  | 8 => exact ⟨ivs_g5_2_8, hpr_g5_2_8⟩
  | 9 => exact ⟨ivs_g5_2_9, hpr_g5_2_9⟩
  | 10 => exact ⟨ivs_g5_2_10, hpr_g5_2_10⟩
  | 11 => exact ⟨ivs_g5_2_11, hpr_g5_2_11⟩
  | 12 => exact ⟨ivs_g5_2_12, hpr_g5_2_12⟩
  | 13 => exact ⟨ivs_g5_2_13, hpr_g5_2_13⟩
  | 14 => exact ⟨ivs_g5_2_14, hpr_g5_2_14⟩
  | 15 => exact ⟨ivs_g5_2_15, hpr_g5_2_15⟩
  | 16 => exact ⟨ivs_g5_2_16, hpr_g5_2_16⟩
  | 17 => exact ⟨ivs_g5_2_17, hpr_g5_2_17⟩
  | 18 => exact ⟨ivs_g5_2_18, hpr_g5_2_18⟩
  | 19 => exact ⟨ivs_g5_2_19, hpr_g5_2_19⟩
  | 20 => exact ⟨ivs_g5_2_20, hpr_g5_2_20⟩
  | 21 => exact ⟨ivs_g5_2_21, hpr_g5_2_21⟩
  | 22 => exact ⟨ivs_g5_2_22, hpr_g5_2_22⟩
  | 23 => exact ⟨ivs_g5_2_23, hpr_g5_2_23⟩
  | 24 => exact ⟨ivs_g5_2_24, hpr_g5_2_24⟩
  | 25 => exact ⟨ivs_g5_2_25, hpr_g5_2_25⟩
  | 26 => exact ⟨ivs_g5_2_26, hpr_g5_2_26⟩
  | 27 => exact ⟨ivs_g5_2_27, hpr_g5_2_27⟩
  | 28 => exact ⟨ivs_g5_2_28, hpr_g5_2_28⟩
  | _ + 29 => omega

private def pB_g6_2_0 : BTree Nat := (n (n (n (n (n (n (n (quad 0 719 1460 2228) (quad 3706 5230 6801 9074)) (n (quad 11411 13815 16908 20082) (quad 23339 27270 31296 35418))) (n (n (quad 40196 45080 50070 55695) (quad 61434 67286 73749 80331)) (n (quad 87030 94314 101720 109247) (quad 117331 125541 133873 142736)))) (n (n (n (quad 151725 160840 170455 180200) (quad 190069 200412 210883 221482)) (n (quad 232523 243696 254995 266710) (quad 278555 290530 302889 315382))) (n (n (quad 328003 340982 354093 367336) (quad 380905 394610 408445 422580)) (n (quad 436849 451252 465923 480732) (quad 495673 510856 526175 541630))))) (n (n (n (n (quad 557295 573100 589039 605162) (quad 621423 637822 654373 671066)) (n (quad 687895 704850 721946 739152) (quad 756483 773930 791486 809142))) (n (n (quad 826914 844770 862726 880774) (quad 898906 917115 935394 953736)) (n (quad 972135 990585 1009080 1027615) (quad 1046185 1064785 1083411 1102059)))) (n (n (n (quad 1120725 1139406 1158099 1176801) (quad 1195510 1214224 1232941 1251660)) (n (quad 1270380 1289100 1307820 1326540) (quad 1345260 1363980 1382700 1401420))) (n (n (quad 1420140 1438860 1457580 1476300) (quad 1495020 1513740 1532460 1551180)) (n (quad 1569900 1588620 1607340 1626060) (quad 1644780 1663500 1682220 1700940)))))) (n (n (n (n (n (quad 1719660 1738380 1757100 1775820) (quad 1794540 1813260 1831980 1850700)) (n (quad 1869420 1888140 1906860 1925580) (quad 1944300 1963020 1981740 2000460))) (n (n (quad 2019180 2037900 2056620 2075340) (quad 2094060 2112780 2131500 2150220)) (n (quad 2168940 2187660 2206380 2225100) (quad 2243820 2262540 2281260 2299980)))) (n (n (n (quad 2318700 2337420 2356140 2374860) (quad 2393580 2412300 2431020 2449740)) (n (quad 2468460 2487180 2505900 2524620) (quad 2543340 2562060 2580780 2599500))) (n (n (quad 2618220 2636940 2655660 2674380) (quad 2693100 2711820 2730540 2749260)) (n (quad 2767980 2786700 2805420 2824140) (quad 2842860 2861580 2880300 2899020))))) (n (n (n (n (quad 2917740 2936460 2955180 2973900) (quad 2992620 3011340 3030060 3048780)) (n (quad 3067500 3086220 3104940 3123660) (quad 3142380 3161100 3179820 3198540))) (n (n (quad 3217260 3235980 3254700 3273420) (quad 3292140 3310860 3329580 3348300)) (n (quad 3367020 3385740 3404460 3423180) (quad 3441900 3460620 3479340 3498060)))) (n (n (n (quad 3516780 3535500 3554220 3572940) (quad 3591660 3610380 3629100 3647820)) (n (quad 3666540 3685260 3703980 3722700) (quad 3741420 3760140 3778860 3797580))) (n (n (quad 3816300 3835020 3853740 3872460) (quad 3891180 3909900 3928620 3947340)) (n (quad 3966060 3984780 4003500 4022220) (quad 4040940 4059660 4078380 4097100))))))) (n (n (n (n (n (n (quad 4115820 4134540 4153260 4171980) (quad 4190700 4209420 4228140 4246860)) (n (quad 4265580 4284300 4303020 4321740) (quad 4340460 4359180 4377900 4396620))) (n (n (quad 4415340 4434060 4452780 4471500) (quad 4490220 4508940 4527660 4546380)) (n (quad 4565100 4583820 4602540 4621260) (quad 4639980 4658700 4677420 4696140)))) (n (n (n (quad 4714860 4733580 4752300 4771020) (quad 4789740 4808460 4827180 4845900)) (n (quad 4864620 4883340 4902060 4920780) (quad 4939500 4958220 4976940 4995660))) (n (n (quad 5014380 5033100 5051820 5070540) (quad 5089260 5107980 5126700 5145420)) (n (quad 5164140 5182860 5201580 5220300) (quad 5239020 5257740 5276460 5295180))))) (n (n (n (n (quad 5313900 5332620 5351340 5370060) (quad 5388780 5407500 5426220 5444940)) (n (quad 5463660 5482380 5501100 5519820) (quad 5538540 5557260 5575980 5594700))) (n (n (quad 5613420 5632140 5650860 5669580) (quad 5688300 5707020 5725740 5744460)) (n (quad 5763180 5781900 5800620 5819340) (quad 5838060 5856780 5875500 5894220)))) (n (n (n (quad 5912940 5931660 5950380 5969100) (quad 5987820 6006540 6025260 6043980)) (n (quad 6062700 6081420 6100140 6118860) (quad 6137580 6156300 6175020 6193740))) (n (n (quad 6212460 6231180 6249900 6268620) (quad 6287340 6306060 6324780 6343500)) (n (quad 6362220 6380940 6399660 6418380) (quad 6437100 6455820 6474540 6493260)))))) (n (n (n (n (n (quad 6511980 6530700 6549420 6568140) (quad 6586860 6605580 6624300 6643020)) (n (quad 6661740 6680460 6699180 6717900) (quad 6736620 6755340 6774060 6792780))) (n (n (quad 6811500 6830220 6848940 6867660) (quad 6886380 6905100 6923820 6942540)) (n (quad 6961260 6979980 6998700 7017420) (quad 7036140 7054860 7073580 7092300)))) (n (n (n (quad 7111020 7129740 7148460 7167180) (quad 7185900 7204620 7223340 7242060)) (n (quad 7260780 7279500 7298220 7316940) (quad 7335660 7354380 7373100 7391820))) (n (n (quad 7410540 7429260 7447980 7466700) (quad 7485420 7504140 7522860 7541580)) (n (quad 7560300 7579020 7597740 7616460) (quad 7635180 7653900 7672620 7691340))))) (n (n (n (n (quad 7710060 7728780 7747500 7766220) (quad 7784940 7803660 7822380 7841100)) (n (quad 7859820 7878540 7897260 7915980) (quad 7934700 7953420 7972140 7990860))) (n (n (quad 8009580 8028300 8047020 8065740) (quad 8084460 8103180 8121900 8140620)) (n (quad 8159340 8178060 8196780 8215500) (quad 8234220 8252940 8271660 8290380)))) (n (n (n (quad 8309100 8327820 8346540 8365260) (quad 8383980 8402700 8421420 8440140)) (n (quad 8458860 8477580 8496300 8515020) (quad 8533740 8552460 8571180 8589900))) (n (n (quad 8608620 8627340 8646060 8664780) (quad 8683500 8702220 8720940 8739660)) (n (quad 8758380 8777100 8795820 8814540) (quad 8833260 8851980 8870700 8889420))))))))
private def pT_g6_2_0 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11919 13555 15350 17311)))) (n (n (n (quad 19449 21770 24286 27003) (quad 29933 33082 36462 40079)) (n (quad 43945 48066 52454 57115) (quad 62061 67298 72838 78687))) (n (n (quad 84857 91354 98190 105371) (quad 112909 120810 129086 137743)) (n (quad 146793 156242 166102 176379) (quad 187085 198226 209814 221855))))) (n (n (n (n (quad 234361 247338 260798 274747) (quad 289197 304154 319630 335631)) (n (quad 352169 369250 386885 405081) (quad 423848 443193 463126 483654))) (n (n (quad 504786 526530 548894 571886) (quad 595514 619785 644706 670284)) (n (quad 696525 723435 751020 779285) (quad 808235 837875 868209 899241)))) (n (n (n (quad 930975 963414 996561 1030419) (quad 1064990 1100276 1136279 1173000)) (n (quad 1210440 1248600 1287480 1327080) (quad 1367400 1408440 1450200 1492680))) (n (n (quad 1535880 1579800 1624440 1669800) (quad 1715880 1762680 1810200 1858440)) (n (quad 1907400 1957080 2007480 2058600) (quad 2110440 2163000 2216280 2270280)))))) (n (n (n (n (n (quad 2325000 2380440 2436600 2493480) (quad 2551080 2609400 2668440 2728200)) (n (quad 2788680 2849880 2911800 2974440) (quad 3037800 3101880 3166680 3232200))) (n (n (quad 3298440 3365400 3433080 3501480) (quad 3570600 3640440 3711000 3782280)) (n (quad 3854280 3927000 4000440 4074600) (quad 4149480 4225080 4301400 4378440)))) (n (n (n (quad 4456200 4534680 4613880 4693800) (quad 4774440 4855800 4937880 5020680)) (n (quad 5104200 5188440 5273400 5359080) (quad 5445480 5532600 5620440 5709000))) (n (n (quad 5798280 5888280 5979000 6070440) (quad 6162600 6255480 6349080 6443400)) (n (quad 6538440 6634200 6730680 6827880) (quad 6925800 7024440 7123800 7223880))))) (n (n (n (n (quad 7324680 7426200 7528440 7631400) (quad 7735080 7839480 7944600 8050440)) (n (quad 8157000 8264280 8372280 8481000) (quad 8590440 8700600 8811480 8923080))) (n (n (quad 9035400 9148440 9262200 9376680) (quad 9491880 9607800 9724440 9841800)) (n (quad 9959880 10078680 10198200 10318440) (quad 10439400 10561080 10683480 10806600)))) (n (n (n (quad 10930440 11055000 11180280 11306280) (quad 11433000 11560440 11688600 11817480)) (n (quad 11947080 12077400 12208440 12340200) (quad 12472680 12605880 12739800 12874440))) (n (n (quad 13009800 13145880 13282680 13420200) (quad 13558440 13697400 13837080 13977480)) (n (quad 14118600 14260440 14403000 14546280) (quad 14690280 14835000 14980440 15126600))))))) (n (n (n (n (n (n (quad 15273480 15421080 15569400 15718440) (quad 15868200 16018680 16169880 16321800)) (n (quad 16474440 16627800 16781880 16936680) (quad 17092200 17248440 17405400 17563080))) (n (n (quad 17721480 17880600 18040440 18201000) (quad 18362280 18524280 18687000 18850440)) (n (quad 19014600 19179480 19345080 19511400) (quad 19678440 19846200 20014680 20183880)))) (n (n (n (quad 20353800 20524440 20695800 20867880) (quad 21040680 21214200 21388440 21563400)) (n (quad 21739080 21915480 22092600 22270440) (quad 22449000 22628280 22808280 22989000))) (n (n (quad 23170440 23352600 23535480 23719080) (quad 23903400 24088440 24274200 24460680)) (n (quad 24647880 24835800 25024440 25213800) (quad 25403880 25594680 25786200 25978440))))) (n (n (n (n (quad 26171400 26365080 26559480 26754600) (quad 26950440 27147000 27344280 27542280)) (n (quad 27741000 27940440 28140600 28341480) (quad 28543080 28745400 28948440 29152200))) (n (n (quad 29356680 29561880 29767800 29974440) (quad 30181800 30389880 30598680 30808200)) (n (quad 31018440 31229400 31441080 31653480) (quad 31866600 32080440 32295000 32510280)))) (n (n (n (quad 32726280 32943000 33160440 33378600) (quad 33597480 33817080 34037400 34258440)) (n (quad 34480200 34702680 34925880 35149800) (quad 35374440 35599800 35825880 36052680))) (n (n (quad 36280200 36508440 36737400 36967080) (quad 37197480 37428600 37660440 37893000)) (n (quad 38126280 38360280 38595000 38830440) (quad 39066600 39303480 39541080 39779400)))))) (n (n (n (n (n (quad 40018440 40258200 40498680 40739880) (quad 40981800 41224440 41467800 41711880)) (n (quad 41956680 42202200 42448440 42695400) (quad 42943080 43191480 43440600 43690440))) (n (n (quad 43941000 44192280 44444280 44697000) (quad 44950440 45204600 45459480 45715080)) (n (quad 45971400 46228440 46486200 46744680) (quad 47003880 47263800 47524440 47785800)))) (n (n (n (quad 48047880 48310680 48574200 48838440) (quad 49103400 49369080 49635480 49902600)) (n (quad 50170440 50439000 50708280 50978280) (quad 51249000 51520440 51792600 52065480))) (n (n (quad 52339080 52613400 52888440 53164200) (quad 53440680 53717880 53995800 54274440)) (n (quad 54553800 54833880 55114680 55396200) (quad 55678440 55961400 56245080 56529480))))) (n (n (n (n (quad 56814600 57100440 57387000 57674280) (quad 57962280 58251000 58540440 58830600)) (n (quad 59121480 59413080 59705400 59998440) (quad 60292200 60586680 60881880 61177800))) (n (n (quad 61474440 61771800 62069880 62368680) (quad 62668200 62968440 63269400 63571080)) (n (quad 63873480 64176600 64480440 64785000) (quad 65090280 65396280 65703000 66010440)))) (n (n (n (quad 66318600 66627480 66937080 67247400) (quad 67558440 67870200 68182680 68495880)) (n (quad 68809800 69124440 69439800 69755880) (quad 70072680 70390200 70708440 71027400))) (n (n (quad 71347080 71667480 71988600 72310440) (quad 72633000 72956280 73280280 73605000)) (n (quad 73930440 74256600 74583480 74911080) (quad 75239400 75568440 75898200 76228680))))))))
private theorem hpT_g6_2_0 : buildWUTables 52 23 = (pB_g6_2_0, pT_g6_2_0) := by decide +kernel
private def pB_g6_2_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1763 3566 5408) (quad 9009 12687 16440 21945)) (n (quad 27561 33285 40751 48359) (quad 56105 65580 75225 85035))) (n (n (quad 96558 108276 120183 133784) (quad 147602 161630 177330 193266)) (n (quad 209430 227241 245304 263610) (quad 283535 303725 324170 346203)))) (n (n (n (quad 368511 391083 415209 439617) (quad 464295 490490 516971 543725)) (n (quad 571956 600474 629265 659491) (quad 690004 720790 752969 785435))) (n (n (quad 818174 852264 886641 921291) (quad 957250 993496 1030015 1067801)) (n (quad 1105874 1144220 1183791 1223649) (quad 1263780 1305094 1346695 1388569))))) (n (n (n (n (quad 1431584 1474886 1518461 1563135) (quad 1608096 1653330 1699621 1746199)) (n (quad 1793050 1840916 1889069 1937495) (quad 1986894 2036580 2086539 2137429))) (n (n (quad 2188606 2240056 2292395 2345021) (quad 2397920 2451666 2505699 2560005)) (n (quad 2615116 2670514 2726185 2782619) (quad 2839340 2896334 2954049 3012051)))) (n (n (n (quad 3070326 3129280 3188521 3248035) (quad 3308186 3368624 3429335 3490641)) (n (quad 3552234 3614100 3676519 3739225) (quad 3802204 3865694 3929471 3993521))) (n (n (quad 4058040 4122846 4187925 4253431) (quad 4319224 4385290 4451741 4518479)) (n (quad 4585490 4652844 4720485 4788399) (quad 4856614 4925116 4993891 5062926)))))) (n (n (n (n (n (quad 5132208 5201724 5271462 5341410) (quad 5411556 5481889 5552398 5623072)) (n (quad 5693901 5764875 5835984 5907219) (quad 5978571 6050031 6121591 6193243))) (n (n (quad 6264979 6336792 6408675 6480621) (quad 6552624 6624678 6696777 6768916)) (n (quad 6841090 6913294 6985524 7057776) (quad 7130046 7202331 7274628 7346934)))) (n (n (n (quad 7419247 7491565 7563886 7636209) (quad 7708533 7780857 7853181 7925505)) (n (quad 7997829 8070153 8142477 8214801) (quad 8287125 8359449 8431773 8504097))) (n (n (quad 8576421 8648745 8721069 8793393) (quad 8865717 8938041 9010365 9082689)) (n (quad 9155013 9227337 9299661 9371985) (quad 9444309 9516633 9588957 9661281))))) (n (n (n (n (quad 9733605 9805929 9878253 9950577) (quad 10022901 10095225 10167549 10239873)) (n (quad 10312197 10384521 10456845 10529169) (quad 10601493 10673817 10746141 10818465))) (n (n (quad 10890789 10963113 11035437 11107761) (quad 11180085 11252409 11324733 11397057)) (n (quad 11469381 11541705 11614029 11686353) (quad 11758677 11831001 11903325 11975649)))) (n (n (n (quad 12047973 12120297 12192621 12264945) (quad 12337269 12409593 12481917 12554241)) (n (quad 12626565 12698889 12771213 12843537) (quad 12915861 12988185 13060509 13132833))) (n (n (quad 13205157 13277481 13349805 13422129) (quad 13494453 13566777 13639101 13711425)) (n (quad 13783749 13856073 13928397 14000721) (quad 14073045 14145369 14217693 14290017))))))) (n (n (n (n (n (n (quad 14362341 14434665 14506989 14579313) (quad 14651637 14723961 14796285 14868609)) (n (quad 14940933 15013257 15085581 15157905) (quad 15230229 15302553 15374877 15447201))) (n (n (quad 15519525 15591849 15664173 15736497) (quad 15808821 15881145 15953469 16025793)) (n (quad 16098117 16170441 16242765 16315089) (quad 16387413 16459737 16532061 16604385)))) (n (n (n (quad 16676709 16749033 16821357 16893681) (quad 16966005 17038329 17110653 17182977)) (n (quad 17255301 17327625 17399949 17472273) (quad 17544597 17616921 17689245 17761569))) (n (n (quad 17833893 17906217 17978541 18050865) (quad 18123189 18195513 18267837 18340161)) (n (quad 18412485 18484809 18557133 18629457) (quad 18701781 18774105 18846429 18918753))))) (n (n (n (n (quad 18991077 19063401 19135725 19208049) (quad 19280373 19352697 19425021 19497345)) (n (quad 19569669 19641993 19714317 19786641) (quad 19858965 19931289 20003613 20075937))) (n (n (quad 20148261 20220585 20292909 20365233) (quad 20437557 20509881 20582205 20654529)) (n (quad 20726853 20799177 20871501 20943825) (quad 21016149 21088473 21160797 21233121)))) (n (n (n (quad 21305445 21377769 21450093 21522417) (quad 21594741 21667065 21739389 21811713)) (n (quad 21884037 21956361 22028685 22101009) (quad 22173333 22245657 22317981 22390305))) (n (n (quad 22462629 22534953 22607277 22679601) (quad 22751925 22824249 22896573 22968897)) (n (quad 23041221 23113545 23185869 23258193) (quad 23330517 23402841 23475165 23547489)))))) (n (n (n (n (n (quad 23619813 23692137 23764461 23836785) (quad 23909109 23981433 24053757 24126081)) (n (quad 24198405 24270729 24343053 24415377) (quad 24487701 24560025 24632349 24704673))) (n (n (quad 24776997 24849321 24921645 24993969) (quad 25066293 25138617 25210941 25283265)) (n (quad 25355589 25427913 25500237 25572561) (quad 25644885 25717209 25789533 25861857)))) (n (n (n (quad 25934181 26006505 26078829 26151153) (quad 26223477 26295801 26368125 26440449)) (n (quad 26512773 26585097 26657421 26729745) (quad 26802069 26874393 26946717 27019041))) (n (n (quad 27091365 27163689 27236013 27308337) (quad 27380661 27452985 27525309 27597633)) (n (quad 27669957 27742281 27814605 27886929) (quad 27959253 28031577 28103901 28176225))))) (n (n (n (n (quad 28248549 28320873 28393197 28465521) (quad 28537845 28610169 28682493 28754817)) (n (quad 28827141 28899465 28971789 29044113) (quad 29116437 29188761 29261085 29333409))) (n (n (quad 29405733 29478057 29550381 29622705) (quad 29695029 29767353 29839677 29912001)) (n (quad 29984325 30056649 30128973 30201297) (quad 30273621 30345945 30418269 30490593)))) (n (n (n (quad 30562917 30635241 30707565 30779889) (quad 30852213 30924537 30996861 31069185)) (n (quad 31141509 31213833 31286157 31358481) (quad 31430805 31503129 31575453 31647777))) (n (n (quad 31720101 31792425 31864749 31937073) (quad 32009397 32081721 32154045 32226369)) (n (quad 32298693 32371017 32443341 32515665) (quad 32587989 32660313 32732637 32804961))))))))
private def pT_g6_2_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64736 70490 76615 83125))) (n (n (quad 90034 97356 105105 113295) (quad 121940 131054 140651 150745)) (n (quad 161350 172480 184149 196371) (quad 209160 222530 236495 251069))))) (n (n (n (n (quad 266266 282100 298585 315735) (quad 333564 352086 371315 391265)) (n (quad 411950 433384 455581 478555) (quad 502320 526890 552279 578501))) (n (n (quad 605570 633500 662305 691999) (quad 722596 754110 786555 819945)) (n (quad 854294 889616 925925 963235) (quad 1001560 1040914 1081311 1122765)))) (n (n (n (quad 1165290 1208900 1253609 1299431) (quad 1346380 1394470 1443715 1494129)) (n (quad 1545726 1598520 1652525 1707755) (quad 1764224 1821946 1880935 1941205))) (n (n (quad 2002770 2065644 2129841 2195375) (quad 2262260 2330510 2400139 2471161)) (n (quad 2543590 2617440 2692725 2769459) (quad 2847656 2927330 3008495 3091164)))))) (n (n (n (n (n (quad 3175350 3261066 3348324 3437136) (quad 3527514 3619469 3713012 3808154)) (n (quad 3904905 4003275 4103274 4204911) (quad 4308195 4413135 4519739 4628015))) (n (n (quad 4737971 4849614 4962951 5077989) (quad 5194734 5313192 5433369 5555270)) (n (quad 5678900 5804264 5931366 6060210) (quad 6190800 6323139 6457230 6593076)))) (n (n (n (quad 6730679 6870041 7011164 7154049) (quad 7298697 7445109 7593285 7743225)) (n (quad 7894929 8048397 8203629 8360625) (quad 8519385 8679909 8842197 9006249))) (n (n (quad 9172065 9339645 9508989 9680097) (quad 9852969 10027605 10204005 10382169)) (n (quad 10562097 10743789 10927245 11112465) (quad 11299449 11488197 11678709 11870985))))) (n (n (n (n (quad 12065025 12260829 12458397 12657729) (quad 12858825 13061685 13266309 13472697)) (n (quad 13680849 13890765 14102445 14315889) (quad 14531097 14748069 14966805 15187305))) (n (n (quad 15409569 15633597 15859389 16086945) (quad 16316265 16547349 16780197 17014809)) (n (quad 17251185 17489325 17729229 17970897) (quad 18214329 18459525 18706485 18955209)))) (n (n (n (quad 19205697 19457949 19711965 19967745) (quad 20225289 20484597 20745669 21008505)) (n (quad 21273105 21539469 21807597 22077489) (quad 22349145 22622565 22897749 23174697))) (n (n (quad 23453409 23733885 24016125 24300129) (quad 24585897 24873429 25162725 25453785)) (n (quad 25746609 26041197 26337549 26635665) (quad 26935545 27237189 27540597 27845769))))))) (n (n (n (n (n (n (quad 28152705 28461405 28771869 29084097) (quad 29398089 29713845 30031365 30350649)) (n (quad 30671697 30994509 31319085 31645425) (quad 31973529 32303397 32635029 32968425))) (n (n (quad 33303585 33640509 33979197 34319649) (quad 34661865 35005845 35351589 35699097)) (n (quad 36048369 36399405 36752205 37106769) (quad 37463097 37821189 38181045 38542665)))) (n (n (n (quad 38906049 39271197 39638109 40006785) (quad 40377225 40749429 41123397 41499129)) (n (quad 41876625 42255885 42636909 43019697) (quad 43404249 43790565 44178645 44568489))) (n (n (quad 44960097 45353469 45748605 46145505) (quad 46544169 46944597 47346789 47750745)) (n (quad 48156465 48563949 48973197 49384209) (quad 49796985 50211525 50627829 51045897))))) (n (n (n (n (quad 51465729 51887325 52310685 52735809) (quad 53162697 53591349 54021765 54453945)) (n (quad 54887889 55323597 55761069 56200305) (quad 56641305 57084069 57528597 57974889))) (n (n (quad 58422945 58872765 59324349 59777697) (quad 60232809 60689685 61148325 61608729)) (n (quad 62070897 62534829 63000525 63467985) (quad 63937209 64408197 64880949 65355465)))) (n (n (n (quad 65831745 66309789 66789597 67271169) (quad 67754505 68239605 68726469 69215097)) (n (quad 69705489 70197645 70691565 71187249) (quad 71684697 72183909 72684885 73187625))) (n (n (quad 73692129 74198397 74706429 75216225) (quad 75727785 76241109 76756197 77273049)) (n (quad 77791665 78312045 78834189 79358097) (quad 79883769 80411205 80940405 81471369)))))) (n (n (n (n (n (quad 82004097 82538589 83074845 83612865) (quad 84152649 84694197 85237509 85782585)) (n (quad 86329425 86878029 87428397 87980529) (quad 88534425 89090085 89647509 90206697))) (n (n (quad 90767649 91330365 91894845 92461089) (quad 93029097 93598869 94170405 94743705)) (n (quad 95318769 95895597 96474189 97054545) (quad 97636665 98220549 98806197 99393609)))) (n (n (n (quad 99982785 100573725 101166429 101760897) (quad 102357129 102955125 103554885 104156409)) (n (quad 104759697 105364749 105971565 106580145) (quad 107190489 107802597 108416469 109032105))) (n (n (quad 109649505 110268669 110889597 111512289) (quad 112136745 112762965 113390949 114020697)) (n (quad 114652209 115285485 115920525 116557329) (quad 117195897 117836229 118478325 119122185))))) (n (n (n (n (quad 119767809 120415197 121064349 121715265) (quad 122367945 123022389 123678597 124336569)) (n (quad 124996305 125657805 126321069 126986097) (quad 127652889 128321445 128991765 129663849))) (n (n (quad 130337697 131013309 131690685 132369825) (quad 133050729 133733397 134417829 135104025)) (n (quad 135791985 136481709 137173197 137866449) (quad 138561465 139258245 139956789 140657097)))) (n (n (n (quad 141359169 142063005 142768605 143475969) (quad 144185097 144895989 145608645 146323065)) (n (quad 147039249 147757197 148476909 149198385) (quad 149921625 150646629 151373397 152101929))) (n (n (quad 152832225 153564285 154298109 155033697) (quad 155771049 156510165 157251045 157993689)) (n (quad 158738097 159484269 160232205 160981905) (quad 161733369 162486597 163241589 163998345))))))))
private theorem hpT_g6_2_10 : buildWUTables 82 41 = (pB_g6_2_10, pT_g6_2_10) := by decide +kernel
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g6_2_0, pT_g6_2_0)
  | 10 => (pB_g6_2_10, pT_g6_2_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_10 : statsWU 280 82 41 = (423360, 67690119, 22556478, 12916960119) := by decide +kernel
private def ivs_g6_2_4 : List AQInterval := [⟨10, 240, 6, 516478, 1198674, 57916961722, 56058267979, 0⟩, ⟨10, 243, 5, 1198675, 1769803, 46044139769, 44597240811, 0⟩, ⟨10, 194, 0, 1769804, 3930000, 178731323560, 179196456305, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (423360, 67690119, 22556478, 12916960119)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon false 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_10 : statsWU 279 82 41 = (421596, 67196199, 22460333, 12778662519) := by decide +kernel
private def ivs_g6_2_5 : List AQInterval := [⟨10, 246, 6, 647549, 1362603, 35870396762, 34411860237, 0⟩, ⟨10, 249, 5, 1362604, 1978455, 31010305890, 29792115138, 0⟩, ⟨10, 192, 0, 1978456, 3930000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (421596, 67196199, 22460333, 12778662519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon false 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_10 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) := by decide +kernel
private def ivs_g6_2_6 : List AQInterval := [⟨10, 251, 6, 778620, 1503222, 12595792153, 11412158083, 0⟩, ⟨10, 253, 5, 1503223, 2129821, 5629409865, 4634579517, 0⟩, ⟨10, 193, 0, 2129822, 3930000, 297322410425, 297953626464, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon false 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_10 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) := by decide +kernel
private def ivs_g6_2_7 : List AQInterval := [⟨10, 255, 6, 909691, 1552765, 0, 0, 0⟩, ⟨10, 255, 5, 1552766, 2174965, 7588730668, 6580718447, 0⟩, ⟨10, 198, 0, 2174966, 3930000, 493329821301, 493237174009, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon false 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_10 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) := by decide +kernel
private def ivs_g6_2_8 : List AQInterval := [⟨10, 252, 6, 1040762, 1467361, 0, 0, 0⟩, ⟨10, 253, 5, 1467362, 2062000, 25858040847, 24442968869, 0⟩, ⟨10, 239, 3, 2062001, 2923691, 175909225014, 175166070156, 0⟩, ⟨10, 177, 0, 2923692, 3930000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon false 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_10 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) := by decide +kernel
private def ivs_g6_2_9 : List AQInterval := [⟨10, 247, 5, 1171833, 1729648, 73996256110, 70957631325, 0⟩, ⟨10, 261, 5, 1729649, 2335305, 0, 0, 0⟩, ⟨10, 228, 2, 2335306, 3815639, 277436497969, 276856966134, 0⟩, ⟨10, 174, 0, 3815640, 3930000, 0, 0, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon false 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_10 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) := by decide +kernel
private def ivs_g6_2_10 : List AQInterval := [⟨10, 254, 5, 1302904, 1972902, 53589472792, 51714073986, 0⟩, ⟨10, 251, 4, 1972903, 2587202, 68890277150, 67369239552, 0⟩, ⟨10, 227, 2, 2587203, 3930000, 217234578488, 216833592403, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon false 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_10 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) := by decide +kernel
private def ivs_g6_2_11 : List AQInterval := [⟨10, 259, 5, 1433975, 2154790, 31448910018, 30122725612, 0⟩, ⟨10, 257, 4, 2154791, 2862066, 54287209761, 52969352463, 0⟩, ⟨10, 197, 0, 2862067, 3930000, 487051893243, 486971936071, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon false 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_11_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_10 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := by decide +kernel
private def ivs_g6_2_12 : List AQInterval := [⟨10, 264, 5, 1565046, 2308355, 14986177590, 13984243675, 0⟩, ⟨10, 261, 4, 2308356, 3060760, 30716390252, 29471304047, 0⟩, ⟨10, 196, 0, 3060761, 3930000, 460643101851, 460585374414, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon false 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_12_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_10 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := by decide +kernel
private def ivs_g6_2_13 : List AQInterval := [⟨10, 269, 5, 1696117, 2433562, 2374757288, 1380701279, 0⟩, ⟨10, 265, 4, 2433563, 3203037, 30504613189, 29520965143, 0⟩, ⟨10, 197, 0, 3203038, 3930000, 474756561182, 474677606557, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon false 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_13_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_10 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := by decide +kernel
private def ivs_g6_2_14 : List AQInterval := [⟨10, 269, 5, 1827188, 2387516, 0, 0, 0⟩, ⟨10, 263, 4, 2387517, 3110929, 27422428087, 26478248486, 0⟩, ⟨10, 234, 2, 3110930, 3930000, 219734993545, 218956991264, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon false 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_14_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_10 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) := by decide +kernel
private def ivs_g6_2_15 : List AQInterval := [⟨10, 267, 5, 1958259, 2278134, 0, 0, 0⟩, ⟨10, 260, 4, 2278135, 2918691, 47693526078, 46511654060, 0⟩, ⟨10, 254, 3, 2918692, 3735869, 105790813573, 104881875635, 0⟩, ⟨10, 191, 0, 3735870, 3930000, 120429633110, 121174717351, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon false 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_15_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_10 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) := by decide +kernel
private def ivs_g6_2_16 : List AQInterval := [⟨10, 270, 5, 2089330, 2214338, 0, 0, 0⟩, ⟨10, 258, 4, 2214339, 2760751, 63933397632, 62098380305, 0⟩, ⟨10, 273, 4, 2760752, 3523969, 0, 0, 0⟩, ⟨10, 235, 2, 3523970, 3930000, 172647304624, 172276141738, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon false 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_16_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_10 : statsWU 267 82 41 = (400428, 61406751, 21306593, 11194996239) := by decide +kernel
private def ivs_g6_2_17 : List AQInterval := [⟨10, 260, 4, 2220401, 2785713, 71012843481, 68970074282, 0⟩, ⟨10, 274, 4, 2785714, 3541418, 0, 0, 0⟩, ⟨10, 238, 2, 3541419, 3930000, 196043789211, 195461834002, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon false 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_17_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_10 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) := by decide +kernel
private def ivs_g6_2_18 : List AQInterval := [⟨10, 266, 4, 2351472, 3052788, 53435611396, 52036582672, 0⟩, ⟨10, 280, 4, 3052789, 3720640, 0, 0, 0⟩, ⟨10, 239, 2, 3720641, 3930000, 171461401132, 170897623413, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon false 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_10 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := by decide +kernel
private def ivs_g6_2_19 : List AQInterval := [⟨10, 271, 4, 2482543, 3259738, 38467905103, 37424655899, 0⟩, ⟨10, 257, 3, 3259739, 3930000, 40474168751, 39790194783, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon false 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_19_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_10 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := by decide +kernel
private def ivs_g6_2_20 : List AQInterval := [⟨10, 275, 4, 2613614, 3431750, 21717299028, 20726905291, 0⟩, ⟨10, 257, 3, 3431751, 3930000, 8815975366, 8281029664, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon false 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_20_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_10 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := by decide +kernel
private def ivs_g6_2_21 : List AQInterval := [⟨10, 278, 4, 2744685, 3574612, 2526648881, 1718412892, 0⟩, ⟨10, 258, 3, 3574613, 3930000, 0, 0, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon false 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_21_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_10 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := by decide +kernel
private def ivs_g6_2_22 : List AQInterval := [⟨10, 283, 4, 2875756, 3662576, 4198421723, 3389637617, 0⟩, ⟨10, 258, 3, 3662577, 3930000, 43032277, 0, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon false 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_22_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_10 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := by decide +kernel
private def ivs_g6_2_23 : List AQInterval := [⟨10, 284, 4, 3006827, 3640741, 0, 0, 0⟩, ⟨10, 259, 3, 3640742, 3930000, 0, 0, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon false 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_23_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_10 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := by decide +kernel
private def ivs_g6_2_24 : List AQInterval := [⟨10, 281, 4, 3137898, 3517823, 0, 0, 0⟩, ⟨10, 259, 3, 3517824, 3930000, 24755712260, 24133743118, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon false 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_0 : statsWU 155 52 23 = (93600, 8426580, 3122560, 896164380) := by decide +kernel
private def ivs_g6_2_25 : List AQInterval := [⟨0, 168, 2, 3268969, 3810185, 25199173116, 25002911450, 0⟩, ⟨0, 168, 2, 3810186, 3930000, 0, 0, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (93600, 8426580, 3122560, 896164380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon false 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_0 : statsWU 154 52 23 = (92880, 8314980, 3097860, 878866380) := by decide +kernel
private def ivs_g6_2_26 : List AQInterval := [⟨0, 169, 2, 3400040, 3930000, 7451601866, 7312809483, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92880, 8314980, 3097860, 878866380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon false 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_0 : statsWU 153 52 23 = (92160, 8204100, 3073160, 861790860) := by decide +kernel
private def ivs_g6_2_27 : List AQInterval := [⟨0, 169, 2, 3531111, 3930000, 0, 0, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 0)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (92160, 8204100, 3073160, 861790860)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon false 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_0.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_0.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_10 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) := by decide +kernel
private def ivs_g6_2_28 : List AQInterval := [⟨10, 262, 3, 3662182, 3930000, 38824908277, 38042872045, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon false 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_10.symm)
    (by decide +kernel)

theorem groupLo_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 6 2 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact ⟨ivs_g6_2_4, hpr_g6_2_4⟩
  | 5 => exact ⟨ivs_g6_2_5, hpr_g6_2_5⟩
  | 6 => exact ⟨ivs_g6_2_6, hpr_g6_2_6⟩
  | 7 => exact ⟨ivs_g6_2_7, hpr_g6_2_7⟩
  | 8 => exact ⟨ivs_g6_2_8, hpr_g6_2_8⟩
  | 9 => exact ⟨ivs_g6_2_9, hpr_g6_2_9⟩
  | 10 => exact ⟨ivs_g6_2_10, hpr_g6_2_10⟩
  | 11 => exact ⟨ivs_g6_2_11, hpr_g6_2_11⟩
  | 12 => exact ⟨ivs_g6_2_12, hpr_g6_2_12⟩
  | 13 => exact ⟨ivs_g6_2_13, hpr_g6_2_13⟩
  | 14 => exact ⟨ivs_g6_2_14, hpr_g6_2_14⟩
  | 15 => exact ⟨ivs_g6_2_15, hpr_g6_2_15⟩
  | 16 => exact ⟨ivs_g6_2_16, hpr_g6_2_16⟩
  | 17 => exact ⟨ivs_g6_2_17, hpr_g6_2_17⟩
  | 18 => exact ⟨ivs_g6_2_18, hpr_g6_2_18⟩
  | 19 => exact ⟨ivs_g6_2_19, hpr_g6_2_19⟩
  | 20 => exact ⟨ivs_g6_2_20, hpr_g6_2_20⟩
  | 21 => exact ⟨ivs_g6_2_21, hpr_g6_2_21⟩
  | 22 => exact ⟨ivs_g6_2_22, hpr_g6_2_22⟩
  | 23 => exact ⟨ivs_g6_2_23, hpr_g6_2_23⟩
  | 24 => exact ⟨ivs_g6_2_24, hpr_g6_2_24⟩
  | 25 => exact ⟨ivs_g6_2_25, hpr_g6_2_25⟩
  | 26 => exact ⟨ivs_g6_2_26, hpr_g6_2_26⟩
  | 27 => exact ⟨ivs_g6_2_27, hpr_g6_2_27⟩
  | 28 => exact ⟨ivs_g6_2_28, hpr_g6_2_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
