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

private def pB_g5_2_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1805 3650 5535) (quad 9221 12984 16824 22458)) (n (quad 28203 34059 41699 49481) (quad 57405 67100 76965 87000))) (n (n (quad 98790 110775 122955 136871) (quad 151004 165354 181418 197718)) (n (quad 214254 232479 250956 269685) (quad 290075 310730 331650 354200)))) (n (n (n (quad 377025 400125 424821 449799) (quad 475059 501878 528983 556374)) (n (quad 585284 614481 643965 674926) (quad 706173 737708 770677 803932))) (n (n (quad 837475 872410 907630 943139) (quad 979997 1017140 1054572 1093311)) (n (quad 1132334 1171647 1212224 1253085) (quad 1294236 1336609 1379265 1422212))))) (n (n (n (n (quad 1466338 1510747 1555447 1601284) (quad 1647403 1693814 1741319 1789106)) (n (quad 1837185 1886316 1935728 1985433) (quad 2036147 2087142 2138430 2190685))) (n (n (quad 2243220 2296049 2349802 2403835) (quad 2458162 2513371 2568859 2624642)) (n (quad 2681264 2738165 2795361 2853354) (quad 2911625 2970192 3029513 3089112)))) (n (n (n (quad 3149007 3209614 3270498 3331679) (quad 3393529 3455656 3518080 3581131)) (n (quad 3644458 3708083 3772292 3836777) (quad 3901560 3966885 4032485 4098384))) (n (n (quad 4164782 4231455 4298427 4365856) (quad 4433559 4501562 4569979 4638670)) (n (quad 4707661 4777024 4846660 4916597) (quad 4986863 5057402 5128242 5199369)))))) (n (n (n (n (n (quad 5270769 5342429 5414336 5486477) (quad 5558840 5631413 5704184 5777142)) (n (quad 5850276 5923575 5997029 6070628) (quad 6144362 6218222 6292199 6366284))) (n (n (quad 6440469 6514746 6589107 6663545) (quad 6738053 6812624 6887252 6961931)) (n (quad 7036655 7111419 7186218 7261047) (quad 7335902 7410779 7485674 7560584)))) (n (n (n (quad 7635506 7710437 7785375 7860318) (quad 7935264 8010212 8085161 8160110)) (n (quad 8235059 8310008 8384957 8459906) (quad 8534855 8609804 8684753 8759702))) (n (n (quad 8834651 8909600 8984549 9059498) (quad 9134447 9209396 9284345 9359294)) (n (quad 9434243 9509192 9584141 9659090) (quad 9734039 9808988 9883937 9958886))))) (n (n (n (n (quad 10033835 10108784 10183733 10258682) (quad 10333631 10408580 10483529 10558478)) (n (quad 10633427 10708376 10783325 10858274) (quad 10933223 11008172 11083121 11158070))) (n (n (quad 11233019 11307968 11382917 11457866) (quad 11532815 11607764 11682713 11757662)) (n (quad 11832611 11907560 11982509 12057458) (quad 12132407 12207356 12282305 12357254)))) (n (n (n (quad 12432203 12507152 12582101 12657050) (quad 12731999 12806948 12881897 12956846)) (n (quad 13031795 13106744 13181693 13256642) (quad 13331591 13406540 13481489 13556438))) (n (n (quad 13631387 13706336 13781285 13856234) (quad 13931183 14006132 14081081 14156030)) (n (quad 14230979 14305928 14380877 14455826) (quad 14530775 14605724 14680673 14755622))))))) (n (n (n (n (n (n (quad 14830571 14905520 14980469 15055418) (quad 15130367 15205316 15280265 15355214)) (n (quad 15430163 15505112 15580061 15655010) (quad 15729959 15804908 15879857 15954806))) (n (n (quad 16029755 16104704 16179653 16254602) (quad 16329551 16404500 16479449 16554398)) (n (quad 16629347 16704296 16779245 16854194) (quad 16929143 17004092 17079041 17153990)))) (n (n (n (quad 17228939 17303888 17378837 17453786) (quad 17528735 17603684 17678633 17753582)) (n (quad 17828531 17903480 17978429 18053378) (quad 18128327 18203276 18278225 18353174))) (n (n (quad 18428123 18503072 18578021 18652970) (quad 18727919 18802868 18877817 18952766)) (n (quad 19027715 19102664 19177613 19252562) (quad 19327511 19402460 19477409 19552358))))) (n (n (n (n (quad 19627307 19702256 19777205 19852154) (quad 19927103 20002052 20077001 20151950)) (n (quad 20226899 20301848 20376797 20451746) (quad 20526695 20601644 20676593 20751542))) (n (n (quad 20826491 20901440 20976389 21051338) (quad 21126287 21201236 21276185 21351134)) (n (quad 21426083 21501032 21575981 21650930) (quad 21725879 21800828 21875777 21950726)))) (n (n (n (quad 22025675 22100624 22175573 22250522) (quad 22325471 22400420 22475369 22550318)) (n (quad 22625267 22700216 22775165 22850114) (quad 22925063 23000012 23074961 23149910))) (n (n (quad 23224859 23299808 23374757 23449706) (quad 23524655 23599604 23674553 23749502)) (n (quad 23824451 23899400 23974349 24049298) (quad 24124247 24199196 24274145 24349094)))))) (n (n (n (n (n (quad 24424043 24498992 24573941 24648890) (quad 24723839 24798788 24873737 24948686)) (n (quad 25023635 25098584 25173533 25248482) (quad 25323431 25398380 25473329 25548278))) (n (n (quad 25623227 25698176 25773125 25848074) (quad 25923023 25997972 26072921 26147870)) (n (quad 26222819 26297768 26372717 26447666) (quad 26522615 26597564 26672513 26747462)))) (n (n (n (quad 26822411 26897360 26972309 27047258) (quad 27122207 27197156 27272105 27347054)) (n (quad 27422003 27496952 27571901 27646850) (quad 27721799 27796748 27871697 27946646))) (n (n (quad 28021595 28096544 28171493 28246442) (quad 28321391 28396340 28471289 28546238)) (n (quad 28621187 28696136 28771085 28846034) (quad 28920983 28995932 29070881 29145830))))) (n (n (n (n (quad 29220779 29295728 29370677 29445626) (quad 29520575 29595524 29670473 29745422)) (n (quad 29820371 29895320 29970269 30045218) (quad 30120167 30195116 30270065 30345014))) (n (n (quad 30419963 30494912 30569861 30644810) (quad 30719759 30794708 30869657 30944606)) (n (quad 31019555 31094504 31169453 31244402) (quad 31319351 31394300 31469249 31544198)))) (n (n (n (quad 31619147 31694096 31769045 31843994) (quad 31918943 31993892 32068841 32143790)) (n (quad 32218739 32293688 32368637 32443586) (quad 32518535 32593484 32668433 32743382))) (n (n (quad 32818331 32893280 32968229 33043178) (quad 33118127 33193076 33268025 33342974)) (n (quad 33417923 33492872 33567821 33642770) (quad 33717719 33792668 33867617 33942566))))))))
private def pT_g5_2_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76619 83132))) (n (n (quad 90045 97372 105128 113326) (quad 121981 131107 140718 150828)) (n (quad 161452 172603 184296 196545) (quad 209364 222767 236769 251383))))) (n (n (n (n (quad 266624 282506 299043 316249) (quad 334139 352726 372025 392050)) (n (quad 412815 434334 456622 479692) (quad 503559 528237 553740 580082))) (n (n (quad 607278 635341 664286 694127) (quad 724878 756553 789167 822733)) (n (quad 857266 892780 929289 966807) (quad 1005349 1044928 1085559 1127256)))) (n (n (n (quad 1170033 1213904 1258884 1304986) (quad 1352225 1400615 1450170 1500904)) (n (quad 1552832 1605967 1660324 1715917) (quad 1772760 1830867 1890253 1950931))) (n (n (quad 2012916 2076222 2140863 2206853) (quad 2274207 2342938 2413061 2484590)) (n (quad 2557539 2631922 2707754 2785048) (quad 2863819 2944081 3025848 3109134)))))) (n (n (n (n (n (quad 3193953 3280318 3368242 3457738) (quad 3548818 3641494 3735778 3831681)) (n (quad 3929214 4028388 4129213 4231699) (quad 4335856 4441693 4549219 4658443))) (n (n (quad 4769373 4882017 4996383 5112478) (quad 5230309 5349883 5471206 5594284)) (n (quad 5719123 5845728 5974104 6104256) (quad 6236188 6369904 6505408 6642703)))) (n (n (n (quad 6781792 6922678 7065363 7209849) (quad 7356138 7504231 7654129 7805833)) (n (quad 7959343 8114659 8271781 8430709) (quad 8591443 8753983 8918329 9084481))) (n (n (quad 9252439 9422203 9593773 9767149) (quad 9942331 10119319 10298113 10478713)) (n (quad 10661119 10845331 11031349 11219173) (quad 11408803 11600239 11793481 11988529))))) (n (n (n (n (quad 12185383 12384043 12584509 12786781) (quad 12990859 13196743 13404433 13613929)) (n (quad 13825231 14038339 14253253 14469973) (quad 14688499 14908831 15130969 15354913))) (n (n (quad 15580663 15808219 16037581 16268749) (quad 16501723 16736503 16973089 17211481)) (n (quad 17451679 17693683 17937493 18183109) (quad 18430531 18679759 18930793 19183633)))) (n (n (n (quad 19438279 19694731 19952989 20213053) (quad 20474923 20738599 21004081 21271369)) (n (quad 21540463 21811363 22084069 22358581) (quad 22634899 22913023 23192953 23474689))) (n (n (quad 23758231 24043579 24330733 24619693) (quad 24910459 25203031 25497409 25793593)) (n (quad 26091583 26391379 26692981 26996389) (quad 27301603 27608623 27917449 28228081))))))) (n (n (n (n (n (n (quad 28540519 28854763 29170813 29488669) (quad 29808331 30129799 30453073 30778153)) (n (quad 31105039 31433731 31764229 32096533) (quad 32430643 32766559 33104281 33443809))) (n (n (quad 33785143 34128283 34473229 34819981) (quad 35168539 35518903 35871073 36225049)) (n (quad 36580831 36938419 37297813 37659013) (quad 38022019 38386831 38753449 39121873)))) (n (n (n (quad 39492103 39864139 40237981 40613629) (quad 40991083 41370343 41751409 42134281)) (n (quad 42518959 42905443 43293733 43683829) (quad 44075731 44469439 44864953 45262273))) (n (n (quad 45661399 46062331 46465069 46869613) (quad 47275963 47684119 48094081 48505849)) (n (quad 48919423 49334803 49751989 50170981) (quad 50591779 51014383 51438793 51865009))))) (n (n (n (n (quad 52293031 52722859 53154493 53587933) (quad 54023179 54460231 54899089 55339753)) (n (quad 55782223 56226499 56672581 57120469) (quad 57570163 58021663 58474969 58930081))) (n (n (quad 59386999 59845723 60306253 60768589) (quad 61232731 61698679 62166433 62635993)) (n (quad 63107359 63580531 64055509 64532293) (quad 65010883 65491279 65973481 66457489)))) (n (n (n (quad 66943303 67430923 67920349 68411581) (quad 68904619 69399463 69896113 70394569)) (n (quad 70894831 71396899 71900773 72406453) (quad 72913939 73423231 73934329 74447233))) (n (n (quad 74961943 75478459 75996781 76516909) (quad 77038843 77562583 78088129 78615481)) (n (quad 79144639 79675603 80208373 80742949) (quad 81279331 81817519 82357513 82899313)))))) (n (n (n (n (n (quad 83442919 83988331 84535549 85084573) (quad 85635403 86188039 86742481 87298729)) (n (quad 87856783 88416643 88978309 89541781) (quad 90107059 90674143 91243033 91813729))) (n (n (quad 92386231 92960539 93536653 94114573) (quad 94694299 95275831 95859169 96444313)) (n (quad 97031263 97620019 98210581 98802949) (quad 99397123 99993103 100590889 101190481)))) (n (n (n (quad 101791879 102395083 103000093 103606909) (quad 104215531 104825959 105438193 106052233)) (n (quad 106668079 107285731 107905189 108526453) (quad 109149523 109774399 110401081 111029569))) (n (n (quad 111659863 112291963 112925869 113561581) (quad 114199099 114838423 115479553 116122489)) (n (quad 116767231 117413779 118062133 118712293) (quad 119364259 120018031 120673609 121330993))))) (n (n (n (n (quad 121990183 122651179 123313981 123978589) (quad 124645003 125313223 125983249 126655081)) (n (quad 127328719 128004163 128681413 129360469) (quad 130041331 130723999 131408473 132094753))) (n (n (quad 132782839 133472731 134164429 134857933) (quad 135553243 136250359 136949281 137650009)) (n (quad 138352543 139056883 139763029 140470981) (quad 141180739 141892303 142605673 143320849)))) (n (n (n (quad 144037831 144756619 145477213 146199613) (quad 146923819 147649831 148377649 149107273)) (n (quad 149838703 150571939 151306981 152043829) (quad 152782483 153522943 154265209 155009281))) (n (n (quad 155755159 156502843 157252333 158003629) (quad 158756731 159511639 160268353 161026873)) (n (quad 161787199 162549331 163313269 164079013) (quad 164846563 165615919 166387081 167160049))))))))
private theorem hpT_g5_2_11 : buildWUTables 83 41 = (pB_g5_2_11, pT_g5_2_11) := by decide +kernel
private def pTbl_g5_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 11 => (pB_g5_2_11, pT_g5_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_2_3_11 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) := by decide +kernel
private def ivs_g5_2_3 : List AQInterval := [⟨11, 235, 8, 386130, 843972, 51013228262, 49907784938, 0⟩, ⟨11, 242, 7, 843973, 1276450, 77813636275, 76867514212, 0⟩, ⟨11, 199, 0, 1276451, 4500000, 1087212000000, 1087104094209, 0⟩]
private def mask_g5_2_3 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (430731, 68752915, 23218538, 13080627133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_3 : checkProfileCanon true 3 5 2 ivs_g5_2_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_3) (mask := mask_g5_2_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_3_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_4_11 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) := by decide +kernel
private def ivs_g5_2_4 : List AQInterval := [⟨11, 235, 8, 517201, 714740, 48925228262, 47819992172, 0⟩, ⟨11, 237, 7, 714741, 1078962, 137237608789, 136274676952, 0⟩, ⟨11, 242, 6, 1078963, 1570679, 116990063438, 116209636868, 0⟩, ⟨11, 190, 0, 1570680, 4500000, 1014972000000, 1014871264029, 0⟩]
private def mask_g5_2_4 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_4 : checkProfileCanon true 4 5 2 ivs_g5_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_4) (mask := mask_g5_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_4_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_5_11 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) := by decide +kernel
private def ivs_g5_2_5 : List AQInterval := [⟨11, 240, 7, 648272, 1048718, 140469567916, 139490088722, 0⟩, ⟨11, 241, 6, 1048719, 1464932, 179366003583, 178555623760, 0⟩, ⟨11, 235, 4, 1464933, 2195724, 372250725018, 371707611153, 0⟩, ⟨11, 172, 0, 2195725, 4500000, 0, 0, 0⟩]
private def mask_g5_2_5 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_5 : checkProfileCanon true 5 5 2 ivs_g5_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_5) (mask := mask_g5_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_5_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_6_11 : statsWU 276 83 41 = (425313, 67246711, 22919645, 12661898809) := by decide +kernel
private def ivs_g5_2_6 : List AQInterval := [⟨11, 245, 7, 779343, 1234832, 79589595115, 78626956264, 0⟩, ⟨11, 250, 6, 1234833, 1727580, 136369968026, 135549739427, 0⟩, ⟨11, 219, 2, 1727581, 3659056, 706095366533, 705773800106, 0⟩, ⟨11, 154, 0, 3659057, 4500000, 0, 0, 0⟩]
private def mask_g5_2_6 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_6 : checkProfileCanon true 6 5 2 ivs_g5_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_6) (mask := mask_g5_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_6_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_7_11 : statsWU 275 83 41 = (423507, 66748255, 22820014, 12524324953) := by decide +kernel
private def ivs_g5_2_7 : List AQInterval := [⟨11, 253, 7, 910414, 1412121, 23337581490, 22375116525, 0⟩, ⟨11, 256, 6, 1412122, 1908345, 85801968026, 84986758301, 0⟩, ⟨11, 207, 1, 1908346, 4500000, 856283690331, 856075765551, 0⟩]
private def mask_g5_2_7 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_7 : checkProfileCanon true 7 5 2 ivs_g5_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_7) (mask := mask_g5_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_8_11 : statsWU 274 83 41 = (421701, 66251605, 22720383, 12387746203) := by decide +kernel
private def ivs_g5_2_8 : List AQInterval := [⟨11, 252, 7, 1041485, 1255400, 20045595115, 19088866006, 0⟩, ⟨11, 251, 6, 1255401, 1764568, 72982027446, 72191679846, 0⟩, ⟨11, 255, 5, 1764569, 2344740, 169202341270, 168527031963, 0⟩, ⟨11, 187, 0, 2344741, 4500000, 0, 0, 0⟩]
private def mask_g5_2_8 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_8 : checkProfileCanon true 8 5 2 ivs_g5_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_8) (mask := mask_g5_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_9_11 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) := by decide +kernel
private def ivs_g5_2_9 : List AQInterval := [⟨11, 254, 6, 1172556, 1688229, 141989921144, 141150522606, 0⟩, ⟨11, 253, 5, 1688230, 2260953, 162422361181, 161755629456, 0⟩, ⟨11, 206, 1, 2260954, 4500000, 808319696400, 808118941440, 0⟩]
private def mask_g5_2_9 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_9 : checkProfileCanon true 9 5 2 ivs_g5_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_9) (mask := mask_g5_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_10_11 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) := by decide +kernel
private def ivs_g5_2_10 : List AQInterval := [⟨11, 261, 6, 1303627, 1884292, 93561909531, 92722707111, 0⟩, ⟨11, 261, 5, 1884293, 2535261, 128786331351, 128111095489, 0⟩, ⟨11, 190, 0, 2535262, 4500000, 971628000000, 971531565921, 0⟩]
private def mask_g5_2_10 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_10 : checkProfileCanon true 10 5 2 ivs_g5_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_10) (mask := mask_g5_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_11_11 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) := by decide +kernel
private def ivs_g5_2_11 : List AQInterval := [⟨11, 266, 6, 1434698, 2048192, 40853921144, 40024560354, 0⟩, ⟨11, 266, 5, 2048193, 2716273, 85442331351, 84771397381, 0⟩, ⟨11, 190, 0, 2716274, 4500000, 964404000000, 964308282903, 0⟩]
private def mask_g5_2_11 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_11 : checkProfileCanon true 11 5 2 ivs_g5_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_11) (mask := mask_g5_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_12_11 : statsWU 270 83 41 = (414477, 64283065, 22321859, 11851310023) := by decide +kernel
private def ivs_g5_2_12 : List AQInterval := [⟨11, 261, 6, 1565769, 1912336, 28941979844, 28137105220, 0⟩, ⟨11, 262, 5, 1912337, 2509417, 130802321459, 130122958385, 0⟩, ⟨11, 242, 3, 2509418, 3430967, 367627058875, 367216945171, 0⟩, ⟨11, 172, 0, 3430968, 4500000, 0, 0, 0⟩]
private def mask_g5_2_12 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (414477, 64283065, 22321859, 11851310023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_12 : checkProfileCanon true 12 5 2 ivs_g5_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_12) (mask := mask_g5_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_13_11 : statsWU 269 83 41 = (412671, 63795445, 22222228, 11719652623) := by decide +kernel
private def ivs_g5_2_13 : List AQInterval := [⟨11, 266, 6, 1696840, 1909673, 0, 0, 0⟩, ⟨11, 262, 5, 1909674, 2478054, 130010321459, 129331036991, 0⟩, ⟨11, 261, 4, 2478055, 3234202, 215394676984, 214848061579, 0⟩, ⟨11, 184, 0, 3234203, 4500000, 0, 0, 0⟩]
private def mask_g5_2_13 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_13 : checkProfileCanon true 13 5 2 ivs_g5_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_13) (mask := mask_g5_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_14_11 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) := by decide +kernel
private def ivs_g5_2_14 : List AQInterval := [⟨11, 257, 5, 1827911, 2296853, 114686371170, 114028342876, 0⟩, ⟨11, 273, 5, 2296854, 2894030, 47210311595, 46535329019, 0⟩, ⟨11, 251, 3, 2894031, 3974208, 323995040744, 323582059509, 0⟩, ⟨11, 169, 0, 3974209, 4500000, 0, 0, 0⟩]
private def mask_g5_2_14 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_14 : checkProfileCanon true 14 5 2 ivs_g5_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_14) (mask := mask_g5_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_15_11 : statsWU 267 83 41 = (409059, 62825623, 22022966, 11459254513) := by decide +kernel
private def ivs_g5_2_15 : List AQInterval := [⟨11, 266, 5, 1958982, 2467569, 138842282190, 138146531353, 0⟩, ⟨11, 258, 4, 2467570, 3070293, 203070700932, 202534816040, 0⟩, ⟨11, 231, 2, 3070294, 4500000, 510635382684, 510339627609, 0⟩]
private def mask_g5_2_15 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_15 : checkProfileCanon true 15 5 2 ivs_g5_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_15) (mask := mask_g5_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_16_11 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) := by decide +kernel
private def ivs_g5_2_16 : List AQInterval := [⟨11, 273, 5, 2090053, 2674863, 100746262759, 100046578843, 0⟩, ⟨11, 265, 4, 2674864, 3372606, 178598676984, 178055713582, 0⟩, ⟨11, 213, 1, 3372607, 4500000, 727983694376, 727790109236, 0⟩]
private def mask_g5_2_16 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_16 : checkProfileCanon true 16 5 2 ivs_g5_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_16) (mask := mask_g5_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_17_11 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) := by decide +kernel
private def ivs_g5_2_17 : List AQInterval := [⟨11, 277, 5, 2221124, 2853042, 54790272456, 54098999382, 0⟩, ⟨11, 272, 4, 2853043, 3656105, 154162653210, 153612676803, 0⟩, ⟨11, 193, 0, 3656106, 4500000, 949956000000, 949861716867, 0⟩]
private def mask_g5_2_17 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_17 : checkProfileCanon true 17 5 2 ivs_g5_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_17) (mask := mask_g5_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_18_11 : statsWU 264 83 41 = (403641, 61384435, 21724073, 11075894893) := by decide +kernel
private def ivs_g5_2_18 : List AQInterval := [⟨11, 280, 5, 2352195, 2994332, 6150291959, 5471589096, 0⟩, ⟨11, 276, 4, 2994333, 3838501, 118042653210, 117496261713, 0⟩, ⟨11, 190, 0, 3838502, 4500000, 921060000000, 920968584795, 0⟩]
private def mask_g5_2_18 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (403641, 61384435, 21724073, 11075894893)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_18 : checkProfileCanon true 18 5 2 ivs_g5_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_18) (mask := mask_g5_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_19_11 : statsWU 263 83 41 = (401835, 60907651, 21624442, 10950023917) := by decide +kernel
private def ivs_g5_2_19 : List AQInterval := [⟨11, 278, 5, 2483266, 2891405, 0, 0, 0⟩, ⟨11, 273, 4, 2891406, 3721454, 105914676984, 105378927469, 0⟩, ⟨11, 235, 2, 3721455, 4500000, 434643390776, 434358390431, 0⟩]
private def mask_g5_2_19 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (401835, 60907651, 21624442, 10950023917)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_19 : checkProfileCanon true 19 5 2 ivs_g5_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_19) (mask := mask_g5_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_20_11 : statsWU 262 83 41 = (400029, 60432673, 21524811, 10825104703) := by decide +kernel
private def ivs_g5_2_20 : List AQInterval := [⟨11, 282, 5, 2614337, 2736501, 0, 0, 0⟩, ⟨11, 267, 4, 2736502, 3402679, 133586692932, 133054528327, 0⟩, ⟨11, 260, 3, 3402680, 4308520, 280143022694, 279727227920, 0⟩, ⟨11, 187, 0, 4308521, 4500000, 877716000000, 877628886687, 0⟩]
private def mask_g5_2_20 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (400029, 60432673, 21524811, 10825104703)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_20 : checkProfileCanon true 20 5 2 ivs_g5_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_20) (mask := mask_g5_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_21_11 : statsWU 261 83 41 = (398223, 59959501, 21425180, 10701133639) := by decide +kernel
private def ivs_g5_2_21 : List AQInterval := [⟨11, 267, 4, 2745408, 3363813, 133062692932, 132530580334, 0⟩, ⟨11, 284, 4, 3363814, 4167152, 45098653210, 44559501405, 0⟩, ⟨11, 217, 1, 4167153, 4500000, 649391696400, 649206715044, 0⟩]
private def mask_g5_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_21 : checkProfileCanon true 21 5 2 ivs_g5_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_21) (mask := mask_g5_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_22_11 : statsWU 260 83 41 = (396417, 59488135, 21325549, 10578107113) := by decide +kernel
private def ivs_g5_2_22 : List AQInterval := [⟨11, 273, 4, 2876479, 3627124, 104074676984, 103539110089, 0⟩, ⟨11, 264, 3, 3627125, 4500000, 212955034717, 212550681483, 0⟩]
private def mask_g5_2_22 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_22 : checkProfileCanon true 22 5 2 ivs_g5_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_22) (mask := mask_g5_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_23_11 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) := by decide +kernel
private def ivs_g5_2_23 : List AQInterval := [⟨11, 279, 4, 3007550, 3743922, 123338629646, 122782357613, 0⟩, ⟨11, 262, 3, 3743923, 4500000, 203511046780, 203112419874, 0⟩]
private def mask_g5_2_23 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_23 : checkProfileCanon true 23 5 2 ivs_g5_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_23) (mask := mask_g5_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_24_11 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) := by decide +kernel
private def ivs_g5_2_24 : List AQInterval := [⟨11, 282, 4, 3138621, 3908071, 83958637475, 83409382020, 0⟩, ⟨11, 262, 3, 3908072, 4500000, 160671064932, 160283896240, 0⟩]
private def mask_g5_2_24 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_24 : checkProfileCanon true 24 5 2 ivs_g5_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_24) (mask := mask_g5_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_25_11 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) := by decide +kernel
private def ivs_g5_2_25 : List AQInterval := [⟨11, 288, 4, 3269692, 4122140, 54318621844, 53766102652, 0⟩, ⟨11, 263, 3, 4122141, 4500000, 122511077060, 122132510564, 0⟩]
private def mask_g5_2_25 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_25 : checkProfileCanon true 25 5 2 ivs_g5_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_25) (mask := mask_g5_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_26_11 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) := by decide +kernel
private def ivs_g5_2_26 : List AQInterval := [⟨11, 288, 4, 3400763, 4059347, 52474621844, 51922285669, 0⟩, ⟨11, 262, 3, 4059348, 4500000, 117891083129, 117515384561, 0⟩]
private def mask_g5_2_26 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_26 : checkProfileCanon true 26 5 2 ivs_g5_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_26) (mask := mask_g5_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_26_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_27_11 : statsWU 255 83 41 = (387387, 57158395, 20827394, 9977016133) := by decide +kernel
private def ivs_g5_2_27 : List AQInterval := [⟨11, 291, 4, 3531834, 4216037, 13286629646, 12741280274, 0⟩, ⟨11, 264, 3, 4216038, 4500000, 84383089200, 84013126488, 0⟩]
private def mask_g5_2_27 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (387387, 57158395, 20827394, 9977016133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_27 : checkProfileCanon true 27 5 2 ivs_g5_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_27) (mask := mask_g5_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_27_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_28_11 : statsWU 254 83 41 = (385581, 56697865, 20727763, 9859580983) := by decide +kernel
private def ivs_g5_2_28 : List AQInterval := [⟨11, 291, 4, 3662905, 4177882, 0, 0, 0⟩, ⟨11, 264, 3, 4177883, 4500000, 84383089200, 84013126488, 0⟩]
private def mask_g5_2_28 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (385581, 56697865, 20727763, 9859580983)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_28 : checkProfileCanon true 28 5 2 ivs_g5_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_28) (mask := mask_g5_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_28_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_29_11 : statsWU 253 83 41 = (383775, 56239141, 20628132, 9743065087) := by decide +kernel
private def ivs_g5_2_29 : List AQInterval := [⟨11, 290, 4, 3793976, 3983472, 0, 0, 0⟩, ⟨11, 266, 3, 3983473, 4500000, 136079058875, 135691926310, 0⟩]
private def mask_g5_2_29 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (383775, 56239141, 20628132, 9743065087)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_29 : checkProfileCanon true 29 5 2 ivs_g5_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_29) (mask := mask_g5_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_29_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_30_11 : statsWU 252 83 41 = (381969, 55782223, 20528501, 9627464833) := by decide +kernel
private def ivs_g5_2_30 : List AQInterval := [⟨11, 268, 3, 3925047, 4500000, 186415028700, 186010920812, 0⟩]
private def mask_g5_2_30 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_30 : checkProfileCanon true 30 5 2 ivs_g5_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_30) (mask := mask_g5_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_30_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_31_11 : statsWU 251 83 41 = (380163, 55327111, 20428870, 9512776609) := by decide +kernel
private def ivs_g5_2_31 : List AQInterval := [⟨11, 265, 3, 4056118, 4500000, 131239064932, 130854817366, 0⟩]
private def mask_g5_2_31 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (380163, 55327111, 20428870, 9512776609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_31 : checkProfileCanon true 31 5 2 ivs_g5_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_31) (mask := mask_g5_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g5_2_32_11 : statsWU 250 83 41 = (378357, 54873805, 20329239, 9398996803) := by decide +kernel
private def ivs_g5_2_32 : List AQInterval := [⟨11, 267, 3, 4187189, 4500000, 97867070994, 97488542213, 0⟩]
private def mask_g5_2_32 (i : Nat) : Bool := (i == 11)
private def pSt_g5_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (378357, 54873805, 20329239, 9398996803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_2_32 : checkProfileCanon true 32 5 2 ivs_g5_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_2) (ySt := yStLit) (pSt := pSt_g5_2_32) (mask := mask_g5_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_2_11.symm)
    (by intro i hi; unfold mask_g5_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_2_32_11.symm)
    (by decide +kernel)

theorem groupHi_5_2_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 2 ivs = true := by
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
  | 29 => exact ⟨ivs_g5_2_29, hpr_g5_2_29⟩
  | 30 => exact ⟨ivs_g5_2_30, hpr_g5_2_30⟩
  | 31 => exact ⟨ivs_g5_2_31, hpr_g5_2_31⟩
  | 32 => exact ⟨ivs_g5_2_32, hpr_g5_2_32⟩
  | _ + 33 => omega

private def pB_g6_2_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 2008 4055 6148) (quad 10238 14410 18665 24909)) (n (quad 31270 37753 46210 54820) (quad 63585 74309 85217 96312))) (n (n (quad 109347 122595 136059 151441) (quad 167062 182925 200681 218699)) (n (quad 236982 257130 277560 298275) (quad 320824 343672 366822 391772)))) (n (n (n (quad 417035 442614 469956 497622) (quad 525615 555331 585379 615762)) (n (quad 647825 680225 712966 747342) (quad 782060 817123 853777 890775))) (n (n (quad 928124 967016 1006257 1045850) (quad 1086942 1128382 1170180 1213426)) (n (quad 1257025 1300980 1346339 1392048) (quad 1438119 1485542 1533320 1581458))))) (n (n (n (n (quad 1630904 1680702 1730866 1782286) (quad 1834063 1886204 1939557 1993264)) (n (quad 2047341 2102578 2158174 2214138) (quad 2271218 2328654 2386464 2445338))) (n (n (quad 2504573 2564180 2624807 2685792) (quad 2747155 2809486 2872180 2935250)) (n (quad 2999244 3063598 3128334 3193942) (quad 3259915 3326268 3393449 3460992)))) (n (n (n (quad 3528921 3597626 3666698 3736154) (quad 3806342 3876894 3947836 4019458)) (n (quad 4091449 4163828 4236843 4310224) (quad 4383999 4458358 4533088 4608210))) (n (n (quad 4683872 4759902 4836330 4913246) (quad 4990535 5068220 5146349 5224848)) (n (quad 5303749 5383042 5462710 5542778) (quad 5623194 5703983 5785129 5866621)))))) (n (n (n (n (n (quad 5948443 6030621 6113102 6195912) (quad 6279036 6362462 6446175 6530202)) (n (quad 6614489 6699063 6783910 6869017) (quad 6954371 7039959 7125769 7211789))) (n (n (quad 7298007 7384412 7470993 7557739) (quad 7644640 7731686 7818867 7906174)) (n (quad 7993598 8081130 8168762 8256486) (quad 8344294 8432179 8520134 8608152)))) (n (n (n (quad 8696227 8784353 8872524 8960735) (quad 9048981 9137257 9225559 9313883)) (n (quad 9402225 9490582 9578951 9667329) (quad 9755714 9844104 9932497 10020892))) (n (n (quad 10109288 10197684 10286080 10374476) (quad 10462872 10551268 10639664 10728060)) (n (quad 10816456 10904852 10993248 11081644) (quad 11170040 11258436 11346832 11435228))))) (n (n (n (n (quad 11523624 11612020 11700416 11788812) (quad 11877208 11965604 12054000 12142396)) (n (quad 12230792 12319188 12407584 12495980) (quad 12584376 12672772 12761168 12849564))) (n (n (quad 12937960 13026356 13114752 13203148) (quad 13291544 13379940 13468336 13556732)) (n (quad 13645128 13733524 13821920 13910316) (quad 13998712 14087108 14175504 14263900)))) (n (n (n (quad 14352296 14440692 14529088 14617484) (quad 14705880 14794276 14882672 14971068)) (n (quad 15059464 15147860 15236256 15324652) (quad 15413048 15501444 15589840 15678236))) (n (n (quad 15766632 15855028 15943424 16031820) (quad 16120216 16208612 16297008 16385404)) (n (quad 16473800 16562196 16650592 16738988) (quad 16827384 16915780 17004176 17092572))))))) (n (n (n (n (n (n (quad 17180968 17269364 17357760 17446156) (quad 17534552 17622948 17711344 17799740)) (n (quad 17888136 17976532 18064928 18153324) (quad 18241720 18330116 18418512 18506908))) (n (n (quad 18595304 18683700 18772096 18860492) (quad 18948888 19037284 19125680 19214076)) (n (quad 19302472 19390868 19479264 19567660) (quad 19656056 19744452 19832848 19921244)))) (n (n (n (quad 20009640 20098036 20186432 20274828) (quad 20363224 20451620 20540016 20628412)) (n (quad 20716808 20805204 20893600 20981996) (quad 21070392 21158788 21247184 21335580))) (n (n (quad 21423976 21512372 21600768 21689164) (quad 21777560 21865956 21954352 22042748)) (n (quad 22131144 22219540 22307936 22396332) (quad 22484728 22573124 22661520 22749916))))) (n (n (n (n (quad 22838312 22926708 23015104 23103500) (quad 23191896 23280292 23368688 23457084)) (n (quad 23545480 23633876 23722272 23810668) (quad 23899064 23987460 24075856 24164252))) (n (n (quad 24252648 24341044 24429440 24517836) (quad 24606232 24694628 24783024 24871420)) (n (quad 24959816 25048212 25136608 25225004) (quad 25313400 25401796 25490192 25578588)))) (n (n (n (quad 25666984 25755380 25843776 25932172) (quad 26020568 26108964 26197360 26285756)) (n (quad 26374152 26462548 26550944 26639340) (quad 26727736 26816132 26904528 26992924))) (n (n (quad 27081320 27169716 27258112 27346508) (quad 27434904 27523300 27611696 27700092)) (n (quad 27788488 27876884 27965280 28053676) (quad 28142072 28230468 28318864 28407260)))))) (n (n (n (n (n (quad 28495656 28584052 28672448 28760844) (quad 28849240 28937636 29026032 29114428)) (n (quad 29202824 29291220 29379616 29468012) (quad 29556408 29644804 29733200 29821596))) (n (n (quad 29909992 29998388 30086784 30175180) (quad 30263576 30351972 30440368 30528764)) (n (quad 30617160 30705556 30793952 30882348) (quad 30970744 31059140 31147536 31235932)))) (n (n (n (quad 31324328 31412724 31501120 31589516) (quad 31677912 31766308 31854704 31943100)) (n (quad 32031496 32119892 32208288 32296684) (quad 32385080 32473476 32561872 32650268))) (n (n (quad 32738664 32827060 32915456 33003852) (quad 33092248 33180644 33269040 33357436)) (n (quad 33445832 33534228 33622624 33711020) (quad 33799416 33887812 33976208 34064604))))) (n (n (n (n (quad 34153000 34241396 34329792 34418188) (quad 34506584 34594980 34683376 34771772)) (n (quad 34860168 34948564 35036960 35125356) (quad 35213752 35302148 35390544 35478940))) (n (n (quad 35567336 35655732 35744128 35832524) (quad 35920920 36009316 36097712 36186108)) (n (quad 36274504 36362900 36451296 36539692) (quad 36628088 36716484 36804880 36893276)))) (n (n (n (quad 36981672 37070068 37158464 37246860) (quad 37335256 37423652 37512048 37600444)) (n (quad 37688840 37777236 37865632 37954028) (quad 38042424 38130820 38219216 38307612))) (n (n (quad 38396008 38484404 38572800 38661196) (quad 38749592 38837988 38926384 39014780)) (n (quad 39103176 39191572 39279968 39368364) (quad 39456760 39545156 39633552 39721948))))))))
private def pT_g6_2_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59337) (quad 64732 70484 76606 83114))) (n (n (quad 90020 97341 105089 113281) (quad 121929 131051 140658 150769)) (n (quad 161395 172555 184260 196529) (quad 209373 222811 236854 251521))))) (n (n (n (n (quad 266823 282779 299400 316705) (quad 334705 353419 372858 393041)) (n (quad 413979 435691 458188 481489) (quad 505605 530555 556350 583009))) (n (n (quad 610543 638971 668304 698561) (quad 729753 761899 795010 829105)) (n (quad 864195 900299 937428 975601) (quad 1014829 1055131 1096518 1139009)))) (n (n (n (quad 1182615 1227355 1273240 1320289) (quad 1368513 1417931 1468554 1520401)) (n (quad 1573483 1627819 1683420 1740305) (quad 1798485 1857979 1918798 1980961))) (n (n (quad 2044479 2109371 2175648 2243329) (quad 2312425 2382955 2454930 2528369)) (n (quad 2603283 2679691 2757604 2837041) (quad 2918013 3000538 3084628 3170300)))))) (n (n (n (n (n (quad 3257566 3346443 3436943 3529082) (quad 3622873 3718331 3815469 3914302)) (n (quad 4014843 4117106 4221105 4326853) (quad 4434363 4543648 4654720 4767591))) (n (n (quad 4882273 4998777 5117114 5237295) (quad 5359330 5483229 5609002 5736658)) (n (quad 5866206 5997655 6131013 6266288) (quad 6403488 6542620 6683691 6826708)))) (n (n (n (quad 6971677 7118604 7267495 7418355) (quad 7571189 7726002 7882798 8041581)) (n (quad 8202355 8365123 8529888 8696653) (quad 8865420 9036191 9208968 9383752))) (n (n (quad 9560544 9739345 9920155 10102974) (quad 10287802 10474639 10663485 10854340)) (n (quad 11047204 11242077 11438959 11637850) (quad 11838750 12041659 12246577 12453504))))) (n (n (n (n (quad 12662440 12873385 13086339 13301302) (quad 13518274 13737255 13958245 14181244)) (n (quad 14406252 14633269 14862295 15093330) (quad 15326374 15561427 15798489 16037560))) (n (n (quad 16278640 16521729 16766827 17013934) (quad 17263050 17514175 17767309 18022452)) (n (quad 18279604 18538765 18799935 19063114) (quad 19328302 19595499 19864705 20135920)))) (n (n (n (quad 20409144 20684377 20961619 21240870) (quad 21522130 21805399 22090677 22377964)) (n (quad 22667260 22958565 23251879 23547202) (quad 23844534 24143875 24445225 24748584))) (n (n (quad 25053952 25361329 25670715 25982110) (quad 26295514 26610927 26928349 27247780)) (n (quad 27569220 27892669 28218127 28545594) (quad 28875070 29206555 29540049 29875552))))))) (n (n (n (n (n (n (quad 30213064 30552585 30894115 31237654) (quad 31583202 31930759 32280325 32631900)) (n (quad 32985484 33341077 33698679 34058290) (quad 34419910 34783539 35149177 35516824))) (n (n (quad 35886480 36258145 36631819 37007502) (quad 37385194 37764895 38146605 38530324)) (n (quad 38916052 39303789 39693535 40085290) (quad 40479054 40874827 41272609 41672400)))) (n (n (n (quad 42074200 42478009 42883827 43291654) (quad 43701490 44113335 44527189 44943052)) (n (quad 45360924 45780805 46202695 46626594) (quad 47052502 47480419 47910345 48342280))) (n (n (quad 48776224 49212177 49650139 50090110) (quad 50532090 50976079 51422077 51870084)) (n (quad 52320100 52772125 53226159 53682202) (quad 54140254 54600315 55062385 55526464))))) (n (n (n (n (quad 55992552 56460649 56930755 57402870) (quad 57876994 58353127 58831269 59311420)) (n (quad 59793580 60277749 60763927 61252114) (quad 61742310 62234515 62728729 63224952))) (n (n (quad 63723184 64223425 64725675 65229934) (quad 65736202 66244479 66754765 67267060)) (n (quad 67781364 68297677 68815999 69336330) (quad 69858670 70383019 70909377 71437744)))) (n (n (n (quad 71968120 72500505 73034899 73571302) (quad 74109714 74650135 75192565 75737004)) (n (quad 76283452 76831909 77382375 77934850) (quad 78489334 79045827 79604329 80164840))) (n (n (quad 80727360 81291889 81858427 82426974) (quad 82997530 83570095 84144669 84721252)) (n (quad 85299844 85880445 86463055 87047674) (quad 87634302 88222939 88813585 89406240)))))) (n (n (n (n (n (quad 90000904 90597577 91196259 91796950) (quad 92399650 93004359 93611077 94219804)) (n (quad 94830540 95443285 96058039 96674802) (quad 97293574 97914355 98537145 99161944))) (n (n (quad 99788752 100417569 101048395 101681230) (quad 102316074 102952927 103591789 104232660)) (n (quad 104875540 105520429 106167327 106816234) (quad 107467150 108120075 108775009 109431952)))) (n (n (n (quad 110090904 110751865 111414835 112079814) (quad 112746802 113415799 114086805 114759820)) (n (quad 115434844 116111877 116790919 117471970) (quad 118155030 118840099 119527177 120216264))) (n (n (quad 120907360 121600465 122295579 122992702) (quad 123691834 124392975 125096125 125801284)) (n (quad 126508452 127217629 127928815 128642010) (quad 129357214 130074427 130793649 131514880))))) (n (n (n (n (quad 132238120 132963369 133690627 134419894) (quad 135151170 135884455 136619749 137357052)) (n (quad 138096364 138837685 139581015 140326354) (quad 141073702 141823059 142574425 143327800))) (n (n (quad 144083184 144840577 145599979 146361390) (quad 147124810 147890239 148657677 149427124)) (n (quad 150198580 150972045 151747519 152525002) (quad 153304494 154085995 154869505 155655024)))) (n (n (n (quad 156442552 157232089 158023635 158817190) (quad 159612754 160410327 161209909 162011500)) (n (quad 162815100 163620709 164428327 165237954) (quad 166049590 166863235 167678889 168496552))) (n (n (quad 169316224 170137905 170961595 171787294) (quad 172615002 173444719 174276445 175110180)) (n (quad 175945924 176783677 177623439 178465210) (quad 179308990 180154779 181002577 181852384))))))))
private theorem hpT_g6_2_10 : buildWUTables 88 40 = (pB_g6_2_10, pT_g6_2_10) := by decide +kernel
private def pB_g6_2_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1763 3566 5408) (quad 9009 12687 16440 21945)) (n (quad 27561 33285 40751 48359) (quad 56105 65580 75225 85035))) (n (n (quad 96558 108276 120183 133784) (quad 147602 161630 177330 193266)) (n (quad 209430 227241 245304 263610) (quad 283535 303725 324170 346203)))) (n (n (n (quad 368511 391083 415209 439617) (quad 464295 490490 516971 543725)) (n (quad 571956 600474 629265 659491) (quad 690004 720790 752969 785435))) (n (n (quad 818174 852264 886641 921291) (quad 957250 993496 1030015 1067801)) (n (quad 1105874 1144220 1183791 1223649) (quad 1263780 1305094 1346695 1388569))))) (n (n (n (n (quad 1431584 1474886 1518461 1563135) (quad 1608096 1653330 1699621 1746199)) (n (quad 1793050 1840916 1889069 1937495) (quad 1986894 2036580 2086539 2137429))) (n (n (quad 2188606 2240056 2292395 2345021) (quad 2397920 2451666 2505699 2560005)) (n (quad 2615116 2670514 2726185 2782619) (quad 2839340 2896334 2954049 3012051)))) (n (n (n (quad 3070326 3129280 3188521 3248035) (quad 3308186 3368624 3429335 3490641)) (n (quad 3552234 3614100 3676519 3739225) (quad 3802204 3865694 3929471 3993521))) (n (n (quad 4058040 4122846 4187925 4253431) (quad 4319224 4385290 4451741 4518479)) (n (quad 4585490 4652844 4720485 4788399) (quad 4856614 4925116 4993891 5062926)))))) (n (n (n (n (n (quad 5132208 5201724 5271462 5341410) (quad 5411556 5481889 5552398 5623072)) (n (quad 5693901 5764875 5835984 5907219) (quad 5978571 6050031 6121591 6193243))) (n (n (quad 6264979 6336792 6408675 6480621) (quad 6552624 6624678 6696777 6768916)) (n (quad 6841090 6913294 6985524 7057776) (quad 7130046 7202331 7274628 7346934)))) (n (n (n (quad 7419247 7491565 7563886 7636209) (quad 7708533 7780857 7853181 7925505)) (n (quad 7997829 8070153 8142477 8214801) (quad 8287125 8359449 8431773 8504097))) (n (n (quad 8576421 8648745 8721069 8793393) (quad 8865717 8938041 9010365 9082689)) (n (quad 9155013 9227337 9299661 9371985) (quad 9444309 9516633 9588957 9661281))))) (n (n (n (n (quad 9733605 9805929 9878253 9950577) (quad 10022901 10095225 10167549 10239873)) (n (quad 10312197 10384521 10456845 10529169) (quad 10601493 10673817 10746141 10818465))) (n (n (quad 10890789 10963113 11035437 11107761) (quad 11180085 11252409 11324733 11397057)) (n (quad 11469381 11541705 11614029 11686353) (quad 11758677 11831001 11903325 11975649)))) (n (n (n (quad 12047973 12120297 12192621 12264945) (quad 12337269 12409593 12481917 12554241)) (n (quad 12626565 12698889 12771213 12843537) (quad 12915861 12988185 13060509 13132833))) (n (n (quad 13205157 13277481 13349805 13422129) (quad 13494453 13566777 13639101 13711425)) (n (quad 13783749 13856073 13928397 14000721) (quad 14073045 14145369 14217693 14290017))))))) (n (n (n (n (n (n (quad 14362341 14434665 14506989 14579313) (quad 14651637 14723961 14796285 14868609)) (n (quad 14940933 15013257 15085581 15157905) (quad 15230229 15302553 15374877 15447201))) (n (n (quad 15519525 15591849 15664173 15736497) (quad 15808821 15881145 15953469 16025793)) (n (quad 16098117 16170441 16242765 16315089) (quad 16387413 16459737 16532061 16604385)))) (n (n (n (quad 16676709 16749033 16821357 16893681) (quad 16966005 17038329 17110653 17182977)) (n (quad 17255301 17327625 17399949 17472273) (quad 17544597 17616921 17689245 17761569))) (n (n (quad 17833893 17906217 17978541 18050865) (quad 18123189 18195513 18267837 18340161)) (n (quad 18412485 18484809 18557133 18629457) (quad 18701781 18774105 18846429 18918753))))) (n (n (n (n (quad 18991077 19063401 19135725 19208049) (quad 19280373 19352697 19425021 19497345)) (n (quad 19569669 19641993 19714317 19786641) (quad 19858965 19931289 20003613 20075937))) (n (n (quad 20148261 20220585 20292909 20365233) (quad 20437557 20509881 20582205 20654529)) (n (quad 20726853 20799177 20871501 20943825) (quad 21016149 21088473 21160797 21233121)))) (n (n (n (quad 21305445 21377769 21450093 21522417) (quad 21594741 21667065 21739389 21811713)) (n (quad 21884037 21956361 22028685 22101009) (quad 22173333 22245657 22317981 22390305))) (n (n (quad 22462629 22534953 22607277 22679601) (quad 22751925 22824249 22896573 22968897)) (n (quad 23041221 23113545 23185869 23258193) (quad 23330517 23402841 23475165 23547489)))))) (n (n (n (n (n (quad 23619813 23692137 23764461 23836785) (quad 23909109 23981433 24053757 24126081)) (n (quad 24198405 24270729 24343053 24415377) (quad 24487701 24560025 24632349 24704673))) (n (n (quad 24776997 24849321 24921645 24993969) (quad 25066293 25138617 25210941 25283265)) (n (quad 25355589 25427913 25500237 25572561) (quad 25644885 25717209 25789533 25861857)))) (n (n (n (quad 25934181 26006505 26078829 26151153) (quad 26223477 26295801 26368125 26440449)) (n (quad 26512773 26585097 26657421 26729745) (quad 26802069 26874393 26946717 27019041))) (n (n (quad 27091365 27163689 27236013 27308337) (quad 27380661 27452985 27525309 27597633)) (n (quad 27669957 27742281 27814605 27886929) (quad 27959253 28031577 28103901 28176225))))) (n (n (n (n (quad 28248549 28320873 28393197 28465521) (quad 28537845 28610169 28682493 28754817)) (n (quad 28827141 28899465 28971789 29044113) (quad 29116437 29188761 29261085 29333409))) (n (n (quad 29405733 29478057 29550381 29622705) (quad 29695029 29767353 29839677 29912001)) (n (quad 29984325 30056649 30128973 30201297) (quad 30273621 30345945 30418269 30490593)))) (n (n (n (quad 30562917 30635241 30707565 30779889) (quad 30852213 30924537 30996861 31069185)) (n (quad 31141509 31213833 31286157 31358481) (quad 31430805 31503129 31575453 31647777))) (n (n (quad 31720101 31792425 31864749 31937073) (quad 32009397 32081721 32154045 32226369)) (n (quad 32298693 32371017 32443341 32515665) (quad 32587989 32660313 32732637 32804961))))))))
private def pT_g6_2_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64736 70490 76615 83125))) (n (n (quad 90034 97356 105105 113295) (quad 121940 131054 140651 150745)) (n (quad 161350 172480 184149 196371) (quad 209160 222530 236495 251069))))) (n (n (n (n (quad 266266 282100 298585 315735) (quad 333564 352086 371315 391265)) (n (quad 411950 433384 455581 478555) (quad 502320 526890 552279 578501))) (n (n (quad 605570 633500 662305 691999) (quad 722596 754110 786555 819945)) (n (quad 854294 889616 925925 963235) (quad 1001560 1040914 1081311 1122765)))) (n (n (n (quad 1165290 1208900 1253609 1299431) (quad 1346380 1394470 1443715 1494129)) (n (quad 1545726 1598520 1652525 1707755) (quad 1764224 1821946 1880935 1941205))) (n (n (quad 2002770 2065644 2129841 2195375) (quad 2262260 2330510 2400139 2471161)) (n (quad 2543590 2617440 2692725 2769459) (quad 2847656 2927330 3008495 3091164)))))) (n (n (n (n (n (quad 3175350 3261066 3348324 3437136) (quad 3527514 3619469 3713012 3808154)) (n (quad 3904905 4003275 4103274 4204911) (quad 4308195 4413135 4519739 4628015))) (n (n (quad 4737971 4849614 4962951 5077989) (quad 5194734 5313192 5433369 5555270)) (n (quad 5678900 5804264 5931366 6060210) (quad 6190800 6323139 6457230 6593076)))) (n (n (n (quad 6730679 6870041 7011164 7154049) (quad 7298697 7445109 7593285 7743225)) (n (quad 7894929 8048397 8203629 8360625) (quad 8519385 8679909 8842197 9006249))) (n (n (quad 9172065 9339645 9508989 9680097) (quad 9852969 10027605 10204005 10382169)) (n (quad 10562097 10743789 10927245 11112465) (quad 11299449 11488197 11678709 11870985))))) (n (n (n (n (quad 12065025 12260829 12458397 12657729) (quad 12858825 13061685 13266309 13472697)) (n (quad 13680849 13890765 14102445 14315889) (quad 14531097 14748069 14966805 15187305))) (n (n (quad 15409569 15633597 15859389 16086945) (quad 16316265 16547349 16780197 17014809)) (n (quad 17251185 17489325 17729229 17970897) (quad 18214329 18459525 18706485 18955209)))) (n (n (n (quad 19205697 19457949 19711965 19967745) (quad 20225289 20484597 20745669 21008505)) (n (quad 21273105 21539469 21807597 22077489) (quad 22349145 22622565 22897749 23174697))) (n (n (quad 23453409 23733885 24016125 24300129) (quad 24585897 24873429 25162725 25453785)) (n (quad 25746609 26041197 26337549 26635665) (quad 26935545 27237189 27540597 27845769))))))) (n (n (n (n (n (n (quad 28152705 28461405 28771869 29084097) (quad 29398089 29713845 30031365 30350649)) (n (quad 30671697 30994509 31319085 31645425) (quad 31973529 32303397 32635029 32968425))) (n (n (quad 33303585 33640509 33979197 34319649) (quad 34661865 35005845 35351589 35699097)) (n (quad 36048369 36399405 36752205 37106769) (quad 37463097 37821189 38181045 38542665)))) (n (n (n (quad 38906049 39271197 39638109 40006785) (quad 40377225 40749429 41123397 41499129)) (n (quad 41876625 42255885 42636909 43019697) (quad 43404249 43790565 44178645 44568489))) (n (n (quad 44960097 45353469 45748605 46145505) (quad 46544169 46944597 47346789 47750745)) (n (quad 48156465 48563949 48973197 49384209) (quad 49796985 50211525 50627829 51045897))))) (n (n (n (n (quad 51465729 51887325 52310685 52735809) (quad 53162697 53591349 54021765 54453945)) (n (quad 54887889 55323597 55761069 56200305) (quad 56641305 57084069 57528597 57974889))) (n (n (quad 58422945 58872765 59324349 59777697) (quad 60232809 60689685 61148325 61608729)) (n (quad 62070897 62534829 63000525 63467985) (quad 63937209 64408197 64880949 65355465)))) (n (n (n (quad 65831745 66309789 66789597 67271169) (quad 67754505 68239605 68726469 69215097)) (n (quad 69705489 70197645 70691565 71187249) (quad 71684697 72183909 72684885 73187625))) (n (n (quad 73692129 74198397 74706429 75216225) (quad 75727785 76241109 76756197 77273049)) (n (quad 77791665 78312045 78834189 79358097) (quad 79883769 80411205 80940405 81471369)))))) (n (n (n (n (n (quad 82004097 82538589 83074845 83612865) (quad 84152649 84694197 85237509 85782585)) (n (quad 86329425 86878029 87428397 87980529) (quad 88534425 89090085 89647509 90206697))) (n (n (quad 90767649 91330365 91894845 92461089) (quad 93029097 93598869 94170405 94743705)) (n (quad 95318769 95895597 96474189 97054545) (quad 97636665 98220549 98806197 99393609)))) (n (n (n (quad 99982785 100573725 101166429 101760897) (quad 102357129 102955125 103554885 104156409)) (n (quad 104759697 105364749 105971565 106580145) (quad 107190489 107802597 108416469 109032105))) (n (n (quad 109649505 110268669 110889597 111512289) (quad 112136745 112762965 113390949 114020697)) (n (quad 114652209 115285485 115920525 116557329) (quad 117195897 117836229 118478325 119122185))))) (n (n (n (n (quad 119767809 120415197 121064349 121715265) (quad 122367945 123022389 123678597 124336569)) (n (quad 124996305 125657805 126321069 126986097) (quad 127652889 128321445 128991765 129663849))) (n (n (quad 130337697 131013309 131690685 132369825) (quad 133050729 133733397 134417829 135104025)) (n (quad 135791985 136481709 137173197 137866449) (quad 138561465 139258245 139956789 140657097)))) (n (n (n (quad 141359169 142063005 142768605 143475969) (quad 144185097 144895989 145608645 146323065)) (n (quad 147039249 147757197 148476909 149198385) (quad 149921625 150646629 151373397 152101929))) (n (n (quad 152832225 153564285 154298109 155033697) (quad 155771049 156510165 157251045 157993689)) (n (quad 158738097 159484269 160232205 160981905) (quad 161733369 162486597 163241589 163998345))))))))
private theorem hpT_g6_2_11 : buildWUTables 82 41 = (pB_g6_2_11, pT_g6_2_11) := by decide +kernel
private def pTbl_g6_2 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g6_2_10, pT_g6_2_10)
  | 11 => (pB_g6_2_11, pT_g6_2_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_2_4_11 : statsWU 278 82 41 = (419832, 66704043, 22364188, 12641350995) := by decide +kernel
private def ivs_g6_2_4 : List AQInterval := [⟨11, 229, 6, 513661, 922938, 169357932802, 168520446216, 0⟩, ⟨11, 243, 6, 922939, 1509062, 17965979844, 17162194588, 0⟩, ⟨11, 217, 2, 1509063, 3409944, 662499366533, 662182127009, 0⟩, ⟨11, 154, 0, 3409945, 4500000, 0, 0, 0⟩]
private def mask_g6_2_4 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (419832, 66704043, 22364188, 12641350995)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_4 : checkProfileCanon true 4 6 2 ivs_g6_2_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_4) (mask := mask_g6_2_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_4_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_5_11 : statsWU 277 82 41 = (418068, 66213651, 22268043, 12505022019) := by decide +kernel
private def ivs_g6_2_5 : List AQInterval := [⟨11, 236, 6, 644732, 1151957, 121281921144, 120444577875, 0⟩, ⟨11, 238, 5, 1151958, 1700008, 154714361181, 154048394475, 0⟩, ⟨11, 219, 2, 1700009, 3575476, 641331366533, 641016227933, 0⟩, ⟨11, 154, 0, 3575477, 4500000, 0, 0, 0⟩]
private def mask_g6_2_5 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_5 : checkProfileCanon true 5 6 2 ivs_g6_2_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_5) (mask := mask_g6_2_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_6_11 : statsWU 276 82 41 = (416304, 65725023, 22171898, 12369672063) := by decide +kernel
private def ivs_g6_2_6 : List AQInterval := [⟨11, 244, 6, 775803, 1341887, 74557897965, 73715989990, 0⟩, ⟨11, 246, 5, 1341888, 1977787, 119446331351, 118772022484, 0⟩, ⟨11, 193, 0, 1977788, 4500000, 994896000000, 994797256572, 0⟩]
private def mask_g6_2_6 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_6 : checkProfileCanon true 6 6 2 ivs_g6_2_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_6) (mask := mask_g6_2_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_7_11 : statsWU 275 82 41 = (414540, 65238159, 22075753, 12235297599) := by decide +kernel
private def ivs_g6_2_7 : List AQInterval := [⟨11, 248, 6, 906874, 1494370, 22497921144, 21670382187, 0⟩, ⟨11, 250, 5, 1494371, 2130716, 74714341270, 74048409897, 0⟩, ⟨11, 193, 0, 2130717, 4500000, 994896000000, 994797256572, 0⟩]
private def mask_g6_2_7 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_7 : checkProfileCanon true 7 6 2 ivs_g6_2_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_7) (mask := mask_g6_2_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_8_11 : statsWU 274 82 41 = (412776, 64753059, 21979608, 12101895099) := by decide +kernel
private def ivs_g6_2_8 : List AQInterval := [⟨11, 244, 6, 1037945, 1357830, 16321968026, 15513654191, 0⟩, ⟨11, 247, 5, 1357831, 1951447, 120982321459, 120303933020, 0⟩, ⟨11, 249, 4, 1951448, 2693785, 211354676984, 210808462549, 0⟩, ⟨11, 178, 0, 2693786, 4500000, 0, 0, 0⟩]
private def mask_g6_2_8 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_8 : checkProfileCanon true 8 6 2 ivs_g6_2_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_8) (mask := mask_g6_2_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_9_11 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) := by decide +kernel
private def ivs_g6_2_9 : List AQInterval := [⟨11, 244, 5, 1169016, 1732760, 166230301761, 165539602352, 0⟩, ⟨11, 260, 5, 1732761, 2410408, 44050291959, 43367827521, 0⟩, ⟨11, 207, 1, 2410409, 4500000, 754223696400, 754028310468, 0⟩]
private def mask_g6_2_9 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_9 : checkProfileCanon true 9 6 2 ivs_g6_2_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_9) (mask := mask_g6_2_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_10_11 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) := by decide +kernel
private def ivs_g6_2_10 : List AQInterval := [⟨11, 251, 5, 1300087, 1974621, 128086282190, 127391598886, 0⟩, ⟨11, 250, 4, 1974622, 2748496, 166202700932, 165670475189, 0⟩, ⟨11, 190, 0, 2748497, 4500000, 945504000000, 945410158728, 0⟩]
private def mask_g6_2_10 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_10 : checkProfileCanon true 10 6 2 ivs_g6_2_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_10) (mask := mask_g6_2_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_11_11 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) := by decide +kernel
private def ivs_g6_2_11 : List AQInterval := [⟨11, 252, 5, 1431158, 1903746, 128730272456, 128031660837, 0⟩, ⟨11, 265, 5, 1903747, 2550349, 922291959, 244107975, 0⟩, ⟨11, 225, 2, 2550350, 3918090, 515423382684, 515127152400, 0⟩, ⟨11, 163, 0, 3918091, 4500000, 0, 0, 0⟩]
private def mask_g6_2_11 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_11 : checkProfileCanon true 11 6 2 ivs_g6_2_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_11) (mask := mask_g6_2_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_12_11 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) := by decide +kernel
private def ivs_g6_2_12 : List AQInterval := [⟨11, 258, 5, 1562229, 2091712, 88334262759, 87635810734, 0⟩, ⟨11, 252, 4, 2091713, 2765900, 172318684949, 171779506942, 0⟩, ⟨11, 231, 2, 2765901, 4464327, 514323366533, 514020833477, 0⟩, ⟨11, 160, 0, 4464328, 4500000, 0, 0, 0⟩]
private def mask_g6_2_12 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_12 : checkProfileCanon true 12 6 2 ivs_g6_2_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_12) (mask := mask_g6_2_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_13_11 : statsWU 269 82 41 = (403956, 62354019, 21498883, 11449338579) := by decide +kernel
private def ivs_g6_2_13 : List AQInterval := [⟨11, 262, 5, 1693300, 2279683, 44058272456, 43368064533, 0⟩, ⟨11, 257, 4, 2279684, 2993100, 140214676984, 139675523194, 0⟩, ⟨11, 233, 2, 2993101, 4500000, 493155366533, 492854934401, 0⟩]
private def mask_g6_2_13 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_13 : checkProfileCanon true 13 6 2 ivs_g6_2_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_13) (mask := mask_g6_2_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_14_11 : statsWU 268 82 41 = (402192, 61879503, 21402738, 11321693775) := by decide +kernel
private def ivs_g6_2_14 : List AQInterval := [⟨11, 266, 5, 1824371, 2425188, 0, 0, 0⟩, ⟨11, 263, 4, 2425189, 3242224, 111334661113, 110792072876, 0⟩, ⟨11, 212, 1, 3242225, 4500000, 683663696400, 683475313548, 0⟩]
private def mask_g6_2_14 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_14 : checkProfileCanon true 14 6 2 ivs_g6_2_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_14) (mask := mask_g6_2_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_15_11 : statsWU 267 82 41 = (400428, 61406751, 21306593, 11194996239) := by decide +kernel
private def ivs_g6_2_15 : List AQInterval := [⟨11, 266, 5, 1955442, 2235412, 0, 0, 0⟩, ⟨11, 256, 4, 2235413, 2896150, 136490684949, 135955062871, 0⟩, ⟨11, 251, 3, 2896151, 3846490, 241339040744, 240934263117, 0⟩, ⟨11, 181, 0, 3846491, 4500000, 0, 0, 0⟩]
private def mask_g6_2_15 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_15 : checkProfileCanon true 15 6 2 ivs_g6_2_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_15) (mask := mask_g6_2_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_16_11 : statsWU 266 82 41 = (398664, 60935763, 21210448, 11069242443) := by decide +kernel
private def ivs_g6_2_16 : List AQInterval := [⟨11, 270, 5, 2086513, 2193471, 0, 0, 0⟩, ⟨11, 255, 4, 2193472, 2822390, 133142692932, 132610572394, 0⟩, ⟨11, 272, 4, 2822391, 3626443, 43998653210, 43459610580, 0⟩, ⟨11, 193, 0, 3626444, 4500000, 931392000000, 931299559344, 0⟩]
private def mask_g6_2_16 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_16 : checkProfileCanon true 16 6 2 ivs_g6_2_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_16) (mask := mask_g6_2_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_17_11 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) := by decide +kernel
private def ivs_g6_2_17 : List AQInterval := [⟨11, 258, 4, 2217584, 2887430, 141454669038, 140912237616, 0⟩, ⟨11, 273, 4, 2887431, 3706597, 0, 0, 0⟩, ⟨11, 214, 1, 3706598, 4500000, 655439696400, 655254114780, 0⟩]
private def mask_g6_2_17 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_17 : checkProfileCanon true 17 6 2 ivs_g6_2_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_17) (mask := mask_g6_2_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_18_11 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) := by decide +kernel
private def ivs_g6_2_18 : List AQInterval := [⟨11, 264, 4, 2348655, 3141200, 111914653210, 111368869917, 0⟩, ⟨11, 255, 3, 3141201, 4028043, 217151034717, 216746265030, 0⟩, ⟨11, 190, 0, 4028044, 4500000, 896112000000, 896023060884, 0⟩]
private def mask_g6_2_18 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_18 : checkProfileCanon true 18 6 2 ivs_g6_2_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_18) (mask := mask_g6_2_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_19_11 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) := by decide +kernel
private def ivs_g6_2_19 : List AQInterval := [⟨11, 270, 4, 2479726, 3190877, 127074606328, 126508706251, 0⟩, ⟨11, 256, 3, 3190878, 4042645, 221143028700, 220735474058, 0⟩, ⟨11, 213, 1, 4042646, 4500000, 609167702472, 608989123932, 0⟩]
private def mask_g6_2_19 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_19 : checkProfileCanon true 19 6 2 ivs_g6_2_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_19) (mask := mask_g6_2_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_20_11 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) := by decide +kernel
private def ivs_g6_2_20 : List AQInterval := [⟨11, 273, 4, 2610797, 3380617, 89178614071, 88619549143, 0⟩, ⟨11, 262, 3, 3380618, 4375663, 205147010719, 204733905223, 0⟩, ⟨11, 190, 0, 4375664, 4500000, 882000000000, 881912461500, 0⟩]
private def mask_g6_2_20 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_20 : checkProfileCanon true 20 6 2 ivs_g6_2_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_20) (mask := mask_g6_2_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_21_11 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) := by decide +kernel
private def ivs_g6_2_21 : List AQInterval := [⟨11, 276, 4, 2741868, 3542014, 51254621844, 50702406754, 0⟩, ⟨11, 265, 3, 3542015, 4500000, 176923010719, 176512706455, 0⟩]
private def mask_g6_2_21 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_21 : checkProfileCanon true 21 6 2 ivs_g6_2_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_21) (mask := mask_g6_2_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_22_11 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) := by decide +kernel
private def ivs_g6_2_22 : List AQInterval := [⟨11, 282, 4, 2872939, 3697592, 21234606328, 20679210871, 0⟩, ⟨11, 265, 3, 3697593, 4500000, 136471028700, 136071877754, 0⟩]
private def mask_g6_2_22 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_22 : checkProfileCanon true 22 6 2 ivs_g6_2_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_22) (mask := mask_g6_2_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_23_11 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) := by decide +kernel
private def ivs_g6_2_23 : List AQInterval := [⟨11, 279, 4, 3004010, 3614195, 11902629646, 11357417636, 0⟩, ⟨11, 263, 3, 3614196, 4500000, 128295040744, 127901482734, 0⟩]
private def mask_g6_2_23 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_23 : checkProfileCanon true 23 6 2 ivs_g6_2_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_23) (mask := mask_g6_2_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_24_11 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) := by decide +kernel
private def ivs_g6_2_24 : List AQInterval := [⟨11, 279, 4, 3135081, 3499433, 0, 0, 0⟩, ⟨11, 264, 3, 3499434, 4431719, 172031016700, 171623572424, 0⟩, ⟨11, 240, 2, 4431720, 4500000, 278847402920, 278582686496, 0⟩]
private def mask_g6_2_24 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_24 : checkProfileCanon true 24 6 2 ivs_g6_2_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_24) (mask := mask_g6_2_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_24_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_25_11 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) := by decide +kernel
private def ivs_g6_2_25 : List AQInterval := [⟨11, 282, 4, 3266152, 3395198, 0, 0, 0⟩, ⟨11, 257, 3, 3395199, 3941613, 184127040744, 183727941408, 0⟩, ⟨11, 263, 3, 3941614, 4500000, 88035058875, 87652694677, 0⟩]
private def mask_g6_2_25 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (382788, 56776251, 20345143, 9979344459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_25 : checkProfileCanon true 25 6 2 ivs_g6_2_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_25) (mask := mask_g6_2_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_25_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_26_10 : statsWU 224 88 40 = (363629, 48384756, 20511316, 7492316384) := by decide +kernel
private def ivs_g6_2_26 : List AQInterval := [⟨10, 248, 3, 3397223, 4500000, 183731010937, 183320117525, 0⟩]
private def mask_g6_2_26 (i : Nat) : Bool := (i == 10)
private def pSt_g6_2_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (363629, 48384756, 20511316, 7492316384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_26 : checkProfileCanon true 26 6 2 ivs_g6_2_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_26) (mask := mask_g6_2_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_10.symm)
    (by intro i hi; unfold mask_g6_2_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_26_10.symm)
    (by decide +kernel)

private theorem hst_g6_2_27_11 : statsWU 255 82 41 = (379260, 55871319, 20152853, 9747228519) := by decide +kernel
private def ivs_g6_2_27 : List AQInterval := [⟨11, 262, 3, 3528294, 4215818, 163199028700, 162797225000, 0⟩, ⟨11, 264, 3, 4215819, 4500000, 11807089200, 11444329656, 0⟩]
private def mask_g6_2_27 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_27 : checkProfileCanon true 27 6 2 ivs_g6_2_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_27) (mask := mask_g6_2_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_27_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_28_11 : statsWU 254 82 41 = (377496, 55421499, 20056708, 9632524419) := by decide +kernel
private def ivs_g6_2_28 : List AQInterval := [⟨11, 267, 3, 3659365, 4500000, 142447016700, 142042508636, 0⟩]
private def mask_g6_2_28 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_28 : checkProfileCanon true 28 6 2 ivs_g6_2_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_28) (mask := mask_g6_2_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_28_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_29_11 : statsWU 253 82 41 = (375732, 54973443, 19960563, 9518718195) := by decide +kernel
private def ivs_g6_2_29 : List AQInterval := [⟨11, 266, 3, 3790436, 4500000, 99187040744, 98796371703, 0⟩]
private def mask_g6_2_29 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_29 : checkProfileCanon true 29 6 2 ivs_g6_2_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_29) (mask := mask_g6_2_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_29_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_30_11 : statsWU 252 82 41 = (373968, 54527151, 19864418, 9405806319) := by decide +kernel
private def ivs_g6_2_30 : List AQInterval := [⟨11, 268, 3, 3921507, 4500000, 106299028700, 105902872325, 0⟩]
private def mask_g6_2_30 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_30 : checkProfileCanon true 30 6 2 ivs_g6_2_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_30) (mask := mask_g6_2_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_30_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_31_11 : statsWU 251 82 41 = (372204, 54082623, 19768273, 9293785263) := by decide +kernel
private def ivs_g6_2_31 : List AQInterval := [⟨11, 268, 3, 4052578, 4500000, 66883046780, 66497980203, 0⟩]
private def mask_g6_2_31 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_31 : checkProfileCanon true 31 6 2 ivs_g6_2_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_31) (mask := mask_g6_2_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_2_32_11 : statsWU 250 82 41 = (370440, 53639859, 19672128, 9182651499) := by decide +kernel
private def ivs_g6_2_32 : List AQInterval := [⟨11, 267, 3, 4183649, 4500000, 23407070994, 23035932368, 0⟩]
private def mask_g6_2_32 (i : Nat) : Bool := (i == 11)
private def pSt_g6_2_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (370440, 53639859, 19672128, 9182651499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_2_32 : checkProfileCanon true 32 6 2 ivs_g6_2_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_2) (ySt := yStLit) (pSt := pSt_g6_2_32) (mask := mask_g6_2_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_2_11.symm)
    (by intro i hi; unfold mask_g6_2_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_2_32_11.symm)
    (by decide +kernel)

theorem groupHi_6_2_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 2 ivs = true := by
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
  | 29 => exact ⟨ivs_g6_2_29, hpr_g6_2_29⟩
  | 30 => exact ⟨ivs_g6_2_30, hpr_g6_2_30⟩
  | 31 => exact ⟨ivs_g6_2_31, hpr_g6_2_31⟩
  | 32 => exact ⟨ivs_g6_2_32, hpr_g6_2_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
