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

private def pB_g5_1_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1805 3650 5535) (quad 9221 12984 16824 22458)) (n (quad 28203 34059 41699 49481) (quad 57405 67100 76965 87000))) (n (n (quad 98790 110775 122955 136871) (quad 151004 165354 181418 197718)) (n (quad 214254 232479 250956 269685) (quad 290075 310730 331650 354200)))) (n (n (n (quad 377025 400125 424821 449799) (quad 475059 501878 528983 556374)) (n (quad 585284 614481 643965 674926) (quad 706173 737708 770677 803932))) (n (n (quad 837475 872410 907630 943139) (quad 979997 1017140 1054572 1093311)) (n (quad 1132334 1171647 1212224 1253085) (quad 1294236 1336609 1379265 1422212))))) (n (n (n (n (quad 1466338 1510747 1555447 1601284) (quad 1647403 1693814 1741319 1789106)) (n (quad 1837185 1886316 1935728 1985433) (quad 2036147 2087142 2138430 2190685))) (n (n (quad 2243220 2296049 2349802 2403835) (quad 2458162 2513371 2568859 2624642)) (n (quad 2681264 2738165 2795361 2853354) (quad 2911625 2970192 3029513 3089112)))) (n (n (n (quad 3149007 3209614 3270498 3331679) (quad 3393529 3455656 3518080 3581131)) (n (quad 3644458 3708083 3772292 3836777) (quad 3901560 3966885 4032485 4098384))) (n (n (quad 4164782 4231455 4298427 4365856) (quad 4433559 4501562 4569979 4638670)) (n (quad 4707661 4777024 4846660 4916597) (quad 4986863 5057402 5128242 5199369)))))) (n (n (n (n (n (quad 5270769 5342429 5414336 5486477) (quad 5558840 5631413 5704184 5777142)) (n (quad 5850276 5923575 5997029 6070628) (quad 6144362 6218222 6292199 6366284))) (n (n (quad 6440469 6514746 6589107 6663545) (quad 6738053 6812624 6887252 6961931)) (n (quad 7036655 7111419 7186218 7261047) (quad 7335902 7410779 7485674 7560584)))) (n (n (n (quad 7635506 7710437 7785375 7860318) (quad 7935264 8010212 8085161 8160110)) (n (quad 8235059 8310008 8384957 8459906) (quad 8534855 8609804 8684753 8759702))) (n (n (quad 8834651 8909600 8984549 9059498) (quad 9134447 9209396 9284345 9359294)) (n (quad 9434243 9509192 9584141 9659090) (quad 9734039 9808988 9883937 9958886))))) (n (n (n (n (quad 10033835 10108784 10183733 10258682) (quad 10333631 10408580 10483529 10558478)) (n (quad 10633427 10708376 10783325 10858274) (quad 10933223 11008172 11083121 11158070))) (n (n (quad 11233019 11307968 11382917 11457866) (quad 11532815 11607764 11682713 11757662)) (n (quad 11832611 11907560 11982509 12057458) (quad 12132407 12207356 12282305 12357254)))) (n (n (n (quad 12432203 12507152 12582101 12657050) (quad 12731999 12806948 12881897 12956846)) (n (quad 13031795 13106744 13181693 13256642) (quad 13331591 13406540 13481489 13556438))) (n (n (quad 13631387 13706336 13781285 13856234) (quad 13931183 14006132 14081081 14156030)) (n (quad 14230979 14305928 14380877 14455826) (quad 14530775 14605724 14680673 14755622))))))) (n (n (n (n (n (n (quad 14830571 14905520 14980469 15055418) (quad 15130367 15205316 15280265 15355214)) (n (quad 15430163 15505112 15580061 15655010) (quad 15729959 15804908 15879857 15954806))) (n (n (quad 16029755 16104704 16179653 16254602) (quad 16329551 16404500 16479449 16554398)) (n (quad 16629347 16704296 16779245 16854194) (quad 16929143 17004092 17079041 17153990)))) (n (n (n (quad 17228939 17303888 17378837 17453786) (quad 17528735 17603684 17678633 17753582)) (n (quad 17828531 17903480 17978429 18053378) (quad 18128327 18203276 18278225 18353174))) (n (n (quad 18428123 18503072 18578021 18652970) (quad 18727919 18802868 18877817 18952766)) (n (quad 19027715 19102664 19177613 19252562) (quad 19327511 19402460 19477409 19552358))))) (n (n (n (n (quad 19627307 19702256 19777205 19852154) (quad 19927103 20002052 20077001 20151950)) (n (quad 20226899 20301848 20376797 20451746) (quad 20526695 20601644 20676593 20751542))) (n (n (quad 20826491 20901440 20976389 21051338) (quad 21126287 21201236 21276185 21351134)) (n (quad 21426083 21501032 21575981 21650930) (quad 21725879 21800828 21875777 21950726)))) (n (n (n (quad 22025675 22100624 22175573 22250522) (quad 22325471 22400420 22475369 22550318)) (n (quad 22625267 22700216 22775165 22850114) (quad 22925063 23000012 23074961 23149910))) (n (n (quad 23224859 23299808 23374757 23449706) (quad 23524655 23599604 23674553 23749502)) (n (quad 23824451 23899400 23974349 24049298) (quad 24124247 24199196 24274145 24349094)))))) (n (n (n (n (n (quad 24424043 24498992 24573941 24648890) (quad 24723839 24798788 24873737 24948686)) (n (quad 25023635 25098584 25173533 25248482) (quad 25323431 25398380 25473329 25548278))) (n (n (quad 25623227 25698176 25773125 25848074) (quad 25923023 25997972 26072921 26147870)) (n (quad 26222819 26297768 26372717 26447666) (quad 26522615 26597564 26672513 26747462)))) (n (n (n (quad 26822411 26897360 26972309 27047258) (quad 27122207 27197156 27272105 27347054)) (n (quad 27422003 27496952 27571901 27646850) (quad 27721799 27796748 27871697 27946646))) (n (n (quad 28021595 28096544 28171493 28246442) (quad 28321391 28396340 28471289 28546238)) (n (quad 28621187 28696136 28771085 28846034) (quad 28920983 28995932 29070881 29145830))))) (n (n (n (n (quad 29220779 29295728 29370677 29445626) (quad 29520575 29595524 29670473 29745422)) (n (quad 29820371 29895320 29970269 30045218) (quad 30120167 30195116 30270065 30345014))) (n (n (quad 30419963 30494912 30569861 30644810) (quad 30719759 30794708 30869657 30944606)) (n (quad 31019555 31094504 31169453 31244402) (quad 31319351 31394300 31469249 31544198)))) (n (n (n (quad 31619147 31694096 31769045 31843994) (quad 31918943 31993892 32068841 32143790)) (n (quad 32218739 32293688 32368637 32443586) (quad 32518535 32593484 32668433 32743382))) (n (n (quad 32818331 32893280 32968229 33043178) (quad 33118127 33193076 33268025 33342974)) (n (quad 33417923 33492872 33567821 33642770) (quad 33717719 33792668 33867617 33942566))))))))
private def pT_g5_1_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76619 83132))) (n (n (quad 90045 97372 105128 113326) (quad 121981 131107 140718 150828)) (n (quad 161452 172603 184296 196545) (quad 209364 222767 236769 251383))))) (n (n (n (n (quad 266624 282506 299043 316249) (quad 334139 352726 372025 392050)) (n (quad 412815 434334 456622 479692) (quad 503559 528237 553740 580082))) (n (n (quad 607278 635341 664286 694127) (quad 724878 756553 789167 822733)) (n (quad 857266 892780 929289 966807) (quad 1005349 1044928 1085559 1127256)))) (n (n (n (quad 1170033 1213904 1258884 1304986) (quad 1352225 1400615 1450170 1500904)) (n (quad 1552832 1605967 1660324 1715917) (quad 1772760 1830867 1890253 1950931))) (n (n (quad 2012916 2076222 2140863 2206853) (quad 2274207 2342938 2413061 2484590)) (n (quad 2557539 2631922 2707754 2785048) (quad 2863819 2944081 3025848 3109134)))))) (n (n (n (n (n (quad 3193953 3280318 3368242 3457738) (quad 3548818 3641494 3735778 3831681)) (n (quad 3929214 4028388 4129213 4231699) (quad 4335856 4441693 4549219 4658443))) (n (n (quad 4769373 4882017 4996383 5112478) (quad 5230309 5349883 5471206 5594284)) (n (quad 5719123 5845728 5974104 6104256) (quad 6236188 6369904 6505408 6642703)))) (n (n (n (quad 6781792 6922678 7065363 7209849) (quad 7356138 7504231 7654129 7805833)) (n (quad 7959343 8114659 8271781 8430709) (quad 8591443 8753983 8918329 9084481))) (n (n (quad 9252439 9422203 9593773 9767149) (quad 9942331 10119319 10298113 10478713)) (n (quad 10661119 10845331 11031349 11219173) (quad 11408803 11600239 11793481 11988529))))) (n (n (n (n (quad 12185383 12384043 12584509 12786781) (quad 12990859 13196743 13404433 13613929)) (n (quad 13825231 14038339 14253253 14469973) (quad 14688499 14908831 15130969 15354913))) (n (n (quad 15580663 15808219 16037581 16268749) (quad 16501723 16736503 16973089 17211481)) (n (quad 17451679 17693683 17937493 18183109) (quad 18430531 18679759 18930793 19183633)))) (n (n (n (quad 19438279 19694731 19952989 20213053) (quad 20474923 20738599 21004081 21271369)) (n (quad 21540463 21811363 22084069 22358581) (quad 22634899 22913023 23192953 23474689))) (n (n (quad 23758231 24043579 24330733 24619693) (quad 24910459 25203031 25497409 25793593)) (n (quad 26091583 26391379 26692981 26996389) (quad 27301603 27608623 27917449 28228081))))))) (n (n (n (n (n (n (quad 28540519 28854763 29170813 29488669) (quad 29808331 30129799 30453073 30778153)) (n (quad 31105039 31433731 31764229 32096533) (quad 32430643 32766559 33104281 33443809))) (n (n (quad 33785143 34128283 34473229 34819981) (quad 35168539 35518903 35871073 36225049)) (n (quad 36580831 36938419 37297813 37659013) (quad 38022019 38386831 38753449 39121873)))) (n (n (n (quad 39492103 39864139 40237981 40613629) (quad 40991083 41370343 41751409 42134281)) (n (quad 42518959 42905443 43293733 43683829) (quad 44075731 44469439 44864953 45262273))) (n (n (quad 45661399 46062331 46465069 46869613) (quad 47275963 47684119 48094081 48505849)) (n (quad 48919423 49334803 49751989 50170981) (quad 50591779 51014383 51438793 51865009))))) (n (n (n (n (quad 52293031 52722859 53154493 53587933) (quad 54023179 54460231 54899089 55339753)) (n (quad 55782223 56226499 56672581 57120469) (quad 57570163 58021663 58474969 58930081))) (n (n (quad 59386999 59845723 60306253 60768589) (quad 61232731 61698679 62166433 62635993)) (n (quad 63107359 63580531 64055509 64532293) (quad 65010883 65491279 65973481 66457489)))) (n (n (n (quad 66943303 67430923 67920349 68411581) (quad 68904619 69399463 69896113 70394569)) (n (quad 70894831 71396899 71900773 72406453) (quad 72913939 73423231 73934329 74447233))) (n (n (quad 74961943 75478459 75996781 76516909) (quad 77038843 77562583 78088129 78615481)) (n (quad 79144639 79675603 80208373 80742949) (quad 81279331 81817519 82357513 82899313)))))) (n (n (n (n (n (quad 83442919 83988331 84535549 85084573) (quad 85635403 86188039 86742481 87298729)) (n (quad 87856783 88416643 88978309 89541781) (quad 90107059 90674143 91243033 91813729))) (n (n (quad 92386231 92960539 93536653 94114573) (quad 94694299 95275831 95859169 96444313)) (n (quad 97031263 97620019 98210581 98802949) (quad 99397123 99993103 100590889 101190481)))) (n (n (n (quad 101791879 102395083 103000093 103606909) (quad 104215531 104825959 105438193 106052233)) (n (quad 106668079 107285731 107905189 108526453) (quad 109149523 109774399 110401081 111029569))) (n (n (quad 111659863 112291963 112925869 113561581) (quad 114199099 114838423 115479553 116122489)) (n (quad 116767231 117413779 118062133 118712293) (quad 119364259 120018031 120673609 121330993))))) (n (n (n (n (quad 121990183 122651179 123313981 123978589) (quad 124645003 125313223 125983249 126655081)) (n (quad 127328719 128004163 128681413 129360469) (quad 130041331 130723999 131408473 132094753))) (n (n (quad 132782839 133472731 134164429 134857933) (quad 135553243 136250359 136949281 137650009)) (n (quad 138352543 139056883 139763029 140470981) (quad 141180739 141892303 142605673 143320849)))) (n (n (n (quad 144037831 144756619 145477213 146199613) (quad 146923819 147649831 148377649 149107273)) (n (quad 149838703 150571939 151306981 152043829) (quad 152782483 153522943 154265209 155009281))) (n (n (quad 155755159 156502843 157252333 158003629) (quad 158756731 159511639 160268353 161026873)) (n (quad 161787199 162549331 163313269 164079013) (quad 164846563 165615919 166387081 167160049))))))))
private theorem hpT_g5_1_11 : buildWUTables 83 42 = (pB_g5_1_11, pT_g5_1_11) := by decide +kernel
private def pTbl_g5_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 11 => (pB_g5_1_11, pT_g5_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g5_1_4_11 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) := by decide +kernel
private def ivs_g5_1_4 : List AQInterval := [⟨11, 235, 8, 517201, 714740, 48925228262, 47819992172, 0⟩, ⟨11, 237, 7, 714741, 1078962, 137237608789, 136274676952, 0⟩, ⟨11, 242, 6, 1078963, 1570679, 116990063438, 116209636868, 0⟩, ⟨11, 190, 0, 1570680, 4500000, 1014972000000, 1014871264029, 0⟩]
private def mask_g5_1_4 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (428925, 68249041, 23118907, 12940046287)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_4 : checkProfileCanon true 4 5 1 ivs_g5_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_4) (mask := mask_g5_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_4_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_5_11 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) := by decide +kernel
private def ivs_g5_1_5 : List AQInterval := [⟨11, 240, 7, 648272, 1048718, 140469567916, 139490088722, 0⟩, ⟨11, 241, 6, 1048719, 1464932, 179366003583, 178555623760, 0⟩, ⟨11, 235, 4, 1464933, 2195724, 372250725018, 371707611153, 0⟩, ⟨11, 172, 0, 2195725, 4500000, 0, 0, 0⟩]
private def mask_g5_1_5 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (427119, 67746973, 23019276, 12800471383)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_5 : checkProfileCanon true 5 5 1 ivs_g5_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_5) (mask := mask_g5_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_5_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_6_11 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) := by decide +kernel
private def ivs_g5_1_6 : List AQInterval := [⟨11, 245, 7, 779343, 1234832, 79589595115, 78626956264, 0⟩, ⟨11, 250, 6, 1234833, 1727580, 136369968026, 135549739427, 0⟩, ⟨11, 219, 2, 1727581, 3659056, 706095366533, 705773800106, 0⟩, ⟨11, 154, 0, 3659057, 4500000, 0, 0, 0⟩]
private def mask_g5_1_6 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (425313, 67246711, 22919645, 12661898809)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_6 : checkProfileCanon true 6 5 1 ivs_g5_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_6) (mask := mask_g5_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_6_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_7_11 : statsWU 275 83 42 = (423507, 66748255, 22820014, 12524324953) := by decide +kernel
private def ivs_g5_1_7 : List AQInterval := [⟨11, 253, 7, 910414, 1412121, 23337581490, 22375116525, 0⟩, ⟨11, 256, 6, 1412122, 1908345, 85801968026, 84986758301, 0⟩, ⟨11, 207, 1, 1908346, 4500000, 856283690331, 856075765551, 0⟩]
private def mask_g5_1_7 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (423507, 66748255, 22820014, 12524324953)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_7 : checkProfileCanon true 7 5 1 ivs_g5_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_7) (mask := mask_g5_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_8_11 : statsWU 274 83 42 = (421701, 66251605, 22720383, 12387746203) := by decide +kernel
private def ivs_g5_1_8 : List AQInterval := [⟨11, 252, 7, 1041485, 1255400, 20045595115, 19088866006, 0⟩, ⟨11, 251, 6, 1255401, 1764568, 72982027446, 72191679846, 0⟩, ⟨11, 255, 5, 1764569, 2344740, 169202341270, 168527031963, 0⟩, ⟨11, 187, 0, 2344741, 4500000, 0, 0, 0⟩]
private def mask_g5_1_8 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (421701, 66251605, 22720383, 12387746203)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_8 : checkProfileCanon true 8 5 1 ivs_g5_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_8) (mask := mask_g5_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_9_11 : statsWU 273 83 42 = (419895, 65756761, 22620752, 12252158947) := by decide +kernel
private def ivs_g5_1_9 : List AQInterval := [⟨11, 254, 6, 1172556, 1688229, 141989921144, 141150522606, 0⟩, ⟨11, 253, 5, 1688230, 2260953, 162422361181, 161755629456, 0⟩, ⟨11, 206, 1, 2260954, 4500000, 808319696400, 808118941440, 0⟩]
private def mask_g5_1_9 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (419895, 65756761, 22620752, 12252158947)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_9 : checkProfileCanon true 9 5 1 ivs_g5_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_9) (mask := mask_g5_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_10_11 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) := by decide +kernel
private def ivs_g5_1_10 : List AQInterval := [⟨11, 261, 6, 1303627, 1884292, 93561909531, 92722707111, 0⟩, ⟨11, 261, 5, 1884293, 2535261, 128786331351, 128111095489, 0⟩, ⟨11, 190, 0, 2535262, 4500000, 971628000000, 971531565921, 0⟩]
private def mask_g5_1_10 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (418089, 65263723, 22521121, 12117559573)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_10 : checkProfileCanon true 10 5 1 ivs_g5_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_10) (mask := mask_g5_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_11_11 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) := by decide +kernel
private def ivs_g5_1_11 : List AQInterval := [⟨11, 266, 6, 1434698, 2048192, 40853921144, 40024560354, 0⟩, ⟨11, 266, 5, 2048193, 2716273, 85442331351, 84771397381, 0⟩, ⟨11, 190, 0, 2716274, 4500000, 964404000000, 964308282903, 0⟩]
private def mask_g5_1_11 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (416283, 64772491, 22421490, 11983944469)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_11 : checkProfileCanon true 11 5 1 ivs_g5_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_11) (mask := mask_g5_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_12_11 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) := by decide +kernel
private def ivs_g5_1_12 : List AQInterval := [⟨11, 261, 6, 1565769, 1912336, 28941979844, 28137105220, 0⟩, ⟨11, 262, 5, 1912337, 2509417, 130802321459, 130122958385, 0⟩, ⟨11, 242, 3, 2509418, 3430967, 367627058875, 367216945171, 0⟩, ⟨11, 172, 0, 3430968, 4500000, 0, 0, 0⟩]
private def mask_g5_1_12 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (414477, 64283065, 22321859, 11851310023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_12 : checkProfileCanon true 12 5 1 ivs_g5_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_12) (mask := mask_g5_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_13_11 : statsWU 269 83 42 = (412671, 63795445, 22222228, 11719652623) := by decide +kernel
private def ivs_g5_1_13 : List AQInterval := [⟨11, 266, 6, 1696840, 1909673, 0, 0, 0⟩, ⟨11, 262, 5, 1909674, 2478054, 130010321459, 129331036991, 0⟩, ⟨11, 261, 4, 2478055, 3234202, 215394676984, 214848061579, 0⟩, ⟨11, 184, 0, 3234203, 4500000, 0, 0, 0⟩]
private def mask_g5_1_13 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (412671, 63795445, 22222228, 11719652623)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_13 : checkProfileCanon true 13 5 1 ivs_g5_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_13) (mask := mask_g5_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_14_11 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) := by decide +kernel
private def ivs_g5_1_14 : List AQInterval := [⟨11, 257, 5, 1827911, 2296853, 114686371170, 114028342876, 0⟩, ⟨11, 273, 5, 2296854, 2894030, 47210311595, 46535329019, 0⟩, ⟨11, 251, 3, 2894031, 3974208, 323995040744, 323582059509, 0⟩, ⟨11, 169, 0, 3974209, 4500000, 0, 0, 0⟩]
private def mask_g5_1_14 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (410865, 63309631, 22122597, 11588968657)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_14 : checkProfileCanon true 14 5 1 ivs_g5_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_14) (mask := mask_g5_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_15_11 : statsWU 267 83 42 = (409059, 62825623, 22022966, 11459254513) := by decide +kernel
private def ivs_g5_1_15 : List AQInterval := [⟨11, 266, 5, 1958982, 2467569, 138842282190, 138146531353, 0⟩, ⟨11, 258, 4, 2467570, 3070293, 203070700932, 202534816040, 0⟩, ⟨11, 231, 2, 3070294, 4500000, 510635382684, 510339627609, 0⟩]
private def mask_g5_1_15 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409059, 62825623, 22022966, 11459254513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_15 : checkProfileCanon true 15 5 1 ivs_g5_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_15) (mask := mask_g5_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_16_11 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) := by decide +kernel
private def ivs_g5_1_16 : List AQInterval := [⟨11, 273, 5, 2090053, 2674863, 100746262759, 100046578843, 0⟩, ⟨11, 265, 4, 2674864, 3372606, 178598676984, 178055713582, 0⟩, ⟨11, 213, 1, 3372607, 4500000, 727983694376, 727790109236, 0⟩]
private def mask_g5_1_16 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407253, 62343421, 21923335, 11330506579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_16 : checkProfileCanon true 16 5 1 ivs_g5_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_16) (mask := mask_g5_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_17_11 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) := by decide +kernel
private def ivs_g5_1_17 : List AQInterval := [⟨11, 277, 5, 2221124, 2853042, 54790272456, 54098999382, 0⟩, ⟨11, 272, 4, 2853043, 3656105, 154162653210, 153612676803, 0⟩, ⟨11, 193, 0, 3656106, 4500000, 949956000000, 949861716867, 0⟩]
private def mask_g5_1_17 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (405447, 61863025, 21823704, 11202721243)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_17 : checkProfileCanon true 17 5 1 ivs_g5_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_17) (mask := mask_g5_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_18_11 : statsWU 264 83 42 = (403641, 61384435, 21724073, 11075894893) := by decide +kernel
private def ivs_g5_1_18 : List AQInterval := [⟨11, 280, 5, 2352195, 2994332, 6150291959, 5471589096, 0⟩, ⟨11, 276, 4, 2994333, 3838501, 118042653210, 117496261713, 0⟩, ⟨11, 190, 0, 3838502, 4500000, 921060000000, 920968584795, 0⟩]
private def mask_g5_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (403641, 61384435, 21724073, 11075894893)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_18 : checkProfileCanon true 18 5 1 ivs_g5_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_18) (mask := mask_g5_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_19_11 : statsWU 263 83 42 = (401835, 60907651, 21624442, 10950023917) := by decide +kernel
private def ivs_g5_1_19 : List AQInterval := [⟨11, 278, 5, 2483266, 2891405, 0, 0, 0⟩, ⟨11, 273, 4, 2891406, 3721454, 105914676984, 105378927469, 0⟩, ⟨11, 235, 2, 3721455, 4500000, 434643390776, 434358390431, 0⟩]
private def mask_g5_1_19 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (401835, 60907651, 21624442, 10950023917)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_19 : checkProfileCanon true 19 5 1 ivs_g5_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_19) (mask := mask_g5_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_20_11 : statsWU 262 83 42 = (400029, 60432673, 21524811, 10825104703) := by decide +kernel
private def ivs_g5_1_20 : List AQInterval := [⟨11, 282, 5, 2614337, 2736501, 0, 0, 0⟩, ⟨11, 267, 4, 2736502, 3402679, 133586692932, 133054528327, 0⟩, ⟨11, 260, 3, 3402680, 4308520, 280143022694, 279727227920, 0⟩, ⟨11, 187, 0, 4308521, 4500000, 877716000000, 877628886687, 0⟩]
private def mask_g5_1_20 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (400029, 60432673, 21524811, 10825104703)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_20 : checkProfileCanon true 20 5 1 ivs_g5_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_20) (mask := mask_g5_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_21_11 : statsWU 261 83 42 = (398223, 59959501, 21425180, 10701133639) := by decide +kernel
private def ivs_g5_1_21 : List AQInterval := [⟨11, 267, 4, 2745408, 3363813, 133062692932, 132530580334, 0⟩, ⟨11, 284, 4, 3363814, 4167152, 45098653210, 44559501405, 0⟩, ⟨11, 217, 1, 4167153, 4500000, 649391696400, 649206715044, 0⟩]
private def mask_g5_1_21 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (398223, 59959501, 21425180, 10701133639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_21 : checkProfileCanon true 21 5 1 ivs_g5_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_21) (mask := mask_g5_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_22_11 : statsWU 260 83 42 = (396417, 59488135, 21325549, 10578107113) := by decide +kernel
private def ivs_g5_1_22 : List AQInterval := [⟨11, 273, 4, 2876479, 3627124, 104074676984, 103539110089, 0⟩, ⟨11, 264, 3, 3627125, 4500000, 212955034717, 212550681483, 0⟩]
private def mask_g5_1_22 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (396417, 59488135, 21325549, 10578107113)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_22 : checkProfileCanon true 22 5 1 ivs_g5_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_22) (mask := mask_g5_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_23_11 : statsWU 259 83 42 = (394611, 59018575, 21225918, 10456021513) := by decide +kernel
private def ivs_g5_1_23 : List AQInterval := [⟨11, 279, 4, 3007550, 3743922, 123338629646, 122782357613, 0⟩, ⟨11, 262, 3, 3743923, 4500000, 203511046780, 203112419874, 0⟩]
private def mask_g5_1_23 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (394611, 59018575, 21225918, 10456021513)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_23 : checkProfileCanon true 23 5 1 ivs_g5_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_23) (mask := mask_g5_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_24_11 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) := by decide +kernel
private def ivs_g5_1_24 : List AQInterval := [⟨11, 282, 4, 3138621, 3908071, 83958637475, 83409382020, 0⟩, ⟨11, 262, 3, 3908072, 4500000, 160671064932, 160283896240, 0⟩]
private def mask_g5_1_24 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (392805, 58550821, 21126287, 10334873227)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_24 : checkProfileCanon true 24 5 1 ivs_g5_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_24) (mask := mask_g5_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_25_11 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) := by decide +kernel
private def ivs_g5_1_25 : List AQInterval := [⟨11, 288, 4, 3269692, 4122140, 54318621844, 53766102652, 0⟩, ⟨11, 263, 3, 4122141, 4500000, 122511077060, 122132510564, 0⟩]
private def mask_g5_1_25 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (390999, 58084873, 21026656, 10214658643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_25 : checkProfileCanon true 25 5 1 ivs_g5_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_25) (mask := mask_g5_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_26_11 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) := by decide +kernel
private def ivs_g5_1_26 : List AQInterval := [⟨11, 288, 4, 3400763, 4059347, 52474621844, 51922285669, 0⟩, ⟨11, 262, 3, 4059348, 4500000, 117891083129, 117515384561, 0⟩]
private def mask_g5_1_26 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (389193, 57620731, 20927025, 10095374149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_26 : checkProfileCanon true 26 5 1 ivs_g5_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_26) (mask := mask_g5_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_27_11 : statsWU 255 83 42 = (387387, 57158395, 20827394, 9977016133) := by decide +kernel
private def ivs_g5_1_27 : List AQInterval := [⟨11, 291, 4, 3531834, 4216037, 13286629646, 12741280274, 0⟩, ⟨11, 264, 3, 4216038, 4500000, 84383089200, 84013126488, 0⟩]
private def mask_g5_1_27 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (387387, 57158395, 20827394, 9977016133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_27 : checkProfileCanon true 27 5 1 ivs_g5_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_27) (mask := mask_g5_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_28_11 : statsWU 254 83 42 = (385581, 56697865, 20727763, 9859580983) := by decide +kernel
private def ivs_g5_1_28 : List AQInterval := [⟨11, 291, 4, 3662905, 4177882, 0, 0, 0⟩, ⟨11, 264, 3, 4177883, 4500000, 84383089200, 84013126488, 0⟩]
private def mask_g5_1_28 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (385581, 56697865, 20727763, 9859580983)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_28 : checkProfileCanon true 28 5 1 ivs_g5_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_28) (mask := mask_g5_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_29_11 : statsWU 253 83 42 = (383775, 56239141, 20628132, 9743065087) := by decide +kernel
private def ivs_g5_1_29 : List AQInterval := [⟨11, 290, 4, 3793976, 3983472, 0, 0, 0⟩, ⟨11, 266, 3, 3983473, 4500000, 136079058875, 135691926310, 0⟩]
private def mask_g5_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (383775, 56239141, 20628132, 9743065087)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_29 : checkProfileCanon true 29 5 1 ivs_g5_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_29) (mask := mask_g5_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_30_11 : statsWU 252 83 42 = (381969, 55782223, 20528501, 9627464833) := by decide +kernel
private def ivs_g5_1_30 : List AQInterval := [⟨11, 268, 3, 3925047, 4500000, 186415028700, 186010920812, 0⟩]
private def mask_g5_1_30 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (381969, 55782223, 20528501, 9627464833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_30 : checkProfileCanon true 30 5 1 ivs_g5_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_30) (mask := mask_g5_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_31_11 : statsWU 251 83 42 = (380163, 55327111, 20428870, 9512776609) := by decide +kernel
private def ivs_g5_1_31 : List AQInterval := [⟨11, 265, 3, 4056118, 4500000, 131239064932, 130854817366, 0⟩]
private def mask_g5_1_31 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (380163, 55327111, 20428870, 9512776609)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_31 : checkProfileCanon true 31 5 1 ivs_g5_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_31) (mask := mask_g5_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g5_1_32_11 : statsWU 250 83 42 = (378357, 54873805, 20329239, 9398996803) := by decide +kernel
private def ivs_g5_1_32 : List AQInterval := [⟨11, 267, 3, 4187189, 4500000, 97867070994, 97488542213, 0⟩]
private def mask_g5_1_32 (i : Nat) : Bool := (i == 11)
private def pSt_g5_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (378357, 54873805, 20329239, 9398996803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g5_1_32 : checkProfileCanon true 32 5 1 ivs_g5_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g5_1) (ySt := yStLit) (pSt := pSt_g5_1_32) (mask := mask_g5_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g5_1_11.symm)
    (by intro i hi; unfold mask_g5_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g5_1_32_11.symm)
    (by decide +kernel)

theorem groupHi_5_1_ok (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 5 1 ivs = true := by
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
  | 29 => exact ⟨ivs_g5_1_29, hpr_g5_1_29⟩
  | 30 => exact ⟨ivs_g5_1_30, hpr_g5_1_30⟩
  | 31 => exact ⟨ivs_g5_1_31, hpr_g5_1_31⟩
  | 32 => exact ⟨ivs_g5_1_32, hpr_g5_1_32⟩
  | _ + 33 => omega

private def pB_g6_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 2015 4070 6170) (quad 10276 14464 18735 25004)) (n (quad 31391 37899 46392 55038) (quad 63839 74610 85566 96708))) (n (n (quad 109802 123110 136632 152085) (quad 167778 183710 201549 219651)) (n (quad 238014 258257 278783 299589) (quad 322245 345201 368453 393522)))) (n (n (n (quad 418905 444597 472070 499868) (quad 527985 557844 588036 618554)) (n (quad 650772 683328 716214 750756) (quad 785639 820856 857683 894855))) (n (n (quad 932362 971435 1010853 1050610) (quad 1091884 1133507 1175467 1218900)) (n (quad 1262680 1306801 1352345 1398240) (quad 1444474 1492087 1540049 1588354))))) (n (n (n (n (quad 1637988 1687975 1738303 1789916) (quad 1841880 1894189 1947733 2001632)) (n (quad 2055874 2111307 2167093 2223226) (quad 2280500 2338131 2396107 2455180))) (n (n (quad 2514608 2574385 2635209 2696392) (quad 2757922 2820455 2883345 2946586)) (n (quad 3010780 3075335 3140239 3206052) (quad 3272224 3338749 3406133 3473880)))) (n (n (n (quad 3541978 3610891 3680165 3749794) (quad 3820188 3890947 3962059 4033892)) (n (quad 4106088 4178641 4251865 4325456) (quad 4399402 4473975 4548913 4624210))) (n (n (quad 4700084 4776327 4852927 4930060) (quad 5007560 5085421 5163765 5242480)) (n (quad 5321554 5401067 5480949 5561194) (quad 5641828 5722835 5804203 5885916)))))) (n (n (n (n (n (quad 5968001 6050403 6133149 6216224) (quad 6299615 6383307 6467328 6551622)) (n (quad 6636217 6721099 6806254 6891669) (quad 6977331 7063227 7149345 7235673))) (n (n (quad 7322199 7408912 7495801 7582855) (quad 7670064 7757418 7844907 7932522)) (n (quad 8020254 8108094 8196034 8284066) (quad 8372182 8460375 8548638 8636964)))) (n (n (n (quad 8725347 8813781 8902260 8990779) (quad 9079333 9167917 9256527 9345159)) (n (quad 9433809 9522474 9611151 9699837) (quad 9788530 9877228 9965929 10054632))) (n (n (quad 10143336 10232040 10320744 10409448) (quad 10498152 10586856 10675560 10764264)) (n (quad 10852968 10941672 11030376 11119080) (quad 11207784 11296488 11385192 11473896))))) (n (n (n (n (quad 11562600 11651304 11740008 11828712) (quad 11917416 12006120 12094824 12183528)) (n (quad 12272232 12360936 12449640 12538344) (quad 12627048 12715752 12804456 12893160))) (n (n (quad 12981864 13070568 13159272 13247976) (quad 13336680 13425384 13514088 13602792)) (n (quad 13691496 13780200 13868904 13957608) (quad 14046312 14135016 14223720 14312424)))) (n (n (n (quad 14401128 14489832 14578536 14667240) (quad 14755944 14844648 14933352 15022056)) (n (quad 15110760 15199464 15288168 15376872) (quad 15465576 15554280 15642984 15731688))) (n (n (quad 15820392 15909096 15997800 16086504) (quad 16175208 16263912 16352616 16441320)) (n (quad 16530024 16618728 16707432 16796136) (quad 16884840 16973544 17062248 17150952))))))) (n (n (n (n (n (n (quad 17239656 17328360 17417064 17505768) (quad 17594472 17683176 17771880 17860584)) (n (quad 17949288 18037992 18126696 18215400) (quad 18304104 18392808 18481512 18570216))) (n (n (quad 18658920 18747624 18836328 18925032) (quad 19013736 19102440 19191144 19279848)) (n (quad 19368552 19457256 19545960 19634664) (quad 19723368 19812072 19900776 19989480)))) (n (n (n (quad 20078184 20166888 20255592 20344296) (quad 20433000 20521704 20610408 20699112)) (n (quad 20787816 20876520 20965224 21053928) (quad 21142632 21231336 21320040 21408744))) (n (n (quad 21497448 21586152 21674856 21763560) (quad 21852264 21940968 22029672 22118376)) (n (quad 22207080 22295784 22384488 22473192) (quad 22561896 22650600 22739304 22828008))))) (n (n (n (n (quad 22916712 23005416 23094120 23182824) (quad 23271528 23360232 23448936 23537640)) (n (quad 23626344 23715048 23803752 23892456) (quad 23981160 24069864 24158568 24247272))) (n (n (quad 24335976 24424680 24513384 24602088) (quad 24690792 24779496 24868200 24956904)) (n (quad 25045608 25134312 25223016 25311720) (quad 25400424 25489128 25577832 25666536)))) (n (n (n (quad 25755240 25843944 25932648 26021352) (quad 26110056 26198760 26287464 26376168)) (n (quad 26464872 26553576 26642280 26730984) (quad 26819688 26908392 26997096 27085800))) (n (n (quad 27174504 27263208 27351912 27440616) (quad 27529320 27618024 27706728 27795432)) (n (quad 27884136 27972840 28061544 28150248) (quad 28238952 28327656 28416360 28505064)))))) (n (n (n (n (n (quad 28593768 28682472 28771176 28859880) (quad 28948584 29037288 29125992 29214696)) (n (quad 29303400 29392104 29480808 29569512) (quad 29658216 29746920 29835624 29924328))) (n (n (quad 30013032 30101736 30190440 30279144) (quad 30367848 30456552 30545256 30633960)) (n (quad 30722664 30811368 30900072 30988776) (quad 31077480 31166184 31254888 31343592)))) (n (n (n (quad 31432296 31521000 31609704 31698408) (quad 31787112 31875816 31964520 32053224)) (n (quad 32141928 32230632 32319336 32408040) (quad 32496744 32585448 32674152 32762856))) (n (n (quad 32851560 32940264 33028968 33117672) (quad 33206376 33295080 33383784 33472488)) (n (quad 33561192 33649896 33738600 33827304) (quad 33916008 34004712 34093416 34182120))))) (n (n (n (n (quad 34270824 34359528 34448232 34536936) (quad 34625640 34714344 34803048 34891752)) (n (quad 34980456 35069160 35157864 35246568) (quad 35335272 35423976 35512680 35601384))) (n (n (quad 35690088 35778792 35867496 35956200) (quad 36044904 36133608 36222312 36311016)) (n (quad 36399720 36488424 36577128 36665832) (quad 36754536 36843240 36931944 37020648)))) (n (n (n (quad 37109352 37198056 37286760 37375464) (quad 37464168 37552872 37641576 37730280)) (n (quad 37818984 37907688 37996392 38085096) (quad 38173800 38262504 38351208 38439912))) (n (n (quad 38528616 38617320 38706024 38794728) (quad 38883432 38972136 39060840 39149544)) (n (quad 39238248 39326952 39415656 39504360) (quad 39593064 39681768 39770472 39859176))))))))
private def pT_g6_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140798 150937)) (n (quad 161598 172793 184540 196851) (quad 209744 223231 237330 252053))))) (n (n (n (n (quad 267418 283437 300128 317503) (quad 335580 354371 373894 394161)) (n (quad 415190 436993 459588 482987) (quad 507208 532263 558170 584941))) (n (n (quad 612594 641141 670600 700983) (quad 732308 764587 797838 832073)) (n (quad 867310 903561 940844 979171) (quad 1018560 1059023 1100578 1143237)))) (n (n (n (quad 1187018 1231933 1278000 1325231) (quad 1373644 1423251 1474070 1526113)) (n (quad 1579398 1633937 1689748 1746843) (quad 1805240 1864951 1925994 1988381))) (n (n (quad 2052130 2117253 2183768 2251687) (quad 2321028 2391803 2464030 2537721)) (n (quad 2612894 2689561 2767740 2847443) (quad 2928688 3011487 3095858 3181813)))))) (n (n (n (n (n (quad 3269369 3358539 3449339 3541782) (quad 3635884 3731658 3829119 3928281)) (n (quad 4029158 4131764 4236113 4342218) (quad 4450092 4559748 4671198 4784454))) (n (n (quad 4899528 5016431 5135174 5255768) (quad 5378223 5502549 5628756 5756853)) (n (quad 5886849 6018753 6152573 6288317) (quad 6425993 6565608 6707169 6850683)))) (n (n (n (quad 6996156 7143594 7293003 7444388) (quad 7597754 7753106 7910448 8069784)) (n (quad 8231118 8394453 8559792 8727138) (quad 8896493 9067859 9241238 9416631))) (n (n (quad 9594039 9773463 9954903 10138359) (quad 10323831 10511319 10700823 10892343)) (n (quad 11085879 11281431 11478999 11678583) (quad 11880183 12083799 12289431 12497079))))) (n (n (n (n (quad 12706743 12918423 13132119 13347831) (quad 13565559 13785303 14007063 14230839)) (n (quad 14456631 14684439 14914263 15146103) (quad 15379959 15615831 15853719 16093623))) (n (n (quad 16335543 16579479 16825431 17073399) (quad 17323383 17575383 17829399 18085431)) (n (quad 18343479 18603543 18865623 19129719) (quad 19395831 19663959 19934103 20206263)))) (n (n (n (quad 20480439 20756631 21034839 21315063) (quad 21597303 21881559 22167831 22456119)) (n (quad 22746423 23038743 23333079 23629431) (quad 23927799 24228183 24530583 24834999))) (n (n (quad 25141431 25449879 25760343 26072823) (quad 26387319 26703831 27022359 27342903)) (n (quad 27665463 27990039 28316631 28645239) (quad 28975863 29308503 29643159 29979831))))))) (n (n (n (n (n (n (quad 30318519 30659223 31001943 31346679) (quad 31693431 32042199 32392983 32745783)) (n (quad 33100599 33457431 33816279 34177143) (quad 34540023 34904919 35271831 35640759))) (n (n (quad 36011703 36384663 36759639 37136631) (quad 37515639 37896663 38279703 38664759)) (n (quad 39051831 39440919 39832023 40225143) (quad 40620279 41017431 41416599 41817783)))) (n (n (n (quad 42220983 42626199 43033431 43442679) (quad 43853943 44267223 44682519 45099831)) (n (quad 45519159 45940503 46363863 46789239) (quad 47216631 47646039 48077463 48510903))) (n (n (quad 48946359 49383831 49823319 50264823) (quad 50708343 51153879 51601431 52050999)) (n (quad 52502583 52956183 53411799 53869431) (quad 54329079 54790743 55254423 55720119))))) (n (n (n (n (quad 56187831 56657559 57129303 57603063) (quad 58078839 58556631 59036439 59518263)) (n (quad 60002103 60487959 60975831 61465719) (quad 61957623 62451543 62947479 63445431))) (n (n (quad 63945399 64447383 64951383 65457399) (quad 65965431 66475479 66987543 67501623)) (n (quad 68017719 68535831 69055959 69578103) (quad 70102263 70628439 71156631 71686839)))) (n (n (n (quad 72219063 72753303 73289559 73827831) (quad 74368119 74910423 75454743 76001079)) (n (quad 76549431 77099799 77652183 78206583) (quad 78762999 79321431 79881879 80444343))) (n (n (quad 81008823 81575319 82143831 82714359) (quad 83286903 83861463 84438039 85016631)) (n (quad 85597239 86179863 86764503 87351159) (quad 87939831 88530519 89123223 89717943)))))) (n (n (n (n (n (quad 90314679 90913431 91514199 92116983) (quad 92721783 93328599 93937431 94548279)) (n (quad 95161143 95776023 96392919 97011831) (quad 97632759 98255703 98880663 99507639))) (n (n (quad 100136631 100767639 101400663 102035703) (quad 102672759 103311831 103952919 104596023)) (n (quad 105241143 105888279 106537431 107188599) (quad 107841783 108496983 109154199 109813431)))) (n (n (n (quad 110474679 111137943 111803223 112470519) (quad 113139831 113811159 114484503 115159863)) (n (quad 115837239 116516631 117198039 117881463) (quad 118566903 119254359 119943831 120635319))) (n (n (quad 121328823 122024343 122721879 123421431) (quad 124122999 124826583 125532183 126239799)) (n (quad 126949431 127661079 128374743 129090423) (quad 129808119 130527831 131249559 131973303))))) (n (n (n (n (quad 132699063 133426839 134156631 134888439) (quad 135622263 136358103 137095959 137835831)) (n (quad 138577719 139321623 140067543 140815479) (quad 141565431 142317399 143071383 143827383))) (n (n (quad 144585399 145345431 146107479 146871543) (quad 147637623 148405719 149175831 149947959)) (n (quad 150722103 151498263 152276439 153056631) (quad 153838839 154623063 155409303 156197559)))) (n (n (n (quad 156987831 157780119 158574423 159370743) (quad 160169079 160969431 161771799 162576183)) (n (quad 163382583 164190999 165001431 165813879) (quad 166628343 167444823 168263319 169083831))) (n (n (quad 169906359 170730903 171557463 172386039) (quad 173216631 174049239 174883863 175720503)) (n (quad 176559159 177399831 178242519 179087223) (quad 179933943 180782679 181633431 182486199))))))))
private theorem hpT_g6_1_10 : buildWUTables 88 41 = (pB_g6_1_10, pT_g6_1_10) := by decide +kernel
private def pB_g6_1_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1763 3566 5408) (quad 9009 12687 16440 21945)) (n (quad 27561 33285 40751 48359) (quad 56105 65580 75225 85035))) (n (n (quad 96558 108276 120183 133784) (quad 147602 161630 177330 193266)) (n (quad 209430 227241 245304 263610) (quad 283535 303725 324170 346203)))) (n (n (n (quad 368511 391083 415209 439617) (quad 464295 490490 516971 543725)) (n (quad 571956 600474 629265 659491) (quad 690004 720790 752969 785435))) (n (n (quad 818174 852264 886641 921291) (quad 957250 993496 1030015 1067801)) (n (quad 1105874 1144220 1183791 1223649) (quad 1263780 1305094 1346695 1388569))))) (n (n (n (n (quad 1431584 1474886 1518461 1563135) (quad 1608096 1653330 1699621 1746199)) (n (quad 1793050 1840916 1889069 1937495) (quad 1986894 2036580 2086539 2137429))) (n (n (quad 2188606 2240056 2292395 2345021) (quad 2397920 2451666 2505699 2560005)) (n (quad 2615116 2670514 2726185 2782619) (quad 2839340 2896334 2954049 3012051)))) (n (n (n (quad 3070326 3129280 3188521 3248035) (quad 3308186 3368624 3429335 3490641)) (n (quad 3552234 3614100 3676519 3739225) (quad 3802204 3865694 3929471 3993521))) (n (n (quad 4058040 4122846 4187925 4253431) (quad 4319224 4385290 4451741 4518479)) (n (quad 4585490 4652844 4720485 4788399) (quad 4856614 4925116 4993891 5062926)))))) (n (n (n (n (n (quad 5132208 5201724 5271462 5341410) (quad 5411556 5481889 5552398 5623072)) (n (quad 5693901 5764875 5835984 5907219) (quad 5978571 6050031 6121591 6193243))) (n (n (quad 6264979 6336792 6408675 6480621) (quad 6552624 6624678 6696777 6768916)) (n (quad 6841090 6913294 6985524 7057776) (quad 7130046 7202331 7274628 7346934)))) (n (n (n (quad 7419247 7491565 7563886 7636209) (quad 7708533 7780857 7853181 7925505)) (n (quad 7997829 8070153 8142477 8214801) (quad 8287125 8359449 8431773 8504097))) (n (n (quad 8576421 8648745 8721069 8793393) (quad 8865717 8938041 9010365 9082689)) (n (quad 9155013 9227337 9299661 9371985) (quad 9444309 9516633 9588957 9661281))))) (n (n (n (n (quad 9733605 9805929 9878253 9950577) (quad 10022901 10095225 10167549 10239873)) (n (quad 10312197 10384521 10456845 10529169) (quad 10601493 10673817 10746141 10818465))) (n (n (quad 10890789 10963113 11035437 11107761) (quad 11180085 11252409 11324733 11397057)) (n (quad 11469381 11541705 11614029 11686353) (quad 11758677 11831001 11903325 11975649)))) (n (n (n (quad 12047973 12120297 12192621 12264945) (quad 12337269 12409593 12481917 12554241)) (n (quad 12626565 12698889 12771213 12843537) (quad 12915861 12988185 13060509 13132833))) (n (n (quad 13205157 13277481 13349805 13422129) (quad 13494453 13566777 13639101 13711425)) (n (quad 13783749 13856073 13928397 14000721) (quad 14073045 14145369 14217693 14290017))))))) (n (n (n (n (n (n (quad 14362341 14434665 14506989 14579313) (quad 14651637 14723961 14796285 14868609)) (n (quad 14940933 15013257 15085581 15157905) (quad 15230229 15302553 15374877 15447201))) (n (n (quad 15519525 15591849 15664173 15736497) (quad 15808821 15881145 15953469 16025793)) (n (quad 16098117 16170441 16242765 16315089) (quad 16387413 16459737 16532061 16604385)))) (n (n (n (quad 16676709 16749033 16821357 16893681) (quad 16966005 17038329 17110653 17182977)) (n (quad 17255301 17327625 17399949 17472273) (quad 17544597 17616921 17689245 17761569))) (n (n (quad 17833893 17906217 17978541 18050865) (quad 18123189 18195513 18267837 18340161)) (n (quad 18412485 18484809 18557133 18629457) (quad 18701781 18774105 18846429 18918753))))) (n (n (n (n (quad 18991077 19063401 19135725 19208049) (quad 19280373 19352697 19425021 19497345)) (n (quad 19569669 19641993 19714317 19786641) (quad 19858965 19931289 20003613 20075937))) (n (n (quad 20148261 20220585 20292909 20365233) (quad 20437557 20509881 20582205 20654529)) (n (quad 20726853 20799177 20871501 20943825) (quad 21016149 21088473 21160797 21233121)))) (n (n (n (quad 21305445 21377769 21450093 21522417) (quad 21594741 21667065 21739389 21811713)) (n (quad 21884037 21956361 22028685 22101009) (quad 22173333 22245657 22317981 22390305))) (n (n (quad 22462629 22534953 22607277 22679601) (quad 22751925 22824249 22896573 22968897)) (n (quad 23041221 23113545 23185869 23258193) (quad 23330517 23402841 23475165 23547489)))))) (n (n (n (n (n (quad 23619813 23692137 23764461 23836785) (quad 23909109 23981433 24053757 24126081)) (n (quad 24198405 24270729 24343053 24415377) (quad 24487701 24560025 24632349 24704673))) (n (n (quad 24776997 24849321 24921645 24993969) (quad 25066293 25138617 25210941 25283265)) (n (quad 25355589 25427913 25500237 25572561) (quad 25644885 25717209 25789533 25861857)))) (n (n (n (quad 25934181 26006505 26078829 26151153) (quad 26223477 26295801 26368125 26440449)) (n (quad 26512773 26585097 26657421 26729745) (quad 26802069 26874393 26946717 27019041))) (n (n (quad 27091365 27163689 27236013 27308337) (quad 27380661 27452985 27525309 27597633)) (n (quad 27669957 27742281 27814605 27886929) (quad 27959253 28031577 28103901 28176225))))) (n (n (n (n (quad 28248549 28320873 28393197 28465521) (quad 28537845 28610169 28682493 28754817)) (n (quad 28827141 28899465 28971789 29044113) (quad 29116437 29188761 29261085 29333409))) (n (n (quad 29405733 29478057 29550381 29622705) (quad 29695029 29767353 29839677 29912001)) (n (quad 29984325 30056649 30128973 30201297) (quad 30273621 30345945 30418269 30490593)))) (n (n (n (quad 30562917 30635241 30707565 30779889) (quad 30852213 30924537 30996861 31069185)) (n (quad 31141509 31213833 31286157 31358481) (quad 31430805 31503129 31575453 31647777))) (n (n (quad 31720101 31792425 31864749 31937073) (quad 32009397 32081721 32154045 32226369)) (n (quad 32298693 32371017 32443341 32515665) (quad 32587989 32660313 32732637 32804961))))))))
private def pT_g6_1_11 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64736 70490 76615 83125))) (n (n (quad 90034 97356 105105 113295) (quad 121940 131054 140651 150745)) (n (quad 161350 172480 184149 196371) (quad 209160 222530 236495 251069))))) (n (n (n (n (quad 266266 282100 298585 315735) (quad 333564 352086 371315 391265)) (n (quad 411950 433384 455581 478555) (quad 502320 526890 552279 578501))) (n (n (quad 605570 633500 662305 691999) (quad 722596 754110 786555 819945)) (n (quad 854294 889616 925925 963235) (quad 1001560 1040914 1081311 1122765)))) (n (n (n (quad 1165290 1208900 1253609 1299431) (quad 1346380 1394470 1443715 1494129)) (n (quad 1545726 1598520 1652525 1707755) (quad 1764224 1821946 1880935 1941205))) (n (n (quad 2002770 2065644 2129841 2195375) (quad 2262260 2330510 2400139 2471161)) (n (quad 2543590 2617440 2692725 2769459) (quad 2847656 2927330 3008495 3091164)))))) (n (n (n (n (n (quad 3175350 3261066 3348324 3437136) (quad 3527514 3619469 3713012 3808154)) (n (quad 3904905 4003275 4103274 4204911) (quad 4308195 4413135 4519739 4628015))) (n (n (quad 4737971 4849614 4962951 5077989) (quad 5194734 5313192 5433369 5555270)) (n (quad 5678900 5804264 5931366 6060210) (quad 6190800 6323139 6457230 6593076)))) (n (n (n (quad 6730679 6870041 7011164 7154049) (quad 7298697 7445109 7593285 7743225)) (n (quad 7894929 8048397 8203629 8360625) (quad 8519385 8679909 8842197 9006249))) (n (n (quad 9172065 9339645 9508989 9680097) (quad 9852969 10027605 10204005 10382169)) (n (quad 10562097 10743789 10927245 11112465) (quad 11299449 11488197 11678709 11870985))))) (n (n (n (n (quad 12065025 12260829 12458397 12657729) (quad 12858825 13061685 13266309 13472697)) (n (quad 13680849 13890765 14102445 14315889) (quad 14531097 14748069 14966805 15187305))) (n (n (quad 15409569 15633597 15859389 16086945) (quad 16316265 16547349 16780197 17014809)) (n (quad 17251185 17489325 17729229 17970897) (quad 18214329 18459525 18706485 18955209)))) (n (n (n (quad 19205697 19457949 19711965 19967745) (quad 20225289 20484597 20745669 21008505)) (n (quad 21273105 21539469 21807597 22077489) (quad 22349145 22622565 22897749 23174697))) (n (n (quad 23453409 23733885 24016125 24300129) (quad 24585897 24873429 25162725 25453785)) (n (quad 25746609 26041197 26337549 26635665) (quad 26935545 27237189 27540597 27845769))))))) (n (n (n (n (n (n (quad 28152705 28461405 28771869 29084097) (quad 29398089 29713845 30031365 30350649)) (n (quad 30671697 30994509 31319085 31645425) (quad 31973529 32303397 32635029 32968425))) (n (n (quad 33303585 33640509 33979197 34319649) (quad 34661865 35005845 35351589 35699097)) (n (quad 36048369 36399405 36752205 37106769) (quad 37463097 37821189 38181045 38542665)))) (n (n (n (quad 38906049 39271197 39638109 40006785) (quad 40377225 40749429 41123397 41499129)) (n (quad 41876625 42255885 42636909 43019697) (quad 43404249 43790565 44178645 44568489))) (n (n (quad 44960097 45353469 45748605 46145505) (quad 46544169 46944597 47346789 47750745)) (n (quad 48156465 48563949 48973197 49384209) (quad 49796985 50211525 50627829 51045897))))) (n (n (n (n (quad 51465729 51887325 52310685 52735809) (quad 53162697 53591349 54021765 54453945)) (n (quad 54887889 55323597 55761069 56200305) (quad 56641305 57084069 57528597 57974889))) (n (n (quad 58422945 58872765 59324349 59777697) (quad 60232809 60689685 61148325 61608729)) (n (quad 62070897 62534829 63000525 63467985) (quad 63937209 64408197 64880949 65355465)))) (n (n (n (quad 65831745 66309789 66789597 67271169) (quad 67754505 68239605 68726469 69215097)) (n (quad 69705489 70197645 70691565 71187249) (quad 71684697 72183909 72684885 73187625))) (n (n (quad 73692129 74198397 74706429 75216225) (quad 75727785 76241109 76756197 77273049)) (n (quad 77791665 78312045 78834189 79358097) (quad 79883769 80411205 80940405 81471369)))))) (n (n (n (n (n (quad 82004097 82538589 83074845 83612865) (quad 84152649 84694197 85237509 85782585)) (n (quad 86329425 86878029 87428397 87980529) (quad 88534425 89090085 89647509 90206697))) (n (n (quad 90767649 91330365 91894845 92461089) (quad 93029097 93598869 94170405 94743705)) (n (quad 95318769 95895597 96474189 97054545) (quad 97636665 98220549 98806197 99393609)))) (n (n (n (quad 99982785 100573725 101166429 101760897) (quad 102357129 102955125 103554885 104156409)) (n (quad 104759697 105364749 105971565 106580145) (quad 107190489 107802597 108416469 109032105))) (n (n (quad 109649505 110268669 110889597 111512289) (quad 112136745 112762965 113390949 114020697)) (n (quad 114652209 115285485 115920525 116557329) (quad 117195897 117836229 118478325 119122185))))) (n (n (n (n (quad 119767809 120415197 121064349 121715265) (quad 122367945 123022389 123678597 124336569)) (n (quad 124996305 125657805 126321069 126986097) (quad 127652889 128321445 128991765 129663849))) (n (n (quad 130337697 131013309 131690685 132369825) (quad 133050729 133733397 134417829 135104025)) (n (quad 135791985 136481709 137173197 137866449) (quad 138561465 139258245 139956789 140657097)))) (n (n (n (quad 141359169 142063005 142768605 143475969) (quad 144185097 144895989 145608645 146323065)) (n (quad 147039249 147757197 148476909 149198385) (quad 149921625 150646629 151373397 152101929))) (n (n (quad 152832225 153564285 154298109 155033697) (quad 155771049 156510165 157251045 157993689)) (n (quad 158738097 159484269 160232205 160981905) (quad 161733369 162486597 163241589 163998345))))))))
private theorem hpT_g6_1_11 : buildWUTables 82 42 = (pB_g6_1_11, pT_g6_1_11) := by decide +kernel
private def pTbl_g6_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g6_1_10, pT_g6_1_10)
  | 11 => (pB_g6_1_11, pT_g6_1_11)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g6_1_5_11 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) := by decide +kernel
private def ivs_g6_1_5 : List AQInterval := [⟨11, 236, 6, 644732, 1151957, 121281921144, 120444577875, 0⟩, ⟨11, 238, 5, 1151958, 1700008, 154714361181, 154048394475, 0⟩, ⟨11, 219, 2, 1700009, 3575476, 641331366533, 641016227933, 0⟩, ⟨11, 154, 0, 3575477, 4500000, 0, 0, 0⟩]
private def mask_g6_1_5 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (418068, 66213651, 22268043, 12505022019)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_5 : checkProfileCanon true 5 6 1 ivs_g6_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_5) (mask := mask_g6_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_5_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_6_11 : statsWU 276 82 42 = (416304, 65725023, 22171898, 12369672063) := by decide +kernel
private def ivs_g6_1_6 : List AQInterval := [⟨11, 244, 6, 775803, 1341887, 74557897965, 73715989990, 0⟩, ⟨11, 246, 5, 1341888, 1977787, 119446331351, 118772022484, 0⟩, ⟨11, 193, 0, 1977788, 4500000, 994896000000, 994797256572, 0⟩]
private def mask_g6_1_6 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (416304, 65725023, 22171898, 12369672063)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_6 : checkProfileCanon true 6 6 1 ivs_g6_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_6) (mask := mask_g6_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_6_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_7_11 : statsWU 275 82 42 = (414540, 65238159, 22075753, 12235297599) := by decide +kernel
private def ivs_g6_1_7 : List AQInterval := [⟨11, 248, 6, 906874, 1494370, 22497921144, 21670382187, 0⟩, ⟨11, 250, 5, 1494371, 2130716, 74714341270, 74048409897, 0⟩, ⟨11, 193, 0, 2130717, 4500000, 994896000000, 994797256572, 0⟩]
private def mask_g6_1_7 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (414540, 65238159, 22075753, 12235297599)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_7 : checkProfileCanon true 7 6 1 ivs_g6_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_7) (mask := mask_g6_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_7_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_8_11 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := by decide +kernel
private def ivs_g6_1_8 : List AQInterval := [⟨11, 244, 6, 1037945, 1357830, 16321968026, 15513654191, 0⟩, ⟨11, 247, 5, 1357831, 1951447, 120982321459, 120303933020, 0⟩, ⟨11, 249, 4, 1951448, 2693785, 211354676984, 210808462549, 0⟩, ⟨11, 178, 0, 2693786, 4500000, 0, 0, 0⟩]
private def mask_g6_1_8 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (412776, 64753059, 21979608, 12101895099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_8 : checkProfileCanon true 8 6 1 ivs_g6_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_8) (mask := mask_g6_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_8_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_9_11 : statsWU 273 82 42 = (411012, 64269723, 21883463, 11969461035) := by decide +kernel
private def ivs_g6_1_9 : List AQInterval := [⟨11, 244, 5, 1169016, 1732760, 166230301761, 165539602352, 0⟩, ⟨11, 260, 5, 1732761, 2410408, 44050291959, 43367827521, 0⟩, ⟨11, 207, 1, 2410409, 4500000, 754223696400, 754028310468, 0⟩]
private def mask_g6_1_9 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (411012, 64269723, 21883463, 11969461035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_9 : checkProfileCanon true 9 6 1 ivs_g6_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_9) (mask := mask_g6_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_9_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_10_11 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) := by decide +kernel
private def ivs_g6_1_10 : List AQInterval := [⟨11, 251, 5, 1300087, 1974621, 128086282190, 127391598886, 0⟩, ⟨11, 250, 4, 1974622, 2748496, 166202700932, 165670475189, 0⟩, ⟨11, 190, 0, 2748497, 4500000, 945504000000, 945410158728, 0⟩]
private def mask_g6_1_10 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (409248, 63788151, 21787318, 11837991879)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_10 : checkProfileCanon true 10 6 1 ivs_g6_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_10) (mask := mask_g6_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_10_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_11_11 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) := by decide +kernel
private def ivs_g6_1_11 : List AQInterval := [⟨11, 252, 5, 1431158, 1903746, 128730272456, 128031660837, 0⟩, ⟨11, 265, 5, 1903747, 2550349, 922291959, 244107975, 0⟩, ⟨11, 225, 2, 2550350, 3918090, 515423382684, 515127152400, 0⟩, ⟨11, 163, 0, 3918091, 4500000, 0, 0, 0⟩]
private def mask_g6_1_11 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (407484, 63308343, 21691173, 11707484103)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_11 : checkProfileCanon true 11 6 1 ivs_g6_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_11) (mask := mask_g6_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_11_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_12_11 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) := by decide +kernel
private def ivs_g6_1_12 : List AQInterval := [⟨11, 258, 5, 1562229, 2091712, 88334262759, 87635810734, 0⟩, ⟨11, 252, 4, 2091713, 2765900, 172318684949, 171779506942, 0⟩, ⟨11, 231, 2, 2765901, 4464327, 514323366533, 514020833477, 0⟩, ⟨11, 160, 0, 4464328, 4500000, 0, 0, 0⟩]
private def mask_g6_1_12 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (405720, 62830299, 21595028, 11577934179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_12 : checkProfileCanon true 12 6 1 ivs_g6_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_12) (mask := mask_g6_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_12_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_13_11 : statsWU 269 82 42 = (403956, 62354019, 21498883, 11449338579) := by decide +kernel
private def ivs_g6_1_13 : List AQInterval := [⟨11, 262, 5, 1693300, 2279683, 44058272456, 43368064533, 0⟩, ⟨11, 257, 4, 2279684, 2993100, 140214676984, 139675523194, 0⟩, ⟨11, 233, 2, 2993101, 4500000, 493155366533, 492854934401, 0⟩]
private def mask_g6_1_13 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (403956, 62354019, 21498883, 11449338579)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_13 : checkProfileCanon true 13 6 1 ivs_g6_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_13) (mask := mask_g6_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_13_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_14_11 : statsWU 268 82 42 = (402192, 61879503, 21402738, 11321693775) := by decide +kernel
private def ivs_g6_1_14 : List AQInterval := [⟨11, 266, 5, 1824371, 2425188, 0, 0, 0⟩, ⟨11, 263, 4, 2425189, 3242224, 111334661113, 110792072876, 0⟩, ⟨11, 212, 1, 3242225, 4500000, 683663696400, 683475313548, 0⟩]
private def mask_g6_1_14 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (402192, 61879503, 21402738, 11321693775)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_14 : checkProfileCanon true 14 6 1 ivs_g6_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_14) (mask := mask_g6_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_14_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_15_11 : statsWU 267 82 42 = (400428, 61406751, 21306593, 11194996239) := by decide +kernel
private def ivs_g6_1_15 : List AQInterval := [⟨11, 266, 5, 1955442, 2235412, 0, 0, 0⟩, ⟨11, 256, 4, 2235413, 2896150, 136490684949, 135955062871, 0⟩, ⟨11, 251, 3, 2896151, 3846490, 241339040744, 240934263117, 0⟩, ⟨11, 181, 0, 3846491, 4500000, 0, 0, 0⟩]
private def mask_g6_1_15 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (400428, 61406751, 21306593, 11194996239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_15 : checkProfileCanon true 15 6 1 ivs_g6_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_15) (mask := mask_g6_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_15_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_16_11 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) := by decide +kernel
private def ivs_g6_1_16 : List AQInterval := [⟨11, 270, 5, 2086513, 2193471, 0, 0, 0⟩, ⟨11, 255, 4, 2193472, 2822390, 133142692932, 132610572394, 0⟩, ⟨11, 272, 4, 2822391, 3626443, 43998653210, 43459610580, 0⟩, ⟨11, 193, 0, 3626444, 4500000, 931392000000, 931299559344, 0⟩]
private def mask_g6_1_16 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (398664, 60935763, 21210448, 11069242443)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_16 : checkProfileCanon true 16 6 1 ivs_g6_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_16) (mask := mask_g6_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_16_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_17_11 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) := by decide +kernel
private def ivs_g6_1_17 : List AQInterval := [⟨11, 258, 4, 2217584, 2887430, 141454669038, 140912237616, 0⟩, ⟨11, 273, 4, 2887431, 3706597, 0, 0, 0⟩, ⟨11, 214, 1, 3706598, 4500000, 655439696400, 655254114780, 0⟩]
private def mask_g6_1_17 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (396900, 60466539, 21114303, 10944428859)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_17 : checkProfileCanon true 17 6 1 ivs_g6_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_17) (mask := mask_g6_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_17_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_18_11 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) := by decide +kernel
private def ivs_g6_1_18 : List AQInterval := [⟨11, 264, 4, 2348655, 3141200, 111914653210, 111368869917, 0⟩, ⟨11, 255, 3, 3141201, 4028043, 217151034717, 216746265030, 0⟩, ⟨11, 190, 0, 4028044, 4500000, 896112000000, 896023060884, 0⟩]
private def mask_g6_1_18 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (395136, 59999079, 21018158, 10820551959)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_18 : checkProfileCanon true 18 6 1 ivs_g6_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_18) (mask := mask_g6_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_18_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_19_11 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) := by decide +kernel
private def ivs_g6_1_19 : List AQInterval := [⟨11, 270, 4, 2479726, 3190877, 127074606328, 126508706251, 0⟩, ⟨11, 256, 3, 3190878, 4042645, 221143028700, 220735474058, 0⟩, ⟨11, 213, 1, 4042646, 4500000, 609167702472, 608989123932, 0⟩]
private def mask_g6_1_19 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (393372, 59533383, 20922013, 10697608215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_19 : checkProfileCanon true 19 6 1 ivs_g6_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_19) (mask := mask_g6_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_19_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_20_11 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) := by decide +kernel
private def ivs_g6_1_20 : List AQInterval := [⟨11, 273, 4, 2610797, 3380617, 89178614071, 88619549143, 0⟩, ⟨11, 262, 3, 3380618, 4375663, 205147010719, 204733905223, 0⟩, ⟨11, 190, 0, 4375664, 4500000, 882000000000, 881912461500, 0⟩]
private def mask_g6_1_20 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (391608, 59069451, 20825868, 10575594099)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_20 : checkProfileCanon true 20 6 1 ivs_g6_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_20) (mask := mask_g6_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_20_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_21_11 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) := by decide +kernel
private def ivs_g6_1_21 : List AQInterval := [⟨11, 276, 4, 2741868, 3542014, 51254621844, 50702406754, 0⟩, ⟨11, 265, 3, 3542015, 4500000, 176923010719, 176512706455, 0⟩]
private def mask_g6_1_21 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (389844, 58607283, 20729723, 10454506083)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_21 : checkProfileCanon true 21 6 1 ivs_g6_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_21) (mask := mask_g6_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_21_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_22_11 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) := by decide +kernel
private def ivs_g6_1_22 : List AQInterval := [⟨11, 282, 4, 2872939, 3697592, 21234606328, 20679210871, 0⟩, ⟨11, 265, 3, 3697593, 4500000, 136471028700, 136071877754, 0⟩]
private def mask_g6_1_22 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (388080, 58146879, 20633578, 10334340639)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_22 : checkProfileCanon true 22 6 1 ivs_g6_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_22) (mask := mask_g6_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_22_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_23_11 : statsWU 259 82 42 = (386316, 57688239, 20537433, 10215094239) := by decide +kernel
private def ivs_g6_1_23 : List AQInterval := [⟨11, 279, 4, 3004010, 3614195, 11902629646, 11357417636, 0⟩, ⟨11, 263, 3, 3614196, 4500000, 128295040744, 127901482734, 0⟩]
private def mask_g6_1_23 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (386316, 57688239, 20537433, 10215094239)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_23 : checkProfileCanon true 23 6 1 ivs_g6_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_23) (mask := mask_g6_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_23_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_24_11 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) := by decide +kernel
private def ivs_g6_1_24 : List AQInterval := [⟨11, 279, 4, 3135081, 3499433, 0, 0, 0⟩, ⟨11, 264, 3, 3499434, 4431719, 172031016700, 171623572424, 0⟩, ⟨11, 240, 2, 4431720, 4500000, 278847402920, 278582686496, 0⟩]
private def mask_g6_1_24 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (384552, 57231363, 20441288, 10096763355)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_24 : checkProfileCanon true 24 6 1 ivs_g6_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_24) (mask := mask_g6_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_24_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_25_11 : statsWU 257 82 42 = (382788, 56776251, 20345143, 9979344459) := by decide +kernel
private def ivs_g6_1_25 : List AQInterval := [⟨11, 282, 4, 3266152, 3395198, 0, 0, 0⟩, ⟨11, 257, 3, 3395199, 3941613, 184127040744, 183727941408, 0⟩, ⟨11, 263, 3, 3941614, 4500000, 88035058875, 87652694677, 0⟩]
private def mask_g6_1_25 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (382788, 56776251, 20345143, 9979344459)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_25 : checkProfileCanon true 25 6 1 ivs_g6_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_25) (mask := mask_g6_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_25_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_26_10 : statsWU 224 88 41 = (364896, 48554520, 20618983, 7518524328) := by decide +kernel
private theorem hst_g6_1_26_11 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) := by decide +kernel
private def ivs_g6_1_26 : List AQInterval := [⟨10, 245, 3, 3397223, 4492600, 187187029449, 186783142293, 0⟩, ⟨11, 241, 2, 4492601, 4500000, 252703406968, 252442892392, 0⟩]
private def mask_g6_1_26 (i : Nat) : Bool := (i == 10) || ((i == 11))
private def pSt_g6_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (364896, 48554520, 20618983, 7518524328)
  | 11 => (381024, 56322903, 20248998, 9862834023)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_26 : checkProfileCanon true 26 6 1 ivs_g6_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_26) (mask := mask_g6_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g6_1_10.symm | inr hi => subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g6_1_26_10.symm | inr hi => subst hi; exact hst_g6_1_26_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_27_11 : statsWU 255 82 42 = (379260, 55871319, 20152853, 9747228519) := by decide +kernel
private def ivs_g6_1_27 : List AQInterval := [⟨11, 262, 3, 3528294, 4215818, 163199028700, 162797225000, 0⟩, ⟨11, 264, 3, 4215819, 4500000, 11807089200, 11444329656, 0⟩]
private def mask_g6_1_27 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (379260, 55871319, 20152853, 9747228519)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_27 : checkProfileCanon true 27 6 1 ivs_g6_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_27) (mask := mask_g6_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_27_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_28_11 : statsWU 254 82 42 = (377496, 55421499, 20056708, 9632524419) := by decide +kernel
private def ivs_g6_1_28 : List AQInterval := [⟨11, 267, 3, 3659365, 4500000, 142447016700, 142042508636, 0⟩]
private def mask_g6_1_28 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (377496, 55421499, 20056708, 9632524419)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_28 : checkProfileCanon true 28 6 1 ivs_g6_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_28) (mask := mask_g6_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_28_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_29_11 : statsWU 253 82 42 = (375732, 54973443, 19960563, 9518718195) := by decide +kernel
private def ivs_g6_1_29 : List AQInterval := [⟨11, 266, 3, 3790436, 4500000, 99187040744, 98796371703, 0⟩]
private def mask_g6_1_29 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (375732, 54973443, 19960563, 9518718195)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_29 : checkProfileCanon true 29 6 1 ivs_g6_1_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_29) (mask := mask_g6_1_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_29_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_30_11 : statsWU 252 82 42 = (373968, 54527151, 19864418, 9405806319) := by decide +kernel
private def ivs_g6_1_30 : List AQInterval := [⟨11, 268, 3, 3921507, 4500000, 106299028700, 105902872325, 0⟩]
private def mask_g6_1_30 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (373968, 54527151, 19864418, 9405806319)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_30 : checkProfileCanon true 30 6 1 ivs_g6_1_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_30) (mask := mask_g6_1_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_30_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_31_11 : statsWU 251 82 42 = (372204, 54082623, 19768273, 9293785263) := by decide +kernel
private def ivs_g6_1_31 : List AQInterval := [⟨11, 268, 3, 4052578, 4500000, 66883046780, 66497980203, 0⟩]
private def mask_g6_1_31 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372204, 54082623, 19768273, 9293785263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_31 : checkProfileCanon true 31 6 1 ivs_g6_1_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_31) (mask := mask_g6_1_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_31_11.symm)
    (by decide +kernel)

private theorem hst_g6_1_32_11 : statsWU 250 82 42 = (370440, 53639859, 19672128, 9182651499) := by decide +kernel
private def ivs_g6_1_32 : List AQInterval := [⟨11, 267, 3, 4183649, 4500000, 23407070994, 23035932368, 0⟩]
private def mask_g6_1_32 (i : Nat) : Bool := (i == 11)
private def pSt_g6_1_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (370440, 53639859, 19672128, 9182651499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g6_1_32 : checkProfileCanon true 32 6 1 ivs_g6_1_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g6_1) (ySt := yStLit) (pSt := pSt_g6_1_32) (mask := mask_g6_1_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g6_1_11.symm)
    (by intro i hi; unfold mask_g6_1_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g6_1_32_11.symm)
    (by decide +kernel)

theorem groupHi_6_1_ok (d : Nat) (hd1 : 5 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 6 1 ivs = true := by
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
  | 29 => exact ⟨ivs_g6_1_29, hpr_g6_1_29⟩
  | 30 => exact ⟨ivs_g6_1_30, hpr_g6_1_30⟩
  | 31 => exact ⟨ivs_g6_1_31, hpr_g6_1_31⟩
  | 32 => exact ⟨ivs_g6_1_32, hpr_g6_1_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
