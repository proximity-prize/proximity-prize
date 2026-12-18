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

private def pB_g2_1_c_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 2057 4154 6297) (quad 10487 14760 19117 25513)) (n (quad 32028 38666 47329 56147) (quad 65122 76107 87279 98640))) (n (n (quad 111993 125562 139349 155107) (quad 171107 187351 205542 223998)) (n (quad 242721 263364 284292 305507) (quad 328612 352019 375730 401298)))) (n (n (n (quad 427182 453384 481407 509757) (quad 538436 568897 599693 630826)) (n (quad 663699 696912 730467 765718) (quad 801312 837253 874844 912782))) (n (n (quad 951069 990962 1031202 1071796) (quad 1113947 1156449 1199304 1243672)) (n (quad 1288388 1333462 1379998 1426886) (quad 1474130 1522792 1571803 1621175))))) (n (n (n (n (quad 1671914 1723006 1774457 1827231) (quad 1880355 1933843 1988603 2043717)) (n (quad 2099193 2155897 2212952 2270374) (quad 2328973 2387927 2447246 2507698))) (n (n (quad 2568502 2629676 2691932 2754544) (quad 2817524 2881542 2945913 3010657)) (n (quad 3076388 3142476 3208935 3276337) (quad 3344093 3412225 3481249 3550631)))) (n (n (n (quad 3620387 3690991 3761950 3833288) (quad 3905423 3977917 4050788 4124412)) (n (quad 4198392 4272754 4347818 4423242) (quad 4499046 4575508 4652327 4729531))) (n (n (quad 4807342 4885514 4964069 5043187) (quad 5122663 5202527 5282903 5363641)) (n (quad 5444765 5526357 5608308 5690650) (quad 5773409 5856531 5940042 6023926)))))) (n (n (n (n (n (quad 6108171 6192761 6277723 6363002) (quad 6448625 6534577 6620845 6707414)) (n (quad 6794312 6881483 6968955 7056714) (quad 7144746 7233038 7321577 7410350))) (n (n (quad 7499345 7588550 7677953 7767543) (quad 7857309 7947240 8037326 8127557)) (n (quad 8217923 8308415 8399024 8489741) (quad 8580558 8671467 8762460 8853530)))) (n (n (n (quad 8944670 9035873 9127133 9218444) (quad 9309800 9401196 9492627 9584088)) (n (quad 9675575 9767084 9858611 9950153) (quad 10041707 10133270 10224840 10316415))) (n (n (quad 10407993 10499573 10591154 10682735) (quad 10774316 10865897 10957478 11049059)) (n (quad 11140640 11232221 11323802 11415383) (quad 11506964 11598545 11690126 11781707))))) (n (n (n (n (quad 11873288 11964869 12056450 12148031) (quad 12239612 12331193 12422774 12514355)) (n (quad 12605936 12697517 12789098 12880679) (quad 12972260 13063841 13155422 13247003))) (n (n (quad 13338584 13430165 13521746 13613327) (quad 13704908 13796489 13888070 13979651)) (n (quad 14071232 14162813 14254394 14345975) (quad 14437556 14529137 14620718 14712299)))) (n (n (n (quad 14803880 14895461 14987042 15078623) (quad 15170204 15261785 15353366 15444947)) (n (quad 15536528 15628109 15719690 15811271) (quad 15902852 15994433 16086014 16177595))) (n (n (quad 16269176 16360757 16452338 16543919) (quad 16635500 16727081 16818662 16910243)) (n (quad 17001824 17093405 17184986 17276567) (quad 17368148 17459729 17551310 17642891))))))) (n (n (n (n (n (n (quad 17734472 17826053 17917634 18009215) (quad 18100796 18192377 18283958 18375539)) (n (quad 18467120 18558701 18650282 18741863) (quad 18833444 18925025 19016606 19108187))) (n (n (quad 19199768 19291349 19382930 19474511) (quad 19566092 19657673 19749254 19840835)) (n (quad 19932416 20023997 20115578 20207159) (quad 20298740 20390321 20481902 20573483)))) (n (n (n (quad 20665064 20756645 20848226 20939807) (quad 21031388 21122969 21214550 21306131)) (n (quad 21397712 21489293 21580874 21672455) (quad 21764036 21855617 21947198 22038779))) (n (n (quad 22130360 22221941 22313522 22405103) (quad 22496684 22588265 22679846 22771427)) (n (quad 22863008 22954589 23046170 23137751) (quad 23229332 23320913 23412494 23504075))))) (n (n (n (n (quad 23595656 23687237 23778818 23870399) (quad 23961980 24053561 24145142 24236723)) (n (quad 24328304 24419885 24511466 24603047) (quad 24694628 24786209 24877790 24969371))) (n (n (quad 25060952 25152533 25244114 25335695) (quad 25427276 25518857 25610438 25702019)) (n (quad 25793600 25885181 25976762 26068343) (quad 26159924 26251505 26343086 26434667)))) (n (n (n (quad 26526248 26617829 26709410 26800991) (quad 26892572 26984153 27075734 27167315)) (n (quad 27258896 27350477 27442058 27533639) (quad 27625220 27716801 27808382 27899963))) (n (n (quad 27991544 28083125 28174706 28266287) (quad 28357868 28449449 28541030 28632611)) (n (quad 28724192 28815773 28907354 28998935) (quad 29090516 29182097 29273678 29365259)))))) (n (n (n (n (n (quad 29456840 29548421 29640002 29731583) (quad 29823164 29914745 30006326 30097907)) (n (quad 30189488 30281069 30372650 30464231) (quad 30555812 30647393 30738974 30830555))) (n (n (quad 30922136 31013717 31105298 31196879) (quad 31288460 31380041 31471622 31563203)) (n (quad 31654784 31746365 31837946 31929527) (quad 32021108 32112689 32204270 32295851)))) (n (n (n (quad 32387432 32479013 32570594 32662175) (quad 32753756 32845337 32936918 33028499)) (n (quad 33120080 33211661 33303242 33394823) (quad 33486404 33577985 33669566 33761147))) (n (n (quad 33852728 33944309 34035890 34127471) (quad 34219052 34310633 34402214 34493795)) (n (quad 34585376 34676957 34768538 34860119) (quad 34951700 35043281 35134862 35226443))))) (n (n (n (n (quad 35318024 35409605 35501186 35592767) (quad 35684348 35775929 35867510 35959091)) (n (quad 36050672 36142253 36233834 36325415) (quad 36416996 36508577 36600158 36691739))) (n (n (quad 36783320 36874901 36966482 37058063) (quad 37149644 37241225 37332806 37424387)) (n (quad 37515968 37607549 37699130 37790711) (quad 37882292 37973873 38065454 38157035)))) (n (n (n (quad 38248616 38340197 38431778 38523359) (quad 38614940 38706521 38798102 38889683)) (n (quad 38981264 39072845 39164426 39256007) (quad 39347588 39439169 39530750 39622331))) (n (n (quad 39713912 39805493 39897074 39988655) (quad 40080236 40171817 40263398 40354979)) (n (quad 40446560 40538141 40629722 40721303) (quad 40812884 40904465 40996046 41087627))))))))
private def pT_g2_1_c_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140798 150937)) (n (quad 161599 172795 184544 196858) (quad 209755 223247 237353 252084))))) (n (n (n (n (quad 267459 283490 300195 317586) (quad 335682 354494 374041 394335)) (n (quad 415394 437230 459862 483301) (quad 507566 532669 558628 585455))) (n (n (quad 613169 641781 671310 701768) (quad 733173 765537 798879 833210)) (n (quad 868549 904908 942305 980752) (quad 1020268 1060864 1102559 1145365)))) (n (n (n (quad 1189300 1234376 1280612 1328019) (quad 1376616 1426415 1477434 1529685)) (n (quad 1583187 1637951 1693996 1751334) (quad 1809983 1869955 1931269 1993936))) (n (n (quad 2057975 2123398 2190223 2258462) (quad 2328134 2399250 2471829 2545883)) (n (quad 2621430 2698482 2777058 2857169) (quad 2938834 3022065 3106880 3193291)))))) (n (n (n (n (n (quad 3281316 3370967 3462261 3555211) (quad 3649833 3746140 3844148 3943870)) (n (quad 4045321 4148515 4253466 4360188) (quad 4468695 4579000 4691116 4805056))) (n (n (quad 4920832 5038456 5157940 5279295) (quad 5402532 5527662 5654695 5783641)) (n (quad 5914510 6047311 6182053 6318745) (quad 6457395 6598011 6740601 6885172)))) (n (n (n (quad 7031731 7180285 7330840 7483402) (quad 7637977 7794570 7953186 8113830)) (n (quad 8276506 8441218 8607970 8776765) (quad 8947606 9120496 9295437 9472431))) (n (n (quad 9651480 9832585 10015747 10200967) (quad 10388245 10577581 10768975 10962427)) (n (quad 11157937 11355505 11555131 11756815) (quad 11960557 12166357 12374215 12584131))))) (n (n (n (n (quad 12796105 13010137 13226227 13444375) (quad 13664581 13886845 14111167 14337547)) (n (quad 14565985 14796481 15029035 15263647) (quad 15500317 15739045 15979831 16222675))) (n (n (quad 16467577 16714537 16963555 17214631) (quad 17467765 17722957 17980207 18239515)) (n (quad 18500881 18764305 19029787 19297327) (quad 19566925 19838581 20112295 20388067)))) (n (n (n (quad 20665897 20945785 21227731 21511735) (quad 21797797 22085917 22376095 22668331)) (n (quad 22962625 23258977 23557387 23857855) (quad 24160381 24464965 24771607 25080307))) (n (n (quad 25391065 25703881 26018755 26335687) (quad 26654677 26975725 27298831 27623995)) (n (quad 27951217 28280497 28611835 28945231) (quad 29280685 29618197 29957767 30299395))))))) (n (n (n (n (n (n (quad 30643081 30988825 31336627 31686487) (quad 32038405 32392381 32748415 33106507)) (n (quad 33466657 33828865 34193131 34559455) (quad 34927837 35298277 35670775 36045331))) (n (n (quad 36421945 36800617 37181347 37564135) (quad 37948981 38335885 38724847 39115867)) (n (quad 39508945 39904081 40301275 40700527) (quad 41101837 41505205 41910631 42318115)))) (n (n (n (quad 42727657 43139257 43552915 43968631) (quad 44386405 44806237 45228127 45652075)) (n (quad 46078081 46506145 46936267 47368447) (quad 47802685 48238981 48677335 49117747))) (n (n (quad 49560217 50004745 50451331 50899975) (quad 51350677 51803437 52258255 52715131)) (n (quad 53174065 53635057 54098107 54563215) (quad 55030381 55499605 55970887 56444227))))) (n (n (n (n (quad 56919625 57397081 57876595 58358167) (quad 58841797 59327485 59815231 60305035)) (n (quad 60796897 61290817 61786795 62284831) (quad 62784925 63287077 63791287 64297555))) (n (n (quad 64805881 65316265 65828707 66343207) (quad 66859765 67378381 67899055 68421787)) (n (quad 68946577 69473425 70002331 70533295) (quad 71066317 71601397 72138535 72677731)))) (n (n (n (quad 73218985 73762297 74307667 74855095) (quad 75404581 75956125 76509727 77065387)) (n (quad 77623105 78182881 78744715 79308607) (quad 79874557 80442565 81012631 81584755))) (n (n (quad 82158937 82735177 83313475 83893831) (quad 84476245 85060717 85647247 86235835)) (n (quad 86826481 87419185 88013947 88610767) (quad 89209645 89810581 90413575 91018627)))))) (n (n (n (n (n (quad 91625737 92234905 92846131 93459415) (quad 94074757 94692157 95311615 95933131)) (n (quad 96556705 97182337 97810027 98439775) (quad 99071581 99705445 100341367 100979347))) (n (n (quad 101619385 102261481 102905635 103551847) (quad 104200117 104850445 105502831 106157275)) (n (quad 106813777 107472337 108132955 108795631) (quad 109460365 110127157 110796007 111466915)))) (n (n (n (quad 112139881 112814905 113491987 114171127) (quad 114852325 115535581 116220895 116908267)) (n (quad 117597697 118289185 118982731 119678335) (quad 120375997 121075717 121777495 122481331))) (n (n (quad 123187225 123895177 124605187 125317255) (quad 126031381 126747565 127465807 128186107)) (n (quad 128908465 129632881 130359355 131087887) (quad 131818477 132551125 133285831 134022595))))) (n (n (n (n (quad 134761417 135502297 136245235 136990231) (quad 137737285 138486397 139237567 139990795)) (n (quad 140746081 141503425 142262827 143024287) (quad 143787805 144553381 145321015 146090707))) (n (n (quad 146862457 147636265 148412131 149190055) (quad 149970037 150752077 151536175 152322331)) (n (quad 153110545 153900817 154693147 155487535) (quad 156283981 157082485 157883047 158685667)))) (n (n (n (quad 159490345 160297081 161105875 161916727) (quad 162729637 163544605 164361631 165180715)) (n (quad 166001857 166825057 167650315 168477631) (quad 169307005 170138437 170971927 171807475))) (n (n (quad 172645081 173484745 174326467 175170247) (quad 176016085 176863981 177713935 178565947)) (n (quad 179420017 180276145 181134331 181994575) (quad 182856877 183721237 184587655 185456131))))))))
private theorem hpT_g2_1_c_10 : buildWUTables 89 41 = (pB_g2_1_c_10, pT_g2_1_c_10) := by decide +kernel
private def pTbl_g2_1_c (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g2_1_c_10, pT_g2_1_c_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g2_1_c_8_10 : statsWU 234 89 41 = (392049, 54235846, 22418270, 8756233654) := by decide +kernel
private def ivs_g2_1_c_8 : List AQInterval := [⟨10, 248, 12, 1051167, 1080241, 14028488995, 12631834658, 0⟩, ⟨10, 241, 11, 1080242, 1262557, 0, 0, 0⟩, ⟨10, 238, 10, 1262558, 1368833, 0, 0, 0⟩, ⟨10, 236, 9, 1368834, 1509588, 37071613866, 36116959479, 0⟩, ⟨10, 244, 9, 1509589, 1694839, 0, 0, 0⟩, ⟨10, 243, 8, 1694840, 1925025, 9671904081, 8837903949, 0⟩, ⟨10, 168, 0, 1925026, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_8 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (392049, 54235846, 22418270, 8756233654)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_8 : checkProfileCanon true 8 2 1 ivs_g2_1_c_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_8) (mask := mask_g2_1_c_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_8_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_9_10 : statsWU 233 89 41 = (389991, 53754274, 22296841, 8643545806) := by decide +kernel
private def ivs_g2_1_c_9 : List AQInterval := [⟨10, 249, 11, 1182238, 1373317, 1174880252, 0, 0⟩, ⟨10, 237, 9, 1373318, 1509285, 38357595095, 37395233350, 0⟩, ⟨10, 244, 9, 1509286, 1677252, 0, 0, 0⟩, ⟨10, 242, 8, 1677253, 1886995, 6245920890, 5419273992, 0⟩, ⟨10, 241, 7, 1886996, 2170740, 35400158706, 34662137691, 0⟩, ⟨10, 169, 0, 2170741, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_9 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (389991, 53754274, 22296841, 8643545806)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_9 : checkProfileCanon true 9 2 1 ivs_g2_1_c_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_9) (mask := mask_g2_1_c_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_9_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_10_10 : statsWU 232 89 41 = (387933, 53274760, 22175412, 8531819044) := by decide +kernel
private def ivs_g2_1_c_10 : List AQInterval := [⟨10, 251, 10, 1313309, 1575190, 229194159, 0, 0⟩, ⟨10, 247, 9, 1575191, 1722475, 0, 0, 0⟩, ⟨10, 244, 8, 1722476, 1914726, 10971887319, 10130974623, 0⟩, ⟨10, 242, 7, 1914727, 2179474, 37728144059, 36983846077, 0⟩, ⟨10, 168, 0, 2179475, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_10 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (387933, 53274760, 22175412, 8531819044)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_10 : checkProfileCanon true 10 2 1 ivs_g2_1_c_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_10) (mask := mask_g2_1_c_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_10_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_11_10 : statsWU 231 89 41 = (385875, 52797304, 22053983, 8421049252) := by decide +kernel
private def ivs_g2_1_c_11 : List AQInterval := [⟨10, 247, 9, 1444380, 1700163, 0, 0, 0⟩, ⟨10, 243, 8, 1700164, 1873382, 7451904081, 6618344619, 0⟩, ⟨10, 241, 7, 1873383, 2136895, 34094158706, 33356396932, 0⟩, ⟨10, 251, 7, 2136896, 2415276, 10680114900, 9929609823, 0⟩, ⟨10, 168, 0, 2415277, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_11 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (385875, 52797304, 22053983, 8421049252)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_11 : checkProfileCanon true 11 2 1 ivs_g2_1_c_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_11) (mask := mask_g2_1_c_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_11_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_12_10 : statsWU 230 89 41 = (383817, 52321906, 21932554, 8311232314) := by decide +kernel
private def ivs_g2_1_c_12 : List AQInterval := [⟨10, 251, 9, 1575451, 1755173, 4599502200, 3606962103, 0⟩, ⟨10, 246, 8, 1755174, 1920428, 13895853945, 13041111357, 0⟩, ⟨10, 242, 7, 1920429, 2143576, 36070144059, 35326175190, 0⟩, ⟨10, 251, 7, 2143577, 2399701, 9706114900, 8955803162, 0⟩, ⟨10, 248, 6, 2399702, 2790970, 8720428020, 8094620643, 0⟩, ⟨10, 169, 0, 2790971, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_12 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (383817, 52321906, 21932554, 8311232314)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_12 : checkProfileCanon true 12 2 1 ivs_g2_1_c_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_12) (mask := mask_g2_1_c_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_12_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_13_10 : statsWU 229 89 41 = (381759, 51848566, 21811125, 8202364114) := by decide +kernel
private def ivs_g2_1_c_13 : List AQInterval := [⟨10, 246, 8, 1706522, 1897144, 12491853945, 11637390051, 0⟩, ⟨10, 242, 7, 1897145, 2122781, 35096144059, 34352368529, 0⟩, ⟨10, 250, 7, 2122782, 2359382, 5890129456, 5146353926, 0⟩, ⟨10, 246, 6, 2359383, 2718669, 2030453271, 1415998506, 0⟩, ⟨10, 167, 0, 2718670, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_13 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (381759, 51848566, 21811125, 8202364114)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_13 : checkProfileCanon true 13 2 1 ivs_g2_1_c_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_13) (mask := mask_g2_1_c_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_13_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_14_10 : statsWU 228 89 41 = (379701, 51377284, 21689696, 8094440536) := by decide +kernel
private def ivs_g2_1_c_14 : List AQInterval := [⟨10, 255, 8, 1837593, 2086550, 0, 0, 0⟩, ⟨10, 249, 7, 2086551, 2316541, 2168144059, 1430904737, 0⟩, ⟨10, 245, 6, 2316542, 2635200, 44620390411, 43972526111, 0⟩, ⟨10, 256, 6, 2635201, 2999108, 0, 0, 0⟩, ⟨10, 168, 0, 2999109, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_14 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (379701, 51377284, 21689696, 8094440536)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_14 : checkProfileCanon true 14 2 1 ivs_g2_1_c_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_14) (mask := mask_g2_1_c_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_14_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_15_10 : statsWU 227 89 41 = (377643, 50908060, 21568267, 7987457464) := by decide +kernel
private def ivs_g2_1_c_15 : List AQInterval := [⟨10, 246, 7, 1968664, 2177390, 42348085937, 41579796451, 0⟩, ⟨10, 253, 7, 2177391, 2399390, 0, 0, 0⟩, ⟨10, 247, 6, 2399391, 2712392, 4060440629, 3440564035, 0⟩, ⟨10, 243, 5, 2712393, 3205087, 27634705776, 27115413102, 0⟩, ⟨10, 168, 0, 3205088, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_15 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (377643, 50908060, 21568267, 7987457464)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_15 : checkProfileCanon true 15 2 1 ivs_g2_1_c_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_15) (mask := mask_g2_1_c_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_15_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_16_10 : statsWU 226 89 41 = (375585, 50440894, 21446838, 7881410782) := by decide +kernel
private def ivs_g2_1_c_16 : List AQInterval := [⟨10, 250, 7, 2099735, 2297553, 2322129456, 1579062174, 0⟩, ⟨10, 244, 6, 2297554, 2566653, 39816402909, 39174453909, 0⟩, ⟨10, 253, 6, 2566654, 2876314, 0, 0, 0⟩, ⟨10, 247, 5, 2876315, 3360683, 0, 0, 0⟩, ⟨10, 168, 0, 3360684, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_16 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (375585, 50440894, 21446838, 7881410782)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_16 : checkProfileCanon true 16 2 1 ivs_g2_1_c_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_16) (mask := mask_g2_1_c_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_16_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_17_10 : statsWU 225 89 41 = (373527, 49975786, 21325409, 7776296374) := by decide +kernel
private def ivs_g2_1_c_17 : List AQInterval := [⟨10, 242, 6, 2230806, 2481399, 33402428020, 32771721266, 0⟩, ⟨10, 250, 6, 2481400, 2758983, 11004402909, 10368173091, 0⟩, ⟨10, 244, 5, 2758984, 3202089, 29920695254, 29396771575, 0⟩, ⟨10, 257, 5, 3202090, 3692284, 0, 0, 0⟩, ⟨10, 168, 0, 3692285, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_17 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (373527, 49975786, 21325409, 7776296374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_17 : checkProfileCanon true 17 2 1 ivs_g2_1_c_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_17) (mask := mask_g2_1_c_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_17_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_18_10 : statsWU 224 89 41 = (371469, 49512736, 21203980, 7672110124) := by decide +kernel
private def ivs_g2_1_c_18 : List AQInterval := [⟨10, 246, 6, 2361877, 2616226, 0, 0, 0⟩, ⟨10, 255, 6, 2616227, 2896161, 0, 0, 0⟩, ⟨10, 248, 5, 2896162, 3359407, 2088705776, 1574483983, 0⟩, ⟨10, 242, 4, 3359408, 4027448, 56106943610, 55676419342, 0⟩, ⟨10, 169, 0, 4027449, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_18 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (371469, 49512736, 21203980, 7672110124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_18 : checkProfileCanon true 18 2 1 ivs_g2_1_c_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_18) (mask := mask_g2_1_c_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_18_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_19_10 : statsWU 223 89 41 = (369411, 49051744, 21082551, 7568847916) := by decide +kernel
private def ivs_g2_1_c_19 : List AQInterval := [⟨10, 251, 6, 2492948, 2743065, 11250390411, 10609150056, 0⟩, ⟨10, 244, 5, 2743066, 3161918, 28686695254, 28163016524, 0⟩, ⟨10, 256, 5, 3161919, 3623286, 0, 0, 0⟩, ⟨10, 247, 4, 3623287, 4308108, 4968968830, 4558607795, 0⟩, ⟨10, 170, 0, 4308109, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_19 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (369411, 49051744, 21082551, 7568847916)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_19 : checkProfileCanon true 19 2 1 ivs_g2_1_c_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_19) (mask := mask_g2_1_c_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_19_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_20_10 : statsWU 222 89 41 = (367353, 48592810, 20961122, 7466505634) := by decide +kernel
private def ivs_g2_1_c_20 : List AQInterval := [⟨10, 240, 5, 2624019, 2950580, 54674684760, 54141681294, 0⟩, ⟨10, 249, 5, 2950581, 3354480, 3990695254, 3471918680, 0⟩, ⟨10, 241, 4, 3354481, 3951507, 51838951994, 51412603372, 0⟩, ⟨10, 167, 0, 3951508, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_20 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (367353, 48592810, 20961122, 7466505634)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_20 : checkProfileCanon true 20 2 1 ivs_g2_1_c_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_20) (mask := mask_g2_1_c_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_20_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_21_10 : statsWU 221 89 41 = (365295, 48135934, 20839693, 7365079162) := by decide +kernel
private def ivs_g2_1_c_21 : List AQInterval := [⟨10, 244, 5, 2755090, 3115626, 27156695254, 26633320229, 0⟩, ⟨10, 254, 5, 3115627, 3515027, 0, 0, 0⟩, ⟨10, 245, 4, 3515028, 4143543, 31258951994, 30836688502, 0⟩, ⟨10, 167, 0, 4143544, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_21 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (365295, 48135934, 20839693, 7365079162)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_21 : checkProfileCanon true 21 2 1 ivs_g2_1_c_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_21) (mask := mask_g2_1_c_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_21_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_22_10 : statsWU 220 89 41 = (363237, 47681116, 20718264, 7264564384) := by decide +kernel
private def ivs_g2_1_c_22 : List AQInterval := [⟨10, 248, 5, 2886161, 3275256, 0, 0, 0⟩, ⟨10, 240, 4, 3275257, 3870098, 47560960401, 47138798541, 0⟩, ⟨10, 254, 4, 3870099, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_22 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (363237, 47681116, 20718264, 7264564384)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_22 : checkProfileCanon true 22 2 1 ivs_g2_1_c_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_22) (mask := mask_g2_1_c_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_22_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_23_10 : statsWU 219 89 41 = (361179, 47228356, 20596835, 7164957184) := by decide +kernel
private def ivs_g2_1_c_23 : List AQInterval := [⟨10, 251, 5, 3017232, 3355952, 7016674296, 6488976735, 0⟩, ⟨10, 241, 4, 3355953, 3888960, 50118951994, 49692944792, 0⟩, ⟨10, 254, 4, 3888961, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_23 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (361179, 47228356, 20596835, 7164957184)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_23 : checkProfileCanon true 23 2 1 ivs_g2_1_c_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_23) (mask := mask_g2_1_c_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_23_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_24_10 : statsWU 218 89 41 = (359121, 46777654, 20475406, 7066253446) := by decide +kernel
private def ivs_g2_1_c_24 : List AQInterval := [⟨10, 255, 5, 3148303, 3482193, 0, 0, 0⟩, ⟨10, 244, 4, 3482194, 4043385, 26408960401, 25990997213, 0⟩, ⟨10, 257, 4, 4043386, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_24 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (359121, 46777654, 20475406, 7066253446)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_24 : checkProfileCanon true 24 2 1 ivs_g2_1_c_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_24) (mask := mask_g2_1_c_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_24_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_25_10 : statsWU 217 89 41 = (357063, 46329010, 20353977, 6968449054) := by decide +kernel
private def ivs_g2_1_c_25 : List AQInterval := [⟨10, 240, 4, 3279374, 3799309, 45650960401, 45229177676, 0⟩, ⟨10, 252, 4, 3799310, 4416992, 0, 0, 0⟩, ⟨10, 240, 3, 4416993, 4490000, 46093217141, 45773272459, 0⟩]
private def mask_g2_1_c_25 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (357063, 46329010, 20353977, 6968449054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_25 : checkProfileCanon true 25 2 1 ivs_g2_1_c_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_25) (mask := mask_g2_1_c_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_25_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_26_10 : statsWU 216 89 41 = (355005, 45882424, 20232548, 6871539892) := by decide +kernel
private def ivs_g2_1_c_26 : List AQInterval := [⟨10, 243, 4, 3410445, 3955094, 22050968830, 21637217018, 0⟩, ⟨10, 256, 4, 3955095, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_26 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (355005, 45882424, 20232548, 6871539892)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_26 : checkProfileCanon true 26 2 1 ivs_g2_1_c_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_26) (mask := mask_g2_1_c_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_26_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_27_10 : statsWU 215 89 41 = (352947, 45437896, 20111119, 6775521844) := by decide +kernel
private def ivs_g2_1_c_27 : List AQInterval := [⟨10, 246, 4, 3541516, 4056799, 30108943610, 29683579945, 0⟩, ⟨10, 258, 4, 4056800, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_27 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (352947, 45437896, 20111119, 6775521844)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_27 : checkProfileCanon true 27 2 1 ivs_g2_1_c_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_27) (mask := mask_g2_1_c_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_27_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_28_10 : statsWU 214 89 41 = (350889, 44995426, 19989690, 6680390794) := by decide +kernel
private def ivs_g2_1_c_28 : List AQInterval := [⟨10, 249, 4, 3672587, 4209289, 6638951994, 6221575572, 0⟩, ⟨10, 236, 3, 4209290, 4490000, 57561223455, 57241509033, 0⟩]
private def mask_g2_1_c_28 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (350889, 44995426, 19989690, 6680390794)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_28 : checkProfileCanon true 28 2 1 ivs_g2_1_c_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_28) (mask := mask_g2_1_c_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_28_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_29_10 : statsWU 213 89 41 = (348831, 44555014, 19868261, 6586142626) := by decide +kernel
private def ivs_g2_1_c_29 : List AQInterval := [⟨10, 252, 4, 3803658, 4327094, 0, 0, 0⟩, ⟨10, 238, 3, 4327095, 4490000, 37725229785, 37411965819, 0⟩]
private def mask_g2_1_c_29 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (348831, 44555014, 19868261, 6586142626)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_29 : checkProfileCanon true 29 2 1 ivs_g2_1_c_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_29) (mask := mask_g2_1_c_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_29_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_30_10 : statsWU 212 89 41 = (346773, 44116660, 19746832, 6492773224) := by decide +kernel
private def ivs_g2_1_c_30 : List AQInterval := [⟨10, 255, 4, 3934729, 4433111, 0, 0, 0⟩, ⟨10, 240, 3, 4433112, 4490000, 43917217141, 43597704395, 0⟩]
private def mask_g2_1_c_30 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (346773, 44116660, 19746832, 6492773224)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_30 : checkProfileCanon true 30 2 1 ivs_g2_1_c_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_30) (mask := mask_g2_1_c_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_30_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_31_10 : statsWU 211 89 41 = (344715, 43680364, 19625403, 6400278472) := by decide +kernel
private def ivs_g2_1_c_31 : List AQInterval := [⟨10, 259, 4, 4065800, 4490000, 0, 0, 0⟩]
private def mask_g2_1_c_31 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (344715, 43680364, 19625403, 6400278472)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_31 : checkProfileCanon true 31 2 1 ivs_g2_1_c_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_31) (mask := mask_g2_1_c_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_31_10.symm)
    (by decide +kernel)

private theorem hst_g2_1_c_32_10 : statsWU 210 89 41 = (342657, 43246126, 19503974, 6308654254) := by decide +kernel
private def ivs_g2_1_c_32 : List AQInterval := [⟨10, 236, 3, 4196871, 4490000, 55311223455, 54991955658, 0⟩]
private def mask_g2_1_c_32 (i : Nat) : Bool := (i == 10)
private def pSt_g2_1_c_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (342657, 43246126, 19503974, 6308654254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g2_1_c_32 : checkProfileCanon true 32 2 1 ivs_g2_1_c_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g2_1_c) (ySt := yStLit) (pSt := pSt_g2_1_c_32) (mask := mask_g2_1_c_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g2_1_c_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g2_1_c_10.symm)
    (by intro i hi; unfold mask_g2_1_c_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g2_1_c_32_10.symm)
    (by decide +kernel)

theorem groupHi_2_1_c_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 32) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 2 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g2_1_c_8, hpr_g2_1_c_8⟩
  | 9 => exact ⟨ivs_g2_1_c_9, hpr_g2_1_c_9⟩
  | 10 => exact ⟨ivs_g2_1_c_10, hpr_g2_1_c_10⟩
  | 11 => exact ⟨ivs_g2_1_c_11, hpr_g2_1_c_11⟩
  | 12 => exact ⟨ivs_g2_1_c_12, hpr_g2_1_c_12⟩
  | 13 => exact ⟨ivs_g2_1_c_13, hpr_g2_1_c_13⟩
  | 14 => exact ⟨ivs_g2_1_c_14, hpr_g2_1_c_14⟩
  | 15 => exact ⟨ivs_g2_1_c_15, hpr_g2_1_c_15⟩
  | 16 => exact ⟨ivs_g2_1_c_16, hpr_g2_1_c_16⟩
  | 17 => exact ⟨ivs_g2_1_c_17, hpr_g2_1_c_17⟩
  | 18 => exact ⟨ivs_g2_1_c_18, hpr_g2_1_c_18⟩
  | 19 => exact ⟨ivs_g2_1_c_19, hpr_g2_1_c_19⟩
  | 20 => exact ⟨ivs_g2_1_c_20, hpr_g2_1_c_20⟩
  | 21 => exact ⟨ivs_g2_1_c_21, hpr_g2_1_c_21⟩
  | 22 => exact ⟨ivs_g2_1_c_22, hpr_g2_1_c_22⟩
  | 23 => exact ⟨ivs_g2_1_c_23, hpr_g2_1_c_23⟩
  | 24 => exact ⟨ivs_g2_1_c_24, hpr_g2_1_c_24⟩
  | 25 => exact ⟨ivs_g2_1_c_25, hpr_g2_1_c_25⟩
  | 26 => exact ⟨ivs_g2_1_c_26, hpr_g2_1_c_26⟩
  | 27 => exact ⟨ivs_g2_1_c_27, hpr_g2_1_c_27⟩
  | 28 => exact ⟨ivs_g2_1_c_28, hpr_g2_1_c_28⟩
  | 29 => exact ⟨ivs_g2_1_c_29, hpr_g2_1_c_29⟩
  | 30 => exact ⟨ivs_g2_1_c_30, hpr_g2_1_c_30⟩
  | 31 => exact ⟨ivs_g2_1_c_31, hpr_g2_1_c_31⟩
  | 32 => exact ⟨ivs_g2_1_c_32, hpr_g2_1_c_32⟩
  | _ + 33 => omega

end Koala7000.Anchor25QCert
