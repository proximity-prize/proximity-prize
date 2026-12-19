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

private def pB_g3_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1891 3823 5796) (quad 9656 13595 17613 23511)) (n (quad 29523 35649 43645 51787) (quad 60075 70220 80540 91035))) (n (n (quad 103371 115908 128646 143206) (quad 157990 172998 189806 206858)) (n (quad 224154 243225 262557 282150) (quad 303490 325105 346995 370601)))) (n (n (n (quad 394493 418671 444531 470685) (quad 497133 525226 553618 582309)) (n (quad 612605 643202 674100 706560) (quad 739321 772383 806964 841845))) (n (n (quad 877028 913686 950644 987904) (quad 1026596 1065587 1104881 1145563)) (n (quad 1186544 1227828 1270457 1313384) (quad 1356615 1401147 1445977 1491111))))) (n (n (n (n (quad 1537503 1584192 1631186 1679394) (quad 1727899 1776709 1826690 1876967)) (n (quad 1927550 1979260 2031266 2083578) (quad 2136974 2190665 2244663 2299701))) (n (n (quad 2355034 2410674 2467311 2524242) (quad 2581481 2639673 2698159 2756953)) (n (quad 2816657 2876654 2936960 2998132) (quad 3059597 3121371 3183968 3246857)))) (n (n (n (quad 3310056 3374034 3438304 3502884) (quad 3568200 3633807 3699725 3766335)) (n (quad 3833236 3900448 3968309 4036460) (quad 4104923 4173991 4243349 4313019))) (n (n (quad 4383251 4453772 4524606 4595958) (quad 4667599 4739553 4811982 4884699)) (n (quad 4957730 5031192 5104942 5179006) (quad 5253458 5328197 5403251 5478649)))))) (n (n (n (n (n (quad 5554334 5630334 5706635 5783223) (quad 5860084 5937205 6014573 6092175)) (n (quad 6169999 6248033 6326265 6404684) (quad 6483279 6562039 6640954 6720014))) (n (n (quad 6799209 6878530 6957968 7037514) (quad 7117160 7196898 7276720 7356619)) (n (quad 7436588 7516620 7596709 7676849) (quad 7757034 7837259 7917519 7997809)))) (n (n (n (quad 8078125 8158463 8238819 8319190) (quad 8399573 8479965 8560364 8640768)) (n (quad 8721175 8801584 8881994 8962404) (quad 9042814 9123224 9203634 9284044))) (n (n (quad 9364454 9444864 9525274 9605684) (quad 9686094 9766504 9846914 9927324)) (n (quad 10007734 10088144 10168554 10248964) (quad 10329374 10409784 10490194 10570604))))) (n (n (n (n (quad 10651014 10731424 10811834 10892244) (quad 10972654 11053064 11133474 11213884)) (n (quad 11294294 11374704 11455114 11535524) (quad 11615934 11696344 11776754 11857164))) (n (n (quad 11937574 12017984 12098394 12178804) (quad 12259214 12339624 12420034 12500444)) (n (quad 12580854 12661264 12741674 12822084) (quad 12902494 12982904 13063314 13143724)))) (n (n (n (quad 13224134 13304544 13384954 13465364) (quad 13545774 13626184 13706594 13787004)) (n (quad 13867414 13947824 14028234 14108644) (quad 14189054 14269464 14349874 14430284))) (n (n (quad 14510694 14591104 14671514 14751924) (quad 14832334 14912744 14993154 15073564)) (n (quad 15153974 15234384 15314794 15395204) (quad 15475614 15556024 15636434 15716844))))))) (n (n (n (n (n (n (quad 15797254 15877664 15958074 16038484) (quad 16118894 16199304 16279714 16360124)) (n (quad 16440534 16520944 16601354 16681764) (quad 16762174 16842584 16922994 17003404))) (n (n (quad 17083814 17164224 17244634 17325044) (quad 17405454 17485864 17566274 17646684)) (n (quad 17727094 17807504 17887914 17968324) (quad 18048734 18129144 18209554 18289964)))) (n (n (n (quad 18370374 18450784 18531194 18611604) (quad 18692014 18772424 18852834 18933244)) (n (quad 19013654 19094064 19174474 19254884) (quad 19335294 19415704 19496114 19576524))) (n (n (quad 19656934 19737344 19817754 19898164) (quad 19978574 20058984 20139394 20219804)) (n (quad 20300214 20380624 20461034 20541444) (quad 20621854 20702264 20782674 20863084))))) (n (n (n (n (quad 20943494 21023904 21104314 21184724) (quad 21265134 21345544 21425954 21506364)) (n (quad 21586774 21667184 21747594 21828004) (quad 21908414 21988824 22069234 22149644))) (n (n (quad 22230054 22310464 22390874 22471284) (quad 22551694 22632104 22712514 22792924)) (n (quad 22873334 22953744 23034154 23114564) (quad 23194974 23275384 23355794 23436204)))) (n (n (n (quad 23516614 23597024 23677434 23757844) (quad 23838254 23918664 23999074 24079484)) (n (quad 24159894 24240304 24320714 24401124) (quad 24481534 24561944 24642354 24722764))) (n (n (quad 24803174 24883584 24963994 25044404) (quad 25124814 25205224 25285634 25366044)) (n (quad 25446454 25526864 25607274 25687684) (quad 25768094 25848504 25928914 26009324)))))) (n (n (n (n (n (quad 26089734 26170144 26250554 26330964) (quad 26411374 26491784 26572194 26652604)) (n (quad 26733014 26813424 26893834 26974244) (quad 27054654 27135064 27215474 27295884))) (n (n (quad 27376294 27456704 27537114 27617524) (quad 27697934 27778344 27858754 27939164)) (n (quad 28019574 28099984 28180394 28260804) (quad 28341214 28421624 28502034 28582444)))) (n (n (n (quad 28662854 28743264 28823674 28904084) (quad 28984494 29064904 29145314 29225724)) (n (quad 29306134 29386544 29466954 29547364) (quad 29627774 29708184 29788594 29869004))) (n (n (quad 29949414 30029824 30110234 30190644) (quad 30271054 30351464 30431874 30512284)) (n (quad 30592694 30673104 30753514 30833924) (quad 30914334 30994744 31075154 31155564))))) (n (n (n (n (quad 31235974 31316384 31396794 31477204) (quad 31557614 31638024 31718434 31798844)) (n (quad 31879254 31959664 32040074 32120484) (quad 32200894 32281304 32361714 32442124))) (n (n (quad 32522534 32602944 32683354 32763764) (quad 32844174 32924584 33004994 33085404)) (n (quad 33165814 33246224 33326634 33407044) (quad 33487454 33567864 33648274 33728684)))) (n (n (n (quad 33809094 33889504 33969914 34050324) (quad 34130734 34211144 34291554 34371964)) (n (quad 34452374 34532784 34613194 34693604) (quad 34774014 34854424 34934834 35015244))) (n (n (quad 35095654 35176064 35256474 35336884) (quad 35417294 35497704 35578114 35658524)) (n (quad 35738934 35819344 35899754 35980164) (quad 36060574 36140984 36221394 36301804))))))))
private def pT_g3_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83147))) (n (n (quad 90068 97406 105175 113390) (quad 122065 131215 140854 150997)) (n (quad 161658 172852 184593 196896) (quad 209775 223245 237320 252015))))) (n (n (n (n (quad 267344 283322 299963 317282) (quad 335293 354011 373450 393625)) (n (quad 414550 436240 458709 481972) (quad 506043 530937 556668 583251))) (n (n (quad 610700 639030 668255 698390) (quad 729449 761447 794398 828317)) (n (quad 863218 899116 936025 973960) (quad 1012935 1052965 1094064 1136247)))) (n (n (n (quad 1179528 1223922 1269443 1316106) (quad 1363925 1412915 1463090 1514465)) (n (quad 1567054 1620872 1675933 1732252) (quad 1789843 1848721 1908900 1970395))) (n (n (quad 2033220 2097390 2162919 2229822) (quad 2298113 2367807 2438918 2511461)) (n (quad 2585450 2660900 2737825 2816240) (quad 2896159 2977597 3060568 3145087)))))) (n (n (n (n (n (quad 3231168 3318826 3408075 3498929) (quad 3591402 3685507 3781257 3878665)) (n (quad 3977743 4078503 4180957 4285116) (quad 4390991 4498593 4607932 4719018))) (n (n (quad 4831861 4946470 5062854 5181022) (quad 5300982 5422742 5546310 5671693)) (n (quad 5798898 5927932 6058801 6191511) (quad 6326068 6462477 6600743 6740871)))) (n (n (n (quad 6882865 7026729 7172467 7320082) (quad 7469577 7620955 7774218 7929368)) (n (quad 8086407 8245336 8406156 8568868) (quad 8733472 8899968 9068356 9238636))) (n (n (quad 9410808 9584872 9760828 9938676) (quad 10118416 10300048 10483572 10668988)) (n (quad 10856296 11045496 11236588 11429572) (quad 11624448 11821216 12019876 12220428))))) (n (n (n (n (quad 12422872 12627208 12833436 13041556) (quad 13251568 13463472 13677268 13892956)) (n (quad 14110536 14330008 14551372 14774628) (quad 14999776 15226816 15455748 15686572))) (n (n (quad 15919288 16153896 16390396 16628788) (quad 16869072 17111248 17355316 17601276)) (n (quad 17849128 18098872 18350508 18604036) (quad 18859456 19116768 19375972 19637068)))) (n (n (n (quad 19900056 20164936 20431708 20700372) (quad 20970928 21243376 21517716 21793948)) (n (quad 22072072 22352088 22633996 22917796) (quad 23203488 23491072 23780548 24071916))) (n (n (quad 24365176 24660328 24957372 25256308) (quad 25557136 25859856 26164468 26470972)) (n (quad 26779368 27089656 27401836 27715908) (quad 28031872 28349728 28669476 28991116))))))) (n (n (n (n (n (n (quad 29314648 29640072 29967388 30296596) (quad 30627696 30960688 31295572 31632348)) (n (quad 31971016 32311576 32654028 32998372) (quad 33344608 33692736 34042756 34394668))) (n (n (quad 34748472 35104168 35461756 35821236) (quad 36182608 36545872 36911028 37278076)) (n (quad 37647016 38017848 38390572 38765188) (quad 39141696 39520096 39900388 40282572)))) (n (n (n (quad 40666648 41052616 41440476 41830228) (quad 42221872 42615408 43010836 43408156)) (n (quad 43807368 44208472 44611468 45016356) (quad 45423136 45831808 46242372 46654828))) (n (n (quad 47069176 47485416 47903548 48323572) (quad 48745488 49169296 49594996 50022588)) (n (quad 50452072 50883448 51316716 51751876) (quad 52188928 52627872 53068708 53511436))))) (n (n (n (n (quad 53956056 54402568 54850972 55301268) (quad 55753456 56207536 56663508 57121372)) (n (quad 57581128 58042776 58506316 58971748) (quad 59439072 59908288 60379396 60852396))) (n (n (quad 61327288 61804072 62282748 62763316) (quad 63245776 63730128 64216372 64704508)) (n (quad 65194536 65686456 66180268 66675972) (quad 67173568 67673056 68174436 68677708)))) (n (n (n (quad 69182872 69689928 70198876 70709716) (quad 71222448 71737072 72253588 72771996)) (n (quad 73292296 73814488 74338572 74864548) (quad 75392416 75922176 76453828 76987372))) (n (n (quad 77522808 78060136 78599356 79140468) (quad 79683472 80228368 80775156 81323836)) (n (quad 81874408 82426872 82981228 83537476) (quad 84095616 84655648 85217572 85781388)))))) (n (n (n (n (n (quad 86347096 86914696 87484188 88055572) (quad 88628848 89204016 89781076 90360028)) (n (quad 90940872 91523608 92108236 92694756) (quad 93283168 93873472 94465668 95059756))) (n (n (quad 95655736 96253608 96853372 97455028) (quad 98058576 98664016 99271348 99880572)) (n (quad 100491688 101104696 101719596 102336388) (quad 102955072 103575648 104198116 104822476)))) (n (n (n (quad 105448728 106076872 106706908 107338836) (quad 107972656 108608368 109245972 109885468)) (n (quad 110526856 111170136 111815308 112462372) (quad 113111328 113762176 114414916 115069548))) (n (n (quad 115726072 116384488 117044796 117706996) (quad 118371088 119037072 119704948 120374716)) (n (quad 121046376 121719928 122395372 123072708) (quad 123751936 124433056 125116068 125800972))))) (n (n (n (n (quad 126487768 127176456 127867036 128559508) (quad 129253872 129950128 130648276 131348316)) (n (quad 132050248 132754072 133459788 134167396) (quad 134876896 135588288 136301572 137016748))) (n (n (quad 137733816 138452776 139173628 139896372) (quad 140621008 141347536 142075956 142806268)) (n (quad 143538472 144272568 145008556 145746436) (quad 146486208 147227872 147971428 148716876)))) (n (n (n (quad 149464216 150213448 150964572 151717588) (quad 152472496 153229296 153987988 154748572)) (n (quad 155511048 156275416 157041676 157809828) (quad 158579872 159351808 160125636 160901356))) (n (n (quad 161678968 162458472 163239868 164023156) (quad 164808336 165595408 166384372 167175228)) (n (quad 167967976 168762616 169559148 170357572) (quad 171157888 171960096 172764196 173570188))))))))
private theorem hpT_g3_1_10 : buildWUTables 85 42 = (pB_g3_1_10, pT_g3_1_10) := by decide +kernel
private def pTbl_g3_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g3_1_10, pT_g3_1_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g3_1_2_10 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) := by decide +kernel
private def ivs_g3_1_2 : List AQInterval := [⟨10, 238, 13, 262139, 513401, 52956251061, 48878268800, 0⟩, ⟨10, 244, 12, 513402, 708326, 8179106467, 5428327712, 0⟩, ⟨10, 253, 11, 708327, 942910, 2389013714, 262686464, 0⟩, ⟨10, 191, 0, 942911, 3930000, 0, 0, 0⟩]
private def mask_g3_1_2 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_2 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (455026, 73529742, 25112516, 14146733744)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_2 : checkProfileCanon false 2 3 1 ivs_g3_1_2 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_2) (mask := mask_g3_1_2) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_2 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_2_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_3_10 : statsWU 281 85 42 = (453134, 72996198, 25005618, 13996274336) := by decide +kernel
private def ivs_g3_1_3 : List AQInterval := [⟨10, 250, 13, 393210, 671220, 2459493965, 0, 0⟩, ⟨10, 251, 11, 671221, 874336, 50037567056, 45135491305, 0⟩, ⟨10, 258, 10, 874337, 1127796, 27377054961, 20059767405, 0⟩, ⟨10, 190, 0, 1127797, 3930000, 0, 0, 0⟩]
private def mask_g3_1_3 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (453134, 72996198, 25005618, 13996274336)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_3 : checkProfileCanon false 3 3 1 ivs_g3_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_3) (mask := mask_g3_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_3_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_4_10 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) := by decide +kernel
private def ivs_g3_1_4 : List AQInterval := [⟨10, 254, 12, 524281, 816642, 7356348380, 4980453385, 0⟩, ⟨10, 261, 11, 816643, 1035166, 10185398554, 7930419687, 0⟩, ⟨10, 260, 9, 1035167, 1309986, 32399579473, 30664311549, 0⟩, ⟨10, 190, 0, 1309987, 3930000, 0, 0, 0⟩]
private def mask_g3_1_4 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (451242, 72464546, 24898720, 13846880124)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_4 : checkProfileCanon false 4 3 1 ivs_g3_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_4) (mask := mask_g3_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_4_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_5_10 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) := by decide +kernel
private def ivs_g3_1_5 : List AQInterval := [⟨10, 256, 11, 655352, 892702, 50449749831, 46221334406, 0⟩, ⟨10, 258, 10, 892703, 1107407, 12452486931, 10517946514, 0⟩, ⟨10, 264, 9, 1107408, 1378699, 24650537716, 22870672606, 0⟩, ⟨10, 197, 0, 1378700, 3930000, 518012348524, 517965477040, 0⟩]
private def mask_g3_1_5 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (449350, 71934786, 24791822, 13698547324)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_5 : checkProfileCanon false 5 3 1 ivs_g3_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_5) (mask := mask_g3_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_5_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_6_10 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) := by decide +kernel
private def ivs_g3_1_6 : List AQInterval := [⟨10, 266, 11, 786423, 1055245, 4586479276, 2368145974, 0⟩, ⟨10, 260, 9, 1055246, 1280433, 33285110463, 31551087109, 0⟩, ⟨10, 265, 8, 1280434, 1579006, 63206632469, 61079895205, 0⟩, ⟨10, 195, 0, 1579007, 3930000, 528026446914, 528165023465, 0⟩]
private def mask_g3_1_6 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (447458, 71406918, 24684924, 13551272152)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_6 : checkProfileCanon false 6 3 1 ivs_g3_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_6) (mask := mask_g3_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_6_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_7_10 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) := by decide +kernel
private def ivs_g3_1_7 : List AQInterval := [⟨10, 266, 10, 917494, 1199255, 25837395689, 23833975761, 0⟩, ⟨10, 269, 9, 1199256, 1457743, 8248364168, 6327245816, 0⟩, ⟨10, 274, 8, 1457744, 1790261, 20391644481, 18798776522, 0⟩, ⟨10, 194, 0, 1790262, 3930000, 0, 0, 0⟩]
private def mask_g3_1_7 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (445566, 70880942, 24578026, 13405050824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_7 : checkProfileCanon false 7 3 1 ivs_g3_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_7) (mask := mask_g3_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_7_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_8_10 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) := by decide +kernel
private def ivs_g3_1_8 : List AQInterval := [⟨10, 274, 10, 1048565, 1307560, 0, 0, 0⟩, ⟨10, 276, 9, 1307561, 1579744, 291072011, 0, 0⟩, ⟨10, 280, 8, 1579745, 1919566, 0, 0, 0⟩, ⟨10, 195, 0, 1919567, 3930000, 510820497754, 510878465532, 0⟩]
private def mask_g3_1_8 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (443674, 70356858, 24471128, 13259879556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_8 : checkProfileCanon false 8 3 1 ivs_g3_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_8) (mask := mask_g3_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_8_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_9_10 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) := by decide +kernel
private def ivs_g3_1_9 : List AQInterval := [⟨10, 273, 9, 1179636, 1455941, 42992804532, 39808847671, 0⟩, ⟨10, 273, 8, 1455942, 1737418, 22035123046, 20451467816, 0⟩, ⟨10, 276, 7, 1737419, 2118513, 33014036346, 31646620154, 0⟩, ⟨10, 194, 0, 2118514, 3930000, 414830257298, 415096453777, 0⟩]
private def mask_g3_1_9 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (441782, 69834666, 24364230, 13115754564)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_9 : checkProfileCanon false 9 3 1 ivs_g3_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_9) (mask := mask_g3_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_9_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_10_10 : statsWU 274 85 42 = (439890, 69314366, 24257332, 12972672064) := by decide +kernel
private def ivs_g3_1_10 : List AQInterval := [⟨10, 282, 9, 1310707, 1618390, 11214207227, 9387682732, 0⟩, ⟨10, 282, 8, 1618391, 1933326, 0, 0, 0⟩, ⟨10, 285, 7, 1933327, 2348554, 3903965440, 2525906334, 0⟩, ⟨10, 191, 0, 2348555, 3930000, 0, 0, 0⟩]
private def mask_g3_1_10 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (439890, 69314366, 24257332, 12972672064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_10 : checkProfileCanon false 10 3 1 ivs_g3_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_10) (mask := mask_g3_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_10_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_11_10 : statsWU 273 85 42 = (437998, 68795958, 24150434, 12830628272) := by decide +kernel
private def ivs_g3_1_11 : List AQInterval := [⟨10, 280, 9, 1441778, 1521848, 0, 0, 0⟩, ⟨10, 279, 8, 1521849, 1811933, 39121647224, 37453445436, 0⟩, ⟨10, 279, 7, 1811934, 2164969, 30197004108, 28796907752, 0⟩, ⟨10, 266, 5, 2164970, 2657304, 138531228959, 137193232543, 0⟩, ⟨10, 184, 0, 2657305, 3930000, 0, 0, 0⟩]
private def mask_g3_1_11 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (437998, 68795958, 24150434, 12830628272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_11 : checkProfileCanon false 11 3 1 ivs_g3_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_11) (mask := mask_g3_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_11_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_12_10 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) := by decide +kernel
private def ivs_g3_1_12 : List AQInterval := [⟨10, 282, 8, 1572849, 1886506, 7884913541, 6083848540, 0⟩, ⟨10, 282, 7, 1886507, 2239359, 10904344728, 8568923157, 0⟩, ⟨10, 284, 6, 2239360, 2717731, 50742188155, 48756156895, 0⟩, ⟨10, 190, 0, 2717732, 3930000, 0, 0, 0⟩]
private def mask_g3_1_12 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (436106, 68279442, 24043536, 12689619404)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_12 : checkProfileCanon false 12 3 1 ivs_g3_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_12) (mask := mask_g3_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_12_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_13_10 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) := by decide +kernel
private def ivs_g3_1_13 : List AQInterval := [⟨10, 291, 8, 1703920, 2020393, 5244927483, 3586209903, 0⟩, ⟨10, 289, 7, 2020394, 2390674, 10974956079, 9546838484, 0⟩, ⟨10, 289, 6, 2390675, 2896372, 691084708, 0, 0⟩, ⟨10, 189, 0, 2896373, 3930000, 0, 0, 0⟩]
private def mask_g3_1_13 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (434214, 67764818, 23936638, 12549641676)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_13 : checkProfileCanon false 13 3 1 ivs_g3_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_13) (mask := mask_g3_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_13_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_14_10 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) := by decide +kernel
private def ivs_g3_1_14 : List AQInterval := [⟨10, 281, 7, 1834991, 2145041, 41642193080, 39679561674, 0⟩, ⟨10, 278, 6, 2145042, 2505987, 52284205058, 50762776804, 0⟩, ⟨10, 294, 6, 2505988, 3014228, 6428693964, 5219611743, 0⟩, ⟨10, 192, 0, 3014229, 3930000, 349946968552, 350421988186, 0⟩]
private def mask_g3_1_14 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (432322, 67252086, 23829740, 12410691304)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_14 : checkProfileCanon false 14 3 1 ivs_g3_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_14) (mask := mask_g3_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_14_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_15_10 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) := by decide +kernel
private def ivs_g3_1_15 : List AQInterval := [⟨10, 288, 7, 1966062, 2326576, 12276357315, 10873043137, 0⟩, ⟨10, 287, 6, 2326577, 2770665, 39373318213, 38143203695, 0⟩, ⟨10, 266, 4, 2770666, 3399482, 140302248709, 139355369319, 0⟩, ⟨10, 182, 0, 3399483, 3930000, 0, 0, 0⟩]
private def mask_g3_1_15 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (430430, 66741246, 23722842, 12272764504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_15 : checkProfileCanon false 15 3 1 ivs_g3_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_15) (mask := mask_g3_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_15_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_16_10 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) := by decide +kernel
private def ivs_g3_1_16 : List AQInterval := [⟨10, 295, 7, 2097133, 2467403, 2089855606, 554660969, 0⟩, ⟨10, 292, 6, 2467404, 2928087, 7961470537, 6770171889, 0⟩, ⟨10, 270, 4, 2928088, 3598456, 115108204530, 114176899950, 0⟩, ⟨10, 181, 0, 3598457, 3930000, 0, 0, 0⟩]
private def mask_g3_1_16 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (428538, 66232298, 23615944, 12135857492)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_16 : checkProfileCanon false 16 3 1 ivs_g3_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_16) (mask := mask_g3_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_16_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_17_10 : statsWU 267 85 42 = (426646, 65725242, 23509046, 11999966484) := by decide +kernel
private def ivs_g3_1_17 : List AQInterval := [⟨10, 300, 7, 2228204, 2506804, 0, 0, 0⟩, ⟨10, 294, 6, 2506805, 2959389, 12770577349, 11560041061, 0⟩, ⟨10, 292, 5, 2959390, 3597074, 31200594685, 30203102209, 0⟩, ⟨10, 189, 0, 3597075, 3930000, 0, 0, 0⟩]
private def mask_g3_1_17 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (426646, 65725242, 23509046, 11999966484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_17 : checkProfileCanon false 17 3 1 ivs_g3_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_17) (mask := mask_g3_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_17_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_18_10 : statsWU 266 85 42 = (424754, 65220078, 23402148, 11865087696) := by decide +kernel
private def ivs_g3_1_18 : List AQInterval := [⟨10, 289, 6, 2359275, 2761005, 40642104195, 38987328566, 0⟩, ⟨10, 284, 5, 2761006, 3262264, 60537152427, 58503160401, 0⟩, ⟨10, 255, 3, 3262265, 3930000, 198943374641, 197903944425, 0⟩]
private def mask_g3_1_18 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (424754, 65220078, 23402148, 11865087696)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_18 : checkProfileCanon false 18 3 1 ivs_g3_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_18) (mask := mask_g3_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_18_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_19_10 : statsWU 265 85 42 = (422862, 64716806, 23295250, 11731217344) := by decide +kernel
private def ivs_g3_1_19 : List AQInterval := [⟨10, 295, 6, 2490346, 2940955, 15712828379, 14501528406, 0⟩, ⟨10, 290, 5, 2940956, 3506528, 23225297465, 22241623520, 0⟩, ⟨10, 255, 3, 3506529, 3930000, 134271993502, 133730409370, 0⟩]
private def mask_g3_1_19 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (422862, 64716806, 23295250, 11731217344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_19 : checkProfileCanon false 19 3 1 ivs_g3_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_19) (mask := mask_g3_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_20_10 : statsWU 264 85 42 = (420970, 64215426, 23188352, 11598351644) := by decide +kernel
private def ivs_g3_1_20 : List AQInterval := [⟨10, 301, 6, 2621417, 3081422, 6233635003, 4927153937, 0⟩, ⟨10, 295, 5, 3081423, 3678436, 9094921925, 7694226272, 0⟩, ⟨10, 256, 3, 3678437, 3930000, 123880710269, 123259432329, 0⟩]
private def mask_g3_1_20 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (420970, 64215426, 23188352, 11598351644)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_20 : checkProfileCanon false 20 3 1 ivs_g3_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_20) (mask := mask_g3_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_21_10 : statsWU 263 85 42 = (419078, 63715938, 23081454, 11466486812) := by decide +kernel
private def ivs_g3_1_21 : List AQInterval := [⟨10, 307, 6, 2752488, 3199900, 0, 0, 0⟩, ⟨10, 299, 5, 3199901, 3802004, 456619251, 0, 0⟩, ⟨10, 258, 3, 3802005, 3930000, 111626212389, 111023086858, 0⟩]
private def mask_g3_1_21 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (419078, 63715938, 23081454, 11466486812)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_21 : checkProfileCanon false 21 3 1 ivs_g3_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_21) (mask := mask_g3_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_21_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_22_10 : statsWU 262 85 42 = (417186, 63218342, 22974556, 11335619064) := by decide +kernel
private def ivs_g3_1_22 : List AQInterval := [⟨10, 288, 5, 2883559, 3323951, 56663856747, 55318169676, 0⟩, ⟨10, 304, 5, 3323952, 3915783, 14584581768, 13486830248, 0⟩, ⟨10, 259, 3, 3915784, 3930000, 118289076841, 117526609451, 0⟩]
private def mask_g3_1_22 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (417186, 63218342, 22974556, 11335619064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_22 : checkProfileCanon false 22 3 1 ivs_g3_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_22) (mask := mask_g3_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_23_10 : statsWU 261 85 42 = (415294, 62722638, 22867658, 11205744616) := by decide +kernel
private def ivs_g3_1_23 : List AQInterval := [⟨10, 294, 5, 3014630, 3543957, 36492872494, 35228371101, 0⟩, ⟨10, 279, 4, 3543958, 3930000, 0, 0, 0⟩]
private def mask_g3_1_23 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (415294, 62722638, 22867658, 11205744616)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_23 : checkProfileCanon false 23 3 1 ivs_g3_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_23) (mask := mask_g3_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_24_10 : statsWU 260 85 42 = (413402, 62228826, 22760760, 11076859684) := by decide +kernel
private def ivs_g3_1_24 : List AQInterval := [⟨10, 299, 5, 3145701, 3714532, 18885180815, 17106256913, 0⟩, ⟨10, 279, 4, 3714533, 3930000, 0, 0, 0⟩]
private def mask_g3_1_24 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (413402, 62228826, 22760760, 11076859684)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_24 : checkProfileCanon false 24 3 1 ivs_g3_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_24) (mask := mask_g3_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_25_10 : statsWU 259 85 42 = (411510, 61736906, 22653862, 10948960484) := by decide +kernel
private def ivs_g3_1_25 : List AQInterval := [⟨10, 304, 5, 3276772, 3873445, 4774767221, 3725599810, 0⟩, ⟨10, 280, 4, 3873446, 3930000, 0, 0, 0⟩]
private def mask_g3_1_25 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (411510, 61736906, 22653862, 10948960484)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_25 : checkProfileCanon false 25 3 1 ivs_g3_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_25) (mask := mask_g3_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_26_10 : statsWU 258 85 42 = (409618, 61246878, 22546964, 10822043232) := by decide +kernel
private def ivs_g3_1_26 : List AQInterval := [⟨10, 307, 5, 3407843, 3930000, 0, 0, 0⟩]
private def mask_g3_1_26 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (409618, 61246878, 22546964, 10822043232)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_26 : checkProfileCanon false 26 3 1 ivs_g3_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_26) (mask := mask_g3_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_26_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_27_10 : statsWU 257 85 42 = (407726, 60758742, 22440066, 10696104144) := by decide +kernel
private def ivs_g3_1_27 : List AQInterval := [⟨10, 281, 4, 3538914, 3930000, 57538337280, 56410872952, 0⟩]
private def mask_g3_1_27 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (407726, 60758742, 22440066, 10696104144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_27 : checkProfileCanon false 27 3 1 ivs_g3_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_27) (mask := mask_g3_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_27_10.symm)
    (by decide +kernel)

private theorem hst_g3_1_28_10 : statsWU 256 85 42 = (405834, 60272498, 22333168, 10571139436) := by decide +kernel
private def ivs_g3_1_28 : List AQInterval := [⟨10, 282, 4, 3669985, 3930000, 16703778408, 15821508567, 0⟩]
private def mask_g3_1_28 (i : Nat) : Bool := (i == 10)
private def pSt_g3_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (405834, 60272498, 22333168, 10571139436)
  | _ => (0, 0, 0, 0)
private theorem hpr_g3_1_28 : checkProfileCanon false 28 3 1 ivs_g3_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g3_1) (ySt := yStLit) (pSt := pSt_g3_1_28) (mask := mask_g3_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g3_1_10.symm)
    (by intro i hi; unfold mask_g3_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g3_1_28_10.symm)
    (by decide +kernel)

theorem groupLo_3_1_ok (d : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 3 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact ⟨ivs_g3_1_2, hpr_g3_1_2⟩
  | 3 => exact ⟨ivs_g3_1_3, hpr_g3_1_3⟩
  | 4 => exact ⟨ivs_g3_1_4, hpr_g3_1_4⟩
  | 5 => exact ⟨ivs_g3_1_5, hpr_g3_1_5⟩
  | 6 => exact ⟨ivs_g3_1_6, hpr_g3_1_6⟩
  | 7 => exact ⟨ivs_g3_1_7, hpr_g3_1_7⟩
  | 8 => exact ⟨ivs_g3_1_8, hpr_g3_1_8⟩
  | 9 => exact ⟨ivs_g3_1_9, hpr_g3_1_9⟩
  | 10 => exact ⟨ivs_g3_1_10, hpr_g3_1_10⟩
  | 11 => exact ⟨ivs_g3_1_11, hpr_g3_1_11⟩
  | 12 => exact ⟨ivs_g3_1_12, hpr_g3_1_12⟩
  | 13 => exact ⟨ivs_g3_1_13, hpr_g3_1_13⟩
  | 14 => exact ⟨ivs_g3_1_14, hpr_g3_1_14⟩
  | 15 => exact ⟨ivs_g3_1_15, hpr_g3_1_15⟩
  | 16 => exact ⟨ivs_g3_1_16, hpr_g3_1_16⟩
  | 17 => exact ⟨ivs_g3_1_17, hpr_g3_1_17⟩
  | 18 => exact ⟨ivs_g3_1_18, hpr_g3_1_18⟩
  | 19 => exact ⟨ivs_g3_1_19, hpr_g3_1_19⟩
  | 20 => exact ⟨ivs_g3_1_20, hpr_g3_1_20⟩
  | 21 => exact ⟨ivs_g3_1_21, hpr_g3_1_21⟩
  | 22 => exact ⟨ivs_g3_1_22, hpr_g3_1_22⟩
  | 23 => exact ⟨ivs_g3_1_23, hpr_g3_1_23⟩
  | 24 => exact ⟨ivs_g3_1_24, hpr_g3_1_24⟩
  | 25 => exact ⟨ivs_g3_1_25, hpr_g3_1_25⟩
  | 26 => exact ⟨ivs_g3_1_26, hpr_g3_1_26⟩
  | 27 => exact ⟨ivs_g3_1_27, hpr_g3_1_27⟩
  | 28 => exact ⟨ivs_g3_1_28, hpr_g3_1_28⟩
  | _ + 29 => omega

private def pB_g4_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1848 3737 5666) (quad 9439 13291 17220 22986)) (n (quad 28866 34857 42675 50639) (quad 58745 68665 78760 89025))) (n (n (quad 101088 113352 125811 140049) (quad 154511 169190 185626 202306)) (n (quad 219222 237870 256779 275940) (quad 296805 317945 339350 362428)))) (n (n (n (quad 385792 409431 434709 460281) (quad 486135 513591 541346 569387)) (n (quad 598990 628894 659085 690795) (quad 722806 755104 788878 822953))) (n (n (quad 857315 893110 929206 965589) (quad 1003362 1041436 1079797 1119505)) (n (quad 1159514 1199810 1241410 1283311) (quad 1325499 1368948 1412698 1456735))))) (n (n (n (n (quad 1501990 1547546 1593389 1640407) (quad 1687726 1735332 1784070 1833109)) (n (quad 1882435 1932850 1983566 2034569) (quad 2086618 2138968 2191605 2245245))) (n (n (quad 2299186 2353414 2408602 2464091) (quad 2519867 2576560 2633554 2690835)) (n (quad 2748990 2807446 2866189 2925763) (quad 2985638 3045800 3106750 3168001)))) (n (n (n (quad 3229539 3291822 3354406 3417277) (quad 3480850 3544724 3608885 3673705)) (n (quad 3738826 3804234 3870258 3936583) (quad 4003195 4070380 4137866 4205639))) (n (n (quad 4273942 4342546 4411437 4480815) (quad 4550494 4620460 4690870 4761581)) (n (quad 4832579 4903978 4975678 5047665) (quad 5120010 5192656 5265589 5338837)))))) (n (n (n (n (n (quad 5412386 5486222 5560331 5634700) (quad 5709316 5784166 5859238 5934520)) (n (quad 6010000 6085667 6161510 6237518) (quad 6313681 6389989 6466432 6543001))) (n (n (quad 6619687 6696481 6773375 6850361) (quad 6927431 7004578 7081795 7159075)) (n (quad 7236412 7313800 7391233 7468706) (quad 7546214 7623752 7701316 7778902)))) (n (n (n (quad 7856506 7934125 8011756 8089396) (quad 8167043 8244695 8322350 8400007)) (n (quad 8477665 8555323 8632981 8710639) (quad 8788297 8865955 8943613 9021271))) (n (n (quad 9098929 9176587 9254245 9331903) (quad 9409561 9487219 9564877 9642535)) (n (quad 9720193 9797851 9875509 9953167) (quad 10030825 10108483 10186141 10263799))))) (n (n (n (n (quad 10341457 10419115 10496773 10574431) (quad 10652089 10729747 10807405 10885063)) (n (quad 10962721 11040379 11118037 11195695) (quad 11273353 11351011 11428669 11506327))) (n (n (quad 11583985 11661643 11739301 11816959) (quad 11894617 11972275 12049933 12127591)) (n (quad 12205249 12282907 12360565 12438223) (quad 12515881 12593539 12671197 12748855)))) (n (n (n (quad 12826513 12904171 12981829 13059487) (quad 13137145 13214803 13292461 13370119)) (n (quad 13447777 13525435 13603093 13680751) (quad 13758409 13836067 13913725 13991383))) (n (n (quad 14069041 14146699 14224357 14302015) (quad 14379673 14457331 14534989 14612647)) (n (quad 14690305 14767963 14845621 14923279) (quad 15000937 15078595 15156253 15233911))))))) (n (n (n (n (n (n (quad 15311569 15389227 15466885 15544543) (quad 15622201 15699859 15777517 15855175)) (n (quad 15932833 16010491 16088149 16165807) (quad 16243465 16321123 16398781 16476439))) (n (n (quad 16554097 16631755 16709413 16787071) (quad 16864729 16942387 17020045 17097703)) (n (quad 17175361 17253019 17330677 17408335) (quad 17485993 17563651 17641309 17718967)))) (n (n (n (quad 17796625 17874283 17951941 18029599) (quad 18107257 18184915 18262573 18340231)) (n (quad 18417889 18495547 18573205 18650863) (quad 18728521 18806179 18883837 18961495))) (n (n (quad 19039153 19116811 19194469 19272127) (quad 19349785 19427443 19505101 19582759)) (n (quad 19660417 19738075 19815733 19893391) (quad 19971049 20048707 20126365 20204023))))) (n (n (n (n (quad 20281681 20359339 20436997 20514655) (quad 20592313 20669971 20747629 20825287)) (n (quad 20902945 20980603 21058261 21135919) (quad 21213577 21291235 21368893 21446551))) (n (n (quad 21524209 21601867 21679525 21757183) (quad 21834841 21912499 21990157 22067815)) (n (quad 22145473 22223131 22300789 22378447) (quad 22456105 22533763 22611421 22689079)))) (n (n (n (quad 22766737 22844395 22922053 22999711) (quad 23077369 23155027 23232685 23310343)) (n (quad 23388001 23465659 23543317 23620975) (quad 23698633 23776291 23853949 23931607))) (n (n (quad 24009265 24086923 24164581 24242239) (quad 24319897 24397555 24475213 24552871)) (n (quad 24630529 24708187 24785845 24863503) (quad 24941161 25018819 25096477 25174135)))))) (n (n (n (n (n (quad 25251793 25329451 25407109 25484767) (quad 25562425 25640083 25717741 25795399)) (n (quad 25873057 25950715 26028373 26106031) (quad 26183689 26261347 26339005 26416663))) (n (n (quad 26494321 26571979 26649637 26727295) (quad 26804953 26882611 26960269 27037927)) (n (quad 27115585 27193243 27270901 27348559) (quad 27426217 27503875 27581533 27659191)))) (n (n (n (quad 27736849 27814507 27892165 27969823) (quad 28047481 28125139 28202797 28280455)) (n (quad 28358113 28435771 28513429 28591087) (quad 28668745 28746403 28824061 28901719))) (n (n (quad 28979377 29057035 29134693 29212351) (quad 29290009 29367667 29445325 29522983)) (n (quad 29600641 29678299 29755957 29833615) (quad 29911273 29988931 30066589 30144247))))) (n (n (n (n (quad 30221905 30299563 30377221 30454879) (quad 30532537 30610195 30687853 30765511)) (n (quad 30843169 30920827 30998485 31076143) (quad 31153801 31231459 31309117 31386775))) (n (n (quad 31464433 31542091 31619749 31697407) (quad 31775065 31852723 31930381 32008039)) (n (quad 32085697 32163355 32241013 32318671) (quad 32396329 32473987 32551645 32629303)))) (n (n (n (quad 32706961 32784619 32862277 32939935) (quad 33017593 33095251 33172909 33250567)) (n (quad 33328225 33405883 33483541 33561199) (quad 33638857 33716515 33794173 33871831))) (n (n (quad 33949489 34027147 34104805 34182463) (quad 34260121 34337779 34415437 34493095)) (n (quad 34570753 34648411 34726069 34803727) (quad 34881385 34959043 35036701 35114359))))))))
private def pT_g4_1_10 : BTree Nat := (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70496 76626 83143))) (n (n (quad 90061 97395 105159 113367) (quad 122034 131174 140801 150930)) (n (quad 161575 172750 184470 196749) (quad 209601 223041 237083 251741))))) (n (n (n (n (quad 267030 282964 299557 316824) (quad 334779 353436 372810 392915)) (n (quad 413765 435375 457759 480931) (quad 504906 529698 555321 581790))) (n (n (quad 609119 637322 666414 696409) (quad 727321 759165 791955 825705)) (n (quad 860430 896144 932861 970596) (quad 1009363 1049176 1090050 1131999)))) (n (n (n (quad 1175037 1219179 1264439 1310831) (quad 1358370 1407070 1456945 1508010)) (n (quad 1560279 1613766 1668486 1724453) (quad 1781681 1840185 1899979 1961077))) (n (n (quad 2023494 2087244 2152341 2218800) (quad 2286635 2355860 2426490 2498539)) (n (quad 2572021 2646951 2723343 2801211) (quad 2880570 2961434 3043817 3127734)))))) (n (n (n (n (n (quad 3213199 3300226 3388829 3479021) (quad 3570815 3664224 3759260 3855935)) (n (quad 3954261 4054249 4155910 4259255) (quad 4364294 4471037 4579494 4689674))) (n (n (quad 4801586 4915239 5030641 5147800) (quad 5266724 5387420 5509895 5634156)) (n (quad 5760209 5888060 6017715 6149179) (quad 6282457 6417554 6554474 6693221)))) (n (n (n (quad 6833799 6976211 7120460 7266549) (quad 7414480 7564255 7715876 7869344)) (n (quad 8024660 8181825 8340839 8501702) (quad 8664414 8828975 8995385 9163644))) (n (n (quad 9333752 9505709 9679515 9855170) (quad 10032674 10212027 10393229 10576280)) (n (quad 10761180 10947929 11136527 11326974) (quad 11519270 11713415 11909409 12107252))))) (n (n (n (n (quad 12306944 12508485 12711875 12917114) (quad 13124202 13333139 13543925 13756560)) (n (quad 13971044 14187377 14405559 14625590) (quad 14847470 15071199 15296777 15524204))) (n (n (quad 15753480 15984605 16217579 16452402) (quad 16689074 16927595 17167965 17410184)) (n (quad 17654252 17900169 18147935 18397550) (quad 18649014 18902327 19157489 19414500)))) (n (n (n (quad 19673360 19934069 20196627 20461034) (quad 20727290 20995395 21265349 21537152)) (n (quad 21810804 22086305 22363655 22642854) (quad 22923902 23206799 23491545 23778140))) (n (n (quad 24066584 24356877 24649019 24943010) (quad 25238850 25536539 25836077 26137464)) (n (quad 26440700 26745785 27052719 27361502) (quad 27672134 27984615 28298945 28615124))))))) (n (n (n (n (n (n (quad 28933152 29253029 29574755 29898330) (quad 30223754 30551027 30880149 31211120)) (n (quad 31543940 31878609 32215127 32553494) (quad 32893710 33235775 33579689 33925452))) (n (n (quad 34273064 34622525 34973835 35326994) (quad 35682002 36038859 36397565 36758120)) (n (quad 37120524 37484777 37850879 38218830) (quad 38588630 38960279 39333777 39709124)))) (n (n (n (quad 40086320 40465365 40846259 41229002) (quad 41613594 42000035 42388325 42778464)) (n (quad 43170452 43564289 43959975 44357510) (quad 44756894 45158127 45561209 45966140))) (n (n (quad 46372920 46781549 47192027 47604354) (quad 48018530 48434555 48852429 49272152)) (n (quad 49693724 50117145 50542415 50969534) (quad 51398502 51829319 52261985 52696500))))) (n (n (n (n (quad 53132864 53571077 54011139 54453050) (quad 54896810 55342419 55789877 56239184)) (n (quad 56690340 57143345 57598199 58054902) (quad 58513454 58973855 59436105 59900204))) (n (n (quad 60366152 60833949 61303595 61775090) (quad 62248434 62723627 63200669 63679560)) (n (quad 64160300 64642889 65127327 65613614) (quad 66101750 66591735 67083569 67577252)))) (n (n (n (quad 68072784 68570165 69069395 69570474) (quad 70073402 70578179 71084805 71593280)) (n (quad 72103604 72615777 73129799 73645670) (quad 74163390 74682959 75204377 75727644))) (n (n (quad 76252760 76779725 77308539 77839202) (quad 78371714 78906075 79442285 79980344)) (n (quad 80520252 81062009 81605615 82151070) (quad 82698374 83247527 83798529 84351380)))))) (n (n (n (n (n (quad 84906080 85462629 86021027 86581274) (quad 87143370 87707315 88273109 88840752)) (n (quad 89410244 89981585 90554775 91129814) (quad 91706702 92285439 92866025 93448460))) (n (n (quad 94032744 94618877 95206859 95796690) (quad 96388370 96981899 97577277 98174504)) (n (quad 98773580 99374505 99977279 100581902) (quad 101188374 101796695 102406865 103018884)))) (n (n (n (quad 103632752 104248469 104866035 105485450) (quad 106106714 106729827 107354789 107981600)) (n (quad 108610260 109240769 109873127 110507334) (quad 111143390 111781295 112421049 113062652))) (n (n (quad 113706104 114351405 114998555 115647554) (quad 116298402 116951099 117605645 118262040)) (n (quad 118920284 119580377 120242319 120906110) (quad 121571750 122239239 122908577 123579764))))) (n (n (n (n (quad 124252800 124927685 125604419 126283002) (quad 126963434 127645715 128329845 129015824)) (n (quad 129703652 130393329 131084855 131778230) (quad 132473454 133170527 133869449 134570220))) (n (n (quad 135272840 135977309 136683627 137391794) (quad 138101810 138813675 139527389 140242952)) (n (quad 140960364 141679625 142400735 143123694) (quad 143848502 144575159 145303665 146034020)))) (n (n (n (quad 146766224 147500277 148236179 148973930) (quad 149713530 150454979 151198277 151943424)) (n (quad 152690420 153439265 154189959 154942502) (quad 155696894 156453135 157211225 157971164))) (n (n (quad 158732952 159496589 160262075 161029410) (quad 161798594 162569627 163342509 164117240)) (n (quad 164893820 165672249 166452527 167234654) (quad 168018630 168804455 169592129 170381652))))))))
private theorem hpT_g4_1_10 : buildWUTables 84 42 = (pB_g4_1_10, pT_g4_1_10) := by decide +kernel
private def pTbl_g4_1 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 10 => (pB_g4_1_10, pT_g4_1_10)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g4_1_3_10 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) := by decide +kernel
private def ivs_g4_1_3 : List AQInterval := [⟨10, 246, 10, 390609, 800867, 2415591530, 449790189, 0⟩, ⟨10, 245, 8, 800868, 1103795, 53885057811, 51346499790, 0⟩, ⟨10, 222, 3, 1103796, 2175330, 352494082474, 351811815766, 0⟩, ⟨10, 174, 0, 2175331, 3930000, 0, 0, 0⟩]
private def mask_g4_1_3 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_3 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (443760, 71382494, 24208828, 13680636362)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_3 : checkProfileCanon false 3 4 1 ivs_g4_1_3 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_3) (mask := mask_g4_1_3) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_3 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_3_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_4_10 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) := by decide +kernel
private def ivs_g4_1_4 : List AQInterval := [⟨10, 247, 9, 521680, 946243, 41493212038, 39693109491, 0⟩, ⟨10, 253, 8, 946244, 1283796, 25985950397, 24360577630, 0⟩, ⟨10, 226, 3, 1283797, 2435028, 334124421125, 333436136932, 0⟩, ⟨10, 174, 0, 2435029, 3930000, 0, 0, 0⟩]
private def mask_g4_1_4 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_4 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (441911, 70862925, 24105585, 13534637473)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_4 : checkProfileCanon false 4 4 1 ivs_g4_1_4 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_4) (mask := mask_g4_1_4) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_4 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_4_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_5_10 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) := by decide +kernel
private def ivs_g4_1_5 : List AQInterval := [⟨10, 254, 9, 652751, 1089974, 2490073996, 704560332, 0⟩, ⟨10, 260, 8, 1089975, 1434867, 0, 0, 0⟩, ⟨10, 228, 3, 1434868, 2504553, 324779411178, 324107468814, 0⟩, ⟨10, 174, 0, 2504554, 3930000, 0, 0, 0⟩]
private def mask_g4_1_5 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_5 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (440062, 70345205, 24002342, 13389675873)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_5 : checkProfileCanon false 5 4 1 ivs_g4_1_5 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_5) (mask := mask_g4_1_5) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_5 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_5_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_6_10 : statsWU 278 84 42 = (438213, 69829334, 23899099, 13245747864) := by decide +kernel
private def ivs_g4_1_6 : List AQInterval := [⟨10, 250, 8, 783822, 1128210, 68623120787, 66199125673, 0⟩, ⟨10, 262, 8, 1128211, 1458617, 0, 0, 0⟩, ⟨10, 268, 7, 1458618, 1880607, 11688523851, 10271270741, 0⟩, ⟨10, 188, 0, 1880608, 3930000, 0, 0, 0⟩]
private def mask_g4_1_6 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (438213, 69829334, 23899099, 13245747864)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_6 : checkProfileCanon false 6 4 1 ivs_g4_1_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_6) (mask := mask_g4_1_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_6_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_7_10 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) := by decide +kernel
private def ivs_g4_1_7 : List AQInterval := [⟨10, 260, 8, 914893, 1346427, 36552671468, 34940668105, 0⟩, ⟨10, 262, 7, 1346428, 1726523, 8420540439, 6101162463, 0⟩, ⟨10, 243, 4, 1726524, 2404001, 195400313914, 194581853260, 0⟩, ⟨10, 176, 0, 2404002, 3930000, 0, 0, 0⟩]
private def mask_g4_1_7 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (436364, 69315312, 23795856, 13102849748)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_7 : checkProfileCanon false 7 4 1 ivs_g4_1_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_7) (mask := mask_g4_1_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_7_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_8_10 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) := by decide +kernel
private def ivs_g4_1_8 : List AQInterval := [⟨10, 267, 8, 1045964, 1495195, 5718410612, 4122207749, 0⟩, ⟨10, 269, 7, 1495196, 1882433, 0, 0, 0⟩, ⟨10, 247, 4, 1882434, 2572898, 182000432792, 181185075537, 0⟩, ⟨10, 176, 0, 2572899, 3930000, 0, 0, 0⟩]
private def mask_g4_1_8 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (434515, 68803139, 23692613, 12960977827)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_8 : checkProfileCanon false 8 4 1 ivs_g4_1_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_8) (mask := mask_g4_1_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_8_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_9_10 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) := by decide +kernel
private def ivs_g4_1_9 : List AQInterval := [⟨10, 257, 7, 1177035, 1475408, 76645778387, 74171838101, 0⟩, ⟨10, 269, 7, 1475409, 1856680, 10628506555, 9199954429, 0⟩, ⟨10, 272, 6, 1856681, 2348365, 18468668620, 16661474045, 0⟩, ⟨10, 191, 0, 2348366, 3930000, 0, 0, 0⟩]
private def mask_g4_1_9 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (432666, 68292815, 23589370, 12820128403)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_9 : checkProfileCanon false 9 4 1 ivs_g4_1_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_9) (mask := mask_g4_1_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_9_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_10_10 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := by decide +kernel
private def ivs_g4_1_10 : List AQInterval := [⟨10, 267, 7, 1308106, 1723065, 49256142253, 47205439632, 0⟩, ⟨10, 266, 6, 1723066, 2145928, 34902081154, 33720828694, 0⟩, ⟨10, 253, 4, 2145929, 2774946, 169334694864, 168275203636, 0⟩, ⟨10, 180, 0, 2774947, 3930000, 0, 0, 0⟩]
private def mask_g4_1_10 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (430817, 67784340, 23486127, 12680297778)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_10 : checkProfileCanon false 10 4 1 ivs_g4_1_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_10) (mask := mask_g4_1_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_10_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_11_10 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) := by decide +kernel
private def ivs_g4_1_11 : List AQInterval := [⟨10, 274, 7, 1439177, 1896663, 20918730787, 19503981933, 0⟩, ⟨10, 273, 6, 1896664, 2356010, 9426488847, 8244133255, 0⟩, ⟨10, 242, 3, 2356011, 3197692, 243520793973, 242668609524, 0⟩, ⟨10, 174, 0, 3197693, 3930000, 0, 0, 0⟩]
private def mask_g4_1_11 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (428968, 67277714, 23382884, 12541482254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_11 : checkProfileCanon false 11 4 1 ivs_g4_1_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_11) (mask := mask_g4_1_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_11_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_12_10 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) := by decide +kernel
private def ivs_g4_1_12 : List AQInterval := [⟨10, 279, 7, 1570248, 1990517, 0, 0, 0⟩, ⟨10, 277, 6, 1990518, 2448862, 8131057259, 6910309094, 0⟩, ⟨10, 260, 4, 2448863, 3121243, 117447082642, 116464113586, 0⟩, ⟨10, 180, 0, 3121244, 3930000, 0, 0, 0⟩]
private def mask_g4_1_12 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (427119, 66772937, 23279641, 12403678133)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_12 : checkProfileCanon false 12 4 1 ivs_g4_1_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_12) (mask := mask_g4_1_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_12_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_13_10 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) := by decide +kernel
private def ivs_g4_1_13 : List AQInterval := [⟨10, 265, 6, 1701319, 1999504, 67320019138, 65345398768, 0⟩, ⟨10, 278, 6, 1999505, 2448372, 15289207528, 14059747929, 0⟩, ⟨10, 278, 5, 2448373, 3059651, 36476427327, 35252017715, 0⟩, ⟨10, 190, 0, 3059652, 3930000, 0, 0, 0⟩]
private def mask_g4_1_13 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (425270, 66270009, 23176398, 12266881717)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_13 : checkProfileCanon false 13 4 1 ivs_g4_1_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_13) (mask := mask_g4_1_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_13_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_14_10 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) := by decide +kernel
private def ivs_g4_1_14 : List AQInterval := [⟨10, 274, 6, 1832390, 2268812, 43677552714, 41967946389, 0⟩, ⟨10, 270, 5, 2268813, 2746767, 48678044299, 47473535017, 0⟩, ⟨10, 268, 4, 2746768, 3475626, 89386847338, 88446810534, 0⟩, ⟨10, 180, 0, 3475627, 3930000, 0, 0, 0⟩]
private def mask_g4_1_14 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (423421, 65768930, 23073155, 12131089308)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_14 : checkProfileCanon false 14 4 1 ivs_g4_1_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_14) (mask := mask_g4_1_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_14_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_15_10 : statsWU 269 84 42 = (421572, 65269700, 22969912, 11996297208) := by decide +kernel
private def ivs_g4_1_15 : List AQInterval := [⟨10, 281, 6, 1963461, 2455833, 25306461795, 21916942537, 0⟩, ⟨10, 277, 5, 2455834, 3005384, 26444881851, 25221131773, 0⟩, ⟨10, 253, 3, 3005385, 3930000, 149625192344, 149028453462, 0⟩]
private def mask_g4_1_15 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (421572, 65269700, 22969912, 11996297208)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_15 : checkProfileCanon false 15 4 1 ivs_g4_1_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_15) (mask := mask_g4_1_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_15_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_16_10 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) := by decide +kernel
private def ivs_g4_1_16 : List AQInterval := [⟨10, 286, 6, 2094532, 2599960, 0, 0, 0⟩, ⟨10, 282, 5, 2599961, 3179081, 10319148804, 9325893064, 0⟩, ⟨10, 253, 3, 3179082, 3930000, 112039050926, 111471039606, 0⟩]
private def mask_g4_1_16 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (419723, 64772319, 22866669, 11862501719)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_16 : checkProfileCanon false 16 4 1 ivs_g4_1_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_16) (mask := mask_g4_1_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_16_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_17_10 : statsWU 267 84 42 = (417874, 64276787, 22763426, 11729699143) := by decide +kernel
private def ivs_g4_1_17 : List AQInterval := [⟨10, 290, 6, 2225603, 2631582, 0, 0, 0⟩, ⟨10, 283, 5, 2631583, 3194783, 9386285935, 8384987208, 0⟩, ⟨10, 255, 3, 3194784, 3930000, 148989967313, 148095023744, 0⟩]
private def mask_g4_1_17 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (417874, 64276787, 22763426, 11729699143)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_17 : checkProfileCanon false 17 4 1 ivs_g4_1_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_17) (mask := mask_g4_1_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_17_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_18_10 : statsWU 266 84 42 = (416025, 63783104, 22660183, 11597885782) := by decide +kernel
private def ivs_g4_1_18 : List AQInterval := [⟨10, 272, 5, 2356674, 2710410, 57796682480, 56435108224, 0⟩, ⟨10, 286, 5, 2710411, 3274222, 8039878282, 7007962552, 0⟩, ⟨10, 278, 4, 3274223, 3930000, 0, 0, 0⟩]
private def mask_g4_1_18 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (416025, 63783104, 22660183, 11597885782)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_18 : checkProfileCanon false 18 4 1 ivs_g4_1_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_18) (mask := mask_g4_1_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_18_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_19_10 : statsWU 265 84 42 = (414176, 63291270, 22556940, 11467057938) := by decide +kernel
private def ivs_g4_1_19 : List AQInterval := [⟨10, 279, 5, 2487745, 2972113, 37230691614, 35950558893, 0⟩, ⟨10, 272, 4, 2972114, 3562558, 77245258796, 76122556151, 0⟩, ⟨10, 256, 3, 3562559, 3930000, 84995543209, 84386785998, 0⟩]
private def mask_g4_1_19 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (414176, 63291270, 22556940, 11467057938)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_19 : checkProfileCanon false 19 4 1 ivs_g4_1_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_19) (mask := mask_g4_1_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_19_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_20_10 : statsWU 264 84 42 = (412327, 62801285, 22453697, 11337211913) := by decide +kernel
private def ivs_g4_1_20 : List AQInterval := [⟨10, 285, 5, 2618816, 3178262, 20240056640, 18684572839, 0⟩, ⟨10, 279, 4, 3178263, 3875365, 64174277936, 62988712396, 0⟩, ⟨10, 239, 2, 3875366, 3930000, 217679830599, 217226823222, 0⟩]
private def mask_g4_1_20 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (412327, 62801285, 22453697, 11337211913)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_20 : checkProfileCanon false 20 4 1 ivs_g4_1_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_20) (mask := mask_g4_1_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_20_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_21_10 : statsWU 263 84 42 = (410478, 62313149, 22350454, 11208344009) := by decide +kernel
private def ivs_g4_1_21 : List AQInterval := [⟨10, 291, 5, 2749887, 3342953, 14258076502, 13205622550, 0⟩, ⟨10, 279, 4, 3342954, 3930000, 0, 0, 0⟩]
private def mask_g4_1_21 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (410478, 62313149, 22350454, 11208344009)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_21 : checkProfileCanon false 21 4 1 ivs_g4_1_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_21) (mask := mask_g4_1_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_21_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_22_10 : statsWU 262 84 42 = (408629, 61826862, 22247211, 11080450528) := by decide +kernel
private def ivs_g4_1_22 : List AQInterval := [⟨10, 296, 5, 2880958, 3482269, 2375680995, 1349252120, 0⟩, ⟨10, 279, 4, 3482270, 3930000, 0, 0, 0⟩]
private def mask_g4_1_22 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (408629, 61826862, 22247211, 11080450528)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_22 : checkProfileCanon false 22 4 1 ivs_g4_1_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_22) (mask := mask_g4_1_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_22_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_23_10 : statsWU 261 84 42 = (406780, 61342424, 22143968, 10953527772) := by decide +kernel
private def ivs_g4_1_23 : List AQInterval := [⟨10, 300, 5, 3012029, 3519517, 0, 0, 0⟩, ⟨10, 280, 4, 3519518, 3930000, 0, 0, 0⟩]
private def mask_g4_1_23 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (406780, 61342424, 22143968, 10953527772)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_23 : checkProfileCanon false 23 4 1 ivs_g4_1_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_23) (mask := mask_g4_1_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_23_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_24_10 : statsWU 260 84 42 = (404931, 60859835, 22040725, 10827572043) := by decide +kernel
private def ivs_g4_1_24 : List AQInterval := [⟨10, 274, 4, 3143100, 3508930, 78950505797, 77088655342, 0⟩, ⟨10, 280, 4, 3508931, 3930000, 0, 0, 0⟩]
private def mask_g4_1_24 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (404931, 60859835, 22040725, 10827572043)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_24 : checkProfileCanon false 24 4 1 ivs_g4_1_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_24) (mask := mask_g4_1_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_24_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_25_10 : statsWU 259 84 42 = (403082, 60379095, 21937482, 10702579643) := by decide +kernel
private def ivs_g4_1_25 : List AQInterval := [⟨10, 281, 4, 3274171, 3827689, 68434837093, 66934380026, 0⟩, ⟨10, 262, 3, 3827690, 3930000, 102018946529, 100203798494, 0⟩]
private def mask_g4_1_25 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (403082, 60379095, 21937482, 10702579643)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_25 : checkProfileCanon false 25 4 1 ivs_g4_1_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_25) (mask := mask_g4_1_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_25_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_26_10 : statsWU 258 84 42 = (401233, 59900204, 21834239, 10578546874) := by decide +kernel
private def ivs_g4_1_26 : List AQInterval := [⟨10, 282, 4, 3405242, 3930000, 17508014755, 16700579394, 0⟩]
private def mask_g4_1_26 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (401233, 59900204, 21834239, 10578546874)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_26 : checkProfileCanon false 26 4 1 ivs_g4_1_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_26) (mask := mask_g4_1_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_26_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_27_10 : statsWU 257 84 42 = (399384, 59423162, 21730996, 10455470038) := by decide +kernel
private def ivs_g4_1_27 : List AQInterval := [⟨10, 282, 4, 3536313, 3930000, 0, 0, 0⟩]
private def mask_g4_1_27 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (399384, 59423162, 21730996, 10455470038)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_27 : checkProfileCanon false 27 4 1 ivs_g4_1_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_27) (mask := mask_g4_1_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_27_10.symm)
    (by decide +kernel)

private theorem hst_g4_1_28_10 : statsWU 256 84 42 = (397535, 58947969, 21627753, 10333345437) := by decide +kernel
private def ivs_g4_1_28 : List AQInterval := [⟨10, 283, 4, 3667384, 3930000, 0, 0, 0⟩]
private def mask_g4_1_28 (i : Nat) : Bool := (i == 10)
private def pSt_g4_1_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 10 => (397535, 58947969, 21627753, 10333345437)
  | _ => (0, 0, 0, 0)
private theorem hpr_g4_1_28 : checkProfileCanon false 28 4 1 ivs_g4_1_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g4_1) (ySt := yStLit) (pSt := pSt_g4_1_28) (mask := mask_g4_1_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g4_1_10.symm)
    (by intro i hi; unfold mask_g4_1_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g4_1_28_10.symm)
    (by decide +kernel)

theorem groupLo_4_1_ok (d : Nat) (hd1 : 3 ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d 4 1 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact ⟨ivs_g4_1_3, hpr_g4_1_3⟩
  | 4 => exact ⟨ivs_g4_1_4, hpr_g4_1_4⟩
  | 5 => exact ⟨ivs_g4_1_5, hpr_g4_1_5⟩
  | 6 => exact ⟨ivs_g4_1_6, hpr_g4_1_6⟩
  | 7 => exact ⟨ivs_g4_1_7, hpr_g4_1_7⟩
  | 8 => exact ⟨ivs_g4_1_8, hpr_g4_1_8⟩
  | 9 => exact ⟨ivs_g4_1_9, hpr_g4_1_9⟩
  | 10 => exact ⟨ivs_g4_1_10, hpr_g4_1_10⟩
  | 11 => exact ⟨ivs_g4_1_11, hpr_g4_1_11⟩
  | 12 => exact ⟨ivs_g4_1_12, hpr_g4_1_12⟩
  | 13 => exact ⟨ivs_g4_1_13, hpr_g4_1_13⟩
  | 14 => exact ⟨ivs_g4_1_14, hpr_g4_1_14⟩
  | 15 => exact ⟨ivs_g4_1_15, hpr_g4_1_15⟩
  | 16 => exact ⟨ivs_g4_1_16, hpr_g4_1_16⟩
  | 17 => exact ⟨ivs_g4_1_17, hpr_g4_1_17⟩
  | 18 => exact ⟨ivs_g4_1_18, hpr_g4_1_18⟩
  | 19 => exact ⟨ivs_g4_1_19, hpr_g4_1_19⟩
  | 20 => exact ⟨ivs_g4_1_20, hpr_g4_1_20⟩
  | 21 => exact ⟨ivs_g4_1_21, hpr_g4_1_21⟩
  | 22 => exact ⟨ivs_g4_1_22, hpr_g4_1_22⟩
  | 23 => exact ⟨ivs_g4_1_23, hpr_g4_1_23⟩
  | 24 => exact ⟨ivs_g4_1_24, hpr_g4_1_24⟩
  | 25 => exact ⟨ivs_g4_1_25, hpr_g4_1_25⟩
  | 26 => exact ⟨ivs_g4_1_26, hpr_g4_1_26⟩
  | 27 => exact ⟨ivs_g4_1_27, hpr_g4_1_27⟩
  | 28 => exact ⟨ivs_g4_1_28, hpr_g4_1_28⟩
  | _ + 29 => omega

end Koala7000.Anchor25QCert
