import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.Tickets7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section

open Koala7000.Anchor25QCert.BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private def base117_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3539 7135 10788) (quad 17976 25275 32685 43623)) (n (quad 54723 65985 80765 95755) (quad 110955 129660 148620 167835))) (n (n (quad 190539 213540 236838 263606) (quad 290710 318150 349038 380298)) (n (quad 411930 446985 482445 518310) (quad 557570 597265 637395 680889)))) (n (n (n (quad 724845 769263 817011 865245) (quad 913965 965978 1018498 1071525)) (n (quad 1127805 1184610 1241940 1302480) (quad 1363560 1425180 1489964 1555300))) (n (n (quad 1621188 1690191 1759755 1829880) (quad 1903068 1976823 2051145 2128475)) (n (quad 2206375 2284845 2366265 2448255) (quad 2530816 2616267 2702288 2788880))))) (n (n (n (n (quad 2878303 2968295 3058859 3152194) (quad 3246098 3340574 3437762 3535518)) (n (quad 3633847 3734828 3836377 3938499) (quad 4043214 4148496 4254352 4362741))) (n (n (quad 4471697 4581227 4693231 4805801) (quad 4918946 5034505 5150630 5267330)) (n (quad 5386385 5506005 5626201 5748692) (quad 5871748 5995380 6121248 6247680)))) (n (n (n (quad 6374689 6503874 6633623 6763949) (quad 6896392 7029398 7162982 7298623)) (n (quad 7434827 7571609 7710389 7849731) (quad 7989652 8131511 8273932 8416932))) (n (n (quad 8561811 8707251 8853271 9001110) (quad 9149510 9298490 9449230 9600530)) (n (quad 9752411 9905992 10060133 10214855) (quad 10371218 10528140 10685644 10844729)))))) (n (n (n (n (n (quad 11004373 11164599 11326347 11488653) (quad 11651542 11815893 11980802 12146294)) (n (quad 12313189 12480641 12648677 12818056) (quad 12987992 13158512 13330316 13502676))) (n (n (quad 13675621 13849790 14024515 14199825) (quad 14376300 14553330 14730946 14909667)) (n (quad 15088943 15268805 15449713 15631175) (quad 15813224 15996259 16179848 16364024)))) (n (n (n (quad 16549127 16734783 16921027 17108138) (quad 17295802 17484054 17673114 17862726)) (n (quad 18052927 18243876 18435377 18627467) (quad 18820246 19013576 19207496 19402045))) (n (n (quad 19597145 19792835 19989095 20185906) (quad 20383249 20581105 20779456 20978284)) (n (quad 21177571 21377300 21577454 21778016) (quad 21978970 22180300 22381990 22584025))))) (n (n (n (n (quad 22786390 22989070 23192051 23395319) (quad 23598860 23802661 24006709 24210991)) (n (quad 24415495 24620209 24825121 25030220) (quad 25235495 25440935 25646530 25852270))) (n (n (quad 26058145 26264146 26470264 26676490) (quad 26882816 27089234 27295736 27502315)) (n (quad 27708964 27915676 28122445 28329265) (quad 28536130 28743035 28949975 29156945)))) (n (n (n (quad 29363941 29570959 29777995 29985046) (quad 30192109 30399181 30606260 30813344)) (n (quad 31020431 31227520 31434610 31641700) (quad 31848790 32055880 32262970 32470060))) (quadraticTree 4 32677150 207090 0))))) (quadraticTree 8 35990590 207090 0)) (quadraticTree 9 89005630 207090 0))
private def tail117_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211574 225453 240001 255238))))) (n (n (n (n (quad 271184 287859 305282 323474) (quad 342454 362242 382858 404322)) (n (quad 426653 449872 473998 499051) (quad 525051 552018 579971 608931))) (n (n (quad 638917 669949 702047 735231) (quad 769520 804935 841495 879220)) (n (quad 918130 958245 999584 1042168) (quad 1086016 1131148 1177584 1225344)))) (n (n (n (quad 1274447 1324914 1376764 1430017) (quad 1484693 1540812 1598393 1657457)) (n (quad 1718023 1780111 1843741 1908933) (quad 1975706 2044081 2114077 2185714))) (n (n (quad 2259012 2333991 2410670 2489070) (quad 2569210 2651110 2734790 2820270)) (n (quad 2907569 2996708 3087706 3180583) (quad 3275359 3372054 3470687 3571279)))))) (n (n (n (n (n (quad 3673849 3778417 3885003 3993627) (quad 4104308 4217067 4331923 4448896)) (n (quad 4568006 4689273 4812716 4938356) (quad 5066212 5196304 5328652 5463276))) (n (n (quad 5600195 5739430 5881000 6024925) (quad 6171225 6319920 6471029 6624573)) (n (quad 6780571 6939043 7100009 7263489) (quad 7429502 7598069 7769209 7942942)))) (n (n (n (quad 8119288 8298267 8479898 8664202) (quad 8851198 9040906 9233346 9428538)) (n (quad 9626501 9827256 10030822 10237219) (quad 10446467 10658586 10873595 11091515))) (n (n (quad 11312365 11536165 11762935 11992694) (quad 12225461 12461255 12700094 12941996)) (n (quad 13186979 13435060 13686256 13940584) (quad 14198060 14458700 14722520 14989535))))) (n (n (n (n (quad 15259760 15533210 15809899 16089841) (quad 16373050 16659539 16949321 17242409)) (n (quad 17538815 17838551 18141629 18448060) (quad 18757855 19071025 19387580 19707530))) (n (n (quad 20030885 20357654 20687846 21021470) (quad 21358534 21699046 22043014 22390445)) (n (quad 22741346 23095724 23453585 23814935) (quad 24179780 24548125 24919975 25295335)))) (n (n (n (quad 25674209 26056601 26442515 26831954) (quad 27224921 27621419 28021450 28425016)) (n (quad 28832119 29242760 29656940 30074660) (quad 30495920 30920720 31349060 31780940))) (quadraticTree 4 32216360 438960 3540))))) (quadraticTree 8 39664520 495600 3540)) (quadraticTree 9 282083720 1401840 3540))
private theorem ranks117_59 : buildWUTables 117 59 = (base117_59, tail117_59) := by decide +kernel
private theorem start117_59 : tailBase 117 59 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plate117_59 : tailPlate 117 59 = (3540, 275530) := by decide +kernel
def c287_117_59 : Capacity 287 117 59 :=
  ⟨(base117_59, tail117_59),(812430, 139303130, 61145830, 27689711260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c288_117_59 : Capacity 288 117 59 :=
  ⟨(base117_59, tail117_59),(815970, 140322650, 61421360, 27983333020),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c289_117_59 : Capacity 289 117 59 :=
  ⟨(base117_59, tail117_59),(819510, 141345710, 61696890, 28278997360),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c299_117_59 : Capacity 299 117 59 :=
  ⟨(base117_59, tail117_59),(854910, 151771010, 64452190, 31349540260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c300_117_59 : Capacity 300 117 59 :=
  ⟨(base117_59, tail117_59),(858450, 152833010, 64727720, 31668140260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c301_117_59 : Capacity 301 117 59 :=
  ⟨(base117_59, tail117_59),(861990, 153898550, 65003250, 31988867800),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c306_117_59 : Capacity 306 117 59 :=
  ⟨(base117_59, tail117_59),(879690, 159279350, 66380900, 33624666400),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c307_117_59 : Capacity 307 117 59 :=
  ⟨(base117_59, tail117_59),(883230, 160366130, 66656430, 33958307860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c310_117_59 : Capacity 310 117 59 :=
  ⟨(base117_59, tail117_59),(893850, 163647710, 67483020, 34972323160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c312_117_59 : Capacity 312 117 59 :=
  ⟨(base117_59, tail117_59),(900930, 165853130, 68034080, 35659313260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c317_117_59 : Capacity 317 117 59 :=
  ⟨(base117_59, tail117_59),(918630, 171428630, 69411730, 37415631160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c318_117_59 : Capacity 318 117 59 :=
  ⟨(base117_59, tail117_59),(922170, 172554350, 69687260, 37773610120),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c320_117_59 : Capacity 320 117 59 :=
  ⟨(base117_59, tail117_59),(929250, 174816410, 70238320, 38496340060),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c322_117_59 : Capacity 322 117 59 :=
  ⟨(base117_59, tail117_59),(936330, 177092630, 70789380, 39228146560),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c323_117_59 : Capacity 323 117 59 :=
  ⟨(base117_59, tail117_59),(939870, 178236050, 71064910, 39597471220),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c327_117_59 : Capacity 327 117 59 :=
  ⟨(base117_59, tail117_59),(954030, 182845130, 72167030, 41097744460),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c328_117_59 : Capacity 328 117 59 :=
  ⟨(base117_59, tail117_59),(957570, 184006250, 72442560, 41478591820),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c329_117_59 : Capacity 329 117 59 :=
  ⟨(base117_59, tail117_59),(961110, 185170910, 72718090, 41861764960),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c330_117_59 : Capacity 330 117 59 :=
  ⟨(base117_59, tail117_59),(964650, 186339110, 72993620, 42247270960),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c332_117_59 : Capacity 332 117 59 :=
  ⟨(base117_59, tail117_59),(971730, 188686130, 73544680, 43025309860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c333_117_59 : Capacity 333 117 59 :=
  ⟨(base117_59, tail117_59),(975270, 189864950, 73820210, 43417856920),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c334_117_59 : Capacity 334 117 59 :=
  ⟨(base117_59, tail117_59),(978810, 191047310, 74095740, 43812765160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c337_117_59 : Capacity 337 117 59 :=
  ⟨(base117_59, tail117_59),(989430, 194615630, 74922330, 45011727760),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c338_117_59 : Capacity 338 117 59 :=
  ⟨(base117_59, tail117_59),(992970, 195812150, 75197860, 45416151520),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c339_117_59 : Capacity 339 117 59 :=
  ⟨(base117_59, tail117_59),(996510, 197012210, 75473390, 45822971860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c340_117_59 : Capacity 340 117 59 :=
  ⟨(base117_59, tail117_59),(1000050, 198215810, 75748920, 46232195860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c342_117_59 : Capacity 342 117 59 :=
  ⟨(base117_59, tail117_59),(1007130, 200633630, 76299980, 47057883160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c344_117_59 : Capacity 344 117 59 :=
  ⟨(base117_59, tail117_59),(1014210, 203065610, 76851040, 47893270060),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c345_117_59 : Capacity 345 117 59 :=
  ⟨(base117_59, tail117_59),(1017750, 204286910, 77126570, 48314618560),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c346_117_59 : Capacity 346 117 59 :=
  ⟨(base117_59, tail117_59),(1021290, 205511750, 77402100, 48738413200),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c348_117_59 : Capacity 348 117 59 :=
  ⟨(base117_59, tail117_59),(1028370, 207972050, 77953160, 49593369220),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c349_117_59 : Capacity 349 117 59 :=
  ⟨(base117_59, tail117_59),(1031910, 209207510, 78228690, 50024544760),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c351_117_59 : Capacity 351 117 59 :=
  ⟨(base117_59, tail117_59),(1038990, 211689050, 78779750, 50894326300),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c352_117_59 : Capacity 352 117 59 :=
  ⟨(base117_59, tail117_59),(1042530, 212935130, 79055280, 51332946460),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c353_117_59 : Capacity 353 117 59 :=
  ⟨(base117_59, tail117_59),(1046070, 214184750, 79330810, 51774062320),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c355_117_59 : Capacity 355 117 59 :=
  ⟨(base117_59, tail117_59),(1053150, 216694610, 79881870, 52663809460),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c358_117_59 : Capacity 358 117 59 :=
  ⟨(base117_59, tail117_59),(1063770, 220485950, 80708460, 54017324920),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c360_117_59 : Capacity 360 117 59 :=
  ⟨(base117_59, tail117_59),(1070850, 223031210, 81259520, 54932347660),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c361_117_59 : Capacity 361 117 59 :=
  ⟨(base117_59, tail117_59),(1074390, 224309150, 81535050, 55393684000),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c362_117_59 : Capacity 362 117 59 :=
  ⟨(base117_59, tail117_59),(1077930, 225590630, 81810580, 55857579760),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c363_117_59 : Capacity 363 117 59 :=
  ⟨(base117_59, tail117_59),(1081470, 226875650, 82086110, 56324042020),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c367_117_59 : Capacity 367 117 59 :=
  ⟨(base117_59, tail117_59),(1095630, 232051130, 83188230, 58215697660),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c368_117_59 : Capacity 368 117 59 :=
  ⟨(base117_59, tail117_59),(1099170, 233353850, 83463760, 58695098620),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c370_117_59 : Capacity 370 117 59 :=
  ⟨(base117_59, tail117_59),(1106250, 235969910, 84014820, 59661734560),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c371_117_59 : Capacity 371 117 59 :=
  ⟨(base117_59, tail117_59),(1109790, 237283250, 84290350, 60148983700),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c377_117_59 : Capacity 377 117 59 :=
  ⟨(base117_59, tail117_59),(1131030, 245237630, 85943530, 63127960960),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c378_117_59 : Capacity 378 117 59 :=
  ⟨(base117_59, tail117_59),(1134570, 246575750, 86219060, 63633770320),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c382_117_59 : Capacity 382 117 59 :=
  ⟨(base117_59, tail117_59),(1148730, 251963630, 87321180, 65683876360),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c386_117_59 : Capacity 386 117 59 :=
  ⟨(base117_59, tail117_59),(1162890, 257408150, 88423300, 67777312000),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c387_117_59 : Capacity 387 117 59 :=
  ⟨(base117_59, tail117_59),(1166430, 258778130, 88698830, 68307494260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c388_117_59 : Capacity 388 117 59 :=
  ⟨(base117_59, tail117_59),(1169970, 260151650, 88974360, 68840420020),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c394_117_59 : Capacity 394 117 59 :=
  ⟨(base117_59, tail117_59),(1191210, 268467110, 90627540, 72095984560),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c398_117_59 : Capacity 398 117 59 :=
  ⟨(base117_59, tail117_59),(1205370, 274081550, 91729660, 74322127720),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c399_117_59 : Capacity 399 117 59 :=
  ⟨(base117_59, tail117_59),(1208910, 275494010, 92005190, 74885699260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c401_117_59 : Capacity 401 117 59 :=
  ⟨(base117_59, tail117_59),(1215990, 278329550, 92556250, 76021334800),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c402_117_59 : Capacity 402 117 59 :=
  ⟨(base117_59, tail117_59),(1219530, 279752630, 92831780, 76593412960),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c403_117_59 : Capacity 403 117 59 :=
  ⟨(base117_59, tail117_59),(1223070, 281179250, 93107310, 77168340820),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c405_117_59 : Capacity 405 117 59 :=
  ⟨(base117_59, tail117_59),(1230150, 284043110, 93658370, 78326773960),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c406_117_59 : Capacity 406 117 59 :=
  ⟨(base117_59, tail117_59),(1233690, 285480350, 93933900, 78910293400),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c407_117_59 : Capacity 407 117 59 :=
  ⟨(base117_59, tail117_59),(1237230, 286921130, 94209430, 79496690860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c408_117_59 : Capacity 408 117 59 :=
  ⟨(base117_59, tail117_59),(1240770, 288365450, 94484960, 80085973420),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c409_117_59 : Capacity 409 117 59 :=
  ⟨(base117_59, tail117_59),(1244310, 289813310, 94760490, 80678148160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c410_117_59 : Capacity 410 117 59 :=
  ⟨(base117_59, tail117_59),(1247850, 291264710, 95036020, 81273222160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c411_117_59 : Capacity 411 117 59 :=
  ⟨(base117_59, tail117_59),(1251390, 292719650, 95311550, 81871202500),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c412_117_59 : Capacity 412 117 59 :=
  ⟨(base117_59, tail117_59),(1254930, 294178130, 95587080, 82472096260),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c413_117_59 : Capacity 413 117 59 :=
  ⟨(base117_59, tail117_59),(1258470, 295640150, 95862610, 83075910520),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c414_117_59 : Capacity 414 117 59 :=
  ⟨(base117_59, tail117_59),(1262010, 297105710, 96138140, 83682652360),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c415_117_59 : Capacity 415 117 59 :=
  ⟨(base117_59, tail117_59),(1265550, 298574810, 96413670, 84292328860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c416_117_59 : Capacity 416 117 59 :=
  ⟨(base117_59, tail117_59),(1269090, 300047450, 96689200, 84904947100),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c417_117_59 : Capacity 417 117 59 :=
  ⟨(base117_59, tail117_59),(1272630, 301523630, 96964730, 85520514160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c418_117_59 : Capacity 418 117 59 :=
  ⟨(base117_59, tail117_59),(1276170, 303003350, 97240260, 86139037120),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c420_117_59 : Capacity 420 117 59 :=
  ⟨(base117_59, tail117_59),(1283250, 305973410, 97791320, 87384979060),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c422_117_59 : Capacity 422 117 59 :=
  ⟨(base117_59, tail117_59),(1290330, 308957630, 98342380, 88642829560),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c423_117_59 : Capacity 423 117 59 :=
  ⟨(base117_59, tail117_59),(1293870, 310455050, 98617910, 89276238220),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c425_117_59 : Capacity 425 117 59 :=
  ⟨(base117_59, tail117_59),(1300950, 313460510, 99168970, 90552057760),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c427_117_59 : Capacity 427 117 59 :=
  ⟨(base117_59, tail117_59),(1308030, 316480130, 99720030, 91839927460),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c428_117_59 : Capacity 428 117 59 :=
  ⟨(base117_59, tail117_59),(1311570, 317995250, 99995560, 92488398820),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c429_117_59 : Capacity 429 117 59 :=
  ⟨(base117_59, tail117_59),(1315110, 319513910, 100271090, 93139903960),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c431_117_59 : Capacity 431 117 59 :=
  ⟨(base117_59, tail117_59),(1322190, 322561850, 100822150, 94452043900),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c432_117_59 : Capacity 432 117 59 :=
  ⟨(base117_59, tail117_59),(1325730, 324091130, 101097680, 95112692860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c433_117_59 : Capacity 433 117 59 :=
  ⟨(base117_59, tail117_59),(1329270, 325623950, 101373210, 95776403920),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c434_117_59 : Capacity 434 117 59 :=
  ⟨(base117_59, tail117_59),(1332810, 327160310, 101648740, 96443184160),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c435_117_59 : Capacity 435 117 59 :=
  ⟨(base117_59, tail117_59),(1336350, 328700210, 101924270, 97113040660),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c436_117_59 : Capacity 436 117 59 :=
  ⟨(base117_59, tail117_59),(1339890, 330243650, 102199800, 97785980500),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c438_117_59 : Capacity 438 117 59 :=
  ⟨(base117_59, tail117_59),(1346970, 333341150, 102750860, 99141138520),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c440_117_59 : Capacity 440 117 59 :=
  ⟨(base117_59, tail117_59),(1354050, 336452810, 103301920, 100508714860),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩
def c441_117_59 : Capacity 441 117 59 :=
  ⟨(base117_59, tail117_59),(1357590, 338013950, 103577450, 101197177600),ranks117_59,
    statsWU_of_cached (by decide) start117_59 plate117_59 (by decide +kernel),by decide⟩

private def base128_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4215 8490 12830) (quad 21376 30044 38835 51824)) (n (quad 64991 78339 95872 113638) (quad 131639 153810 176266 199008))) (n (n (quad 225902 253130 280692 312385) (quad 344458 376910 413469 450451)) (n (quad 487854 529337 571283 613689) (quad 660145 707101 754553 806022)))) (n (n (n (quad 858025 910557 967070 1024148) (quad 1081785 1143364 1205536 1268294)) (n (quad 1334952 1402228 1470114 1541855) (quad 1614236 1687248 1764067 1841545))) (n (n (quad 1919672 2001555 2084113 2167335) (quad 2254259 2341871 2430159 2522092)) (n (quad 2614723 2708039 2804940 2902546) (quad 3000843 3102662 3205190 3308413))))) (n (n (n (n (quad 3415093 3522486 3630576 3742059) (quad 3854256 3967154 4083377 4200318)) (n (quad 4317959 4438861 4560479 4682801) (quad 4808314 4934547 5061482 5191544))) (n (n (quad 5322324 5453810 5588353 5723618) (quad 5859587 5998549 6138231 6278621)) (n (quad 6421934 6565971 6710714 6858316) (quad 7006640 7155674 7307497 7460046)))) (n (n (n (quad 7613303 7769285 7925991 8083409) (quad 8243482 8404283 8565794 8729896)) (n (quad 8894724 9060266 9228329 9397122) (quad 9566627 9738589 9911279 10084685))) (n (n (quad 10260478 10437003 10614242 10793804) (quad 10974096 11155106 11338369 11522366)) (n (quad 11707079 11893981 12081615 12269969) (quad 12460442 12651651 12843578 13037560)))))) (n (n (n (n (n (quad 13232276 13427714 13625137 13823298) (quad 14022179 14222981 14424519 14626781)) (n (quad 14830894 15035747 15241322 15448684) (quad 15656784 15865610 16076153 16287438))) (n (n (quad 16499447 16713109 16927511 17142641) (quad 17359354 17576811 17794994 18014696)) (n (quad 18235140 18456314 18678937 18902306) (quad 19126403 19351885 19578111 19805069)))) (n (n (n (quad 20033342 20262363 20492114 20723116) (quad 20954864 21187346 21421009 21655422)) (n (quad 21890567 22126829 22363839 22601585) (quad 22840378 23079923 23320202 23561464))) (n (n (quad 23803476 24046226 24289889 24534306) (quad 24779459 25025461 25272215 25519709)) (n (quad 25767982 26017011 26266778 26517260) (quad 26768497 27020408 27273033 27526350))))) (n (n (n (n (quad 27780340 28034981 28290314 28546257) (quad 28802851 29060075 29317909 29576333)) (n (quad 29835327 30094872 30354949 30615539) (quad 30876624 31138186 31400207 31662670))) (n (n (quad 31925558 32188854 32452542 32716606) (quad 32981030 33245799 33510898 33776312)) (n (quad 34042027 34308029 34574304 34840839) (quad 35107621 35374637 35641875 35909323)))) (n (n (n (quad 36176969 36444802 36712811 36980985) (quad 37249314 37517788 37786397 38055132)) (n (quad 38323984 38592944 38862004 39131156) (quad 39400392 39669705 39939088 40208534))) (n (n (quad 40478037 40747591 41017190 41286829) (quad 41556503 41826207 42095937 42365689)) (n (quad 42635459 42905244 43175041 43444847) (quad 43714660 43984478 44254299 44524122))))))) (quadraticTree 8 44793946 269824 0)) (quadraticTree 9 113868890 269824 0))
private def tail128_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255254))))) (n (n (n (n (quad 271213 287906 305355 323580) (quad 342604 362446 383130 404675)) (n (quad 427105 450439 474702 499912) (quad 526094 553267 581455 610677))) (n (n (quad 640958 672316 704776 738357) (quad 773083 808973 846052 884338)) (n (quad 923856 964625 1006669 1050007) (quad 1094664 1140658 1188014 1236751)))) (n (n (n (quad 1286893 1338459 1391474 1445956) (quad 1501930 1559415 1618435 1679009)) (n (quad 1741162 1804912 1870284 1937297) (quad 2005975 2076337 2148408 2222206))) (n (n (quad 2297756 2375077 2454193 2535123) (quad 2617892 2702518 2789026 2877435)) (n (quad 2967769 3060047 3154294 3250528) (quad 3348774 3449051 3551383 3655789)))))) (n (n (n (n (n (quad 3762294 3870916 3981680 4094605) (quad 4209715 4327029 4446572 4568362)) (n (quad 4692424 4818777 4947445 5078447) (quad 5211808 5347546 5485686 5626247))) (n (n (quad 5769253 5914723 6062682 6213148) (quad 6366146 6521695 6679819 6840537)) (n (quad 7003874 7169848 7338484 7509801) (quad 7683823 7860569 8040064 8222326)))) (n (n (n (quad 8407380 8595245 8785945 8979499) (quad 9175932 9375262 9577514 9782707)) (n (quad 9990865 10202007 10416158 10633336) (quad 10853566 11076867 11303263 11532773))) (n (n (quad 11765422 12001228 12240216 12482405) (quad 12727819 12976477 13228404 13483618)) (n (quad 13742144 14004001 14269213 14537799) (quad 14809783 15085184 15364025 15646326))))) (n (n (n (n (quad 15932109 16221394 16514203 16810556) (quad 17110474 17413978 17721088 18031824)) (n (quad 18346206 18664253 18985984 19311418) (quad 19640573 19973467 20310118 20650543))) (n (n (quad 20994759 21342783 21694631 22050319) (quad 22409863 22773278 23140579 23511781)) (n (quad 23886898 24265944 24648933 25035878) (quad 25426792 25821688 26220578 26623474)))) (n (n (n (quad 27030388 27441331 27856314 28275348) (quad 28698443 29125609 29556856 29992193)) (n (quad 30431629 30875173 31322833 31774617) (quad 32230533 32690588 33154789 33623143))) (n (n (quad 34095656 34572334 35053183 35538208) (quad 36027414 36520806 37018388 37520164)) (n (quad 38026138 38536313 39050692 39569278) (quad 40092073 40619079 41150298 41685731))))))) (quadraticTree 8 42225379 543864 4216)) (quadraticTree 9 319064803 1623160 4216))
private theorem ranks128_61 : buildWUTables 128 61 = (base128_61, tail128_61) := by decide +kernel
private theorem start128_61 : tailBase 128 61 = (269824, 24280998, 19982476, 2364066138) := by decide +kernel
private theorem plate128_61 : tailPlate 128 61 = (4216, 358701) := by decide +kernel
def c323_128_61 : Capacity 323 128 61 :=
  ⟨(base128_61, tail128_61),(1096160, 210619766, 90287872, 47028766442),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c342_128_61 : Capacity 342 128 61 :=
  ⟨(base128_61, tail128_61),(1176264, 237294398, 97103191, 55913822018),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c343_128_61 : Capacity 343 128 61 :=
  ⟨(base128_61, tail128_61),(1180480, 238740486, 97461892, 56409830202),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c344_128_61 : Capacity 344 128 61 :=
  ⟨(base128_61, tail128_61),(1184696, 240190790, 97820593, 56908734778),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c346_128_61 : Capacity 346 128 61 :=
  ⟨(base128_61, tail128_61),(1193128, 243104046, 98537995, 57915266834),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c347_128_61 : Capacity 347 128 61 :=
  ⟨(base128_61, tail128_61),(1197344, 244566998, 98896696, 58422911178),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c348_128_61 : Capacity 348 128 61 :=
  ⟨(base128_61, tail128_61),(1201560, 246034166, 99255397, 58933485642),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c349_128_61 : Capacity 349 128 61 :=
  ⟨(base128_61, tail128_61),(1205776, 247505550, 99614098, 59446998658),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c350_128_61 : Capacity 350 128 61 :=
  ⟨(base128_61, tail128_61),(1209992, 248981150, 99972799, 59963458658),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c353_128_61 : Capacity 353 128 61 :=
  ⟨(base128_61, tail128_61),(1222640, 253433246, 101048902, 61530604882),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c363_128_61 : Capacity 363 128 61 :=
  ⟨(base128_61, tail128_61),(1264800, 268547606, 104635912, 66949450762),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c367_128_61 : Capacity 367 128 61 :=
  ⟨(base128_61, tail128_61),(1281664, 274711398, 106070716, 69202337818),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c371_128_61 : Capacity 371 128 61 :=
  ⟨(base128_61, tail128_61),(1298528, 280942646, 107505520, 71504805034),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c374_128_61 : Capacity 374 128 61 :=
  ⟨(base128_61, tail128_61),(1311176, 285660350, 108581623, 73264517058),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c378_128_61 : Capacity 378 128 61 :=
  ⟨(base128_61, tail128_61),(1328040, 292009646, 110016427, 75655048082),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c379_128_61 : Capacity 379 128 61 :=
  ⟨(base128_61, tail128_61),(1332256, 293607510, 110375128, 76260638538),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c380_128_61 : Capacity 380 128 61 :=
  ⟨(base128_61, tail128_61),(1336472, 295209590, 110733829, 76869428938),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c382_128_61 : Capacity 382 128 61 :=
  ⟨(base128_61, tail128_61),(1344904, 298426398, 111451231, 78096643298),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c384_128_61 : Capacity 384 128 61 :=
  ⟨(base128_61, tail128_61),(1353336, 301660070, 112168633, 79336758618),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c386_128_61 : Capacity 386 128 61 :=
  ⟨(base128_61, tail128_61),(1361768, 304910606, 112886035, 80589842354),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c390_128_61 : Capacity 390 128 61 :=
  ⟨(base128_61, tail128_61),(1378632, 311462270, 114320839, 83135184898),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c391_128_61 : Capacity 391 128 61 :=
  ⟨(base128_61, tail128_61),(1382848, 313110726, 114679540, 83779731194),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c399_128_61 : Capacity 399 128 61 :=
  ⟨(base128_61, tail128_61),(1416576, 326450150, 117549148, 89055650458),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c402_128_61 : Capacity 402 128 61 :=
  ⟨(base128_61, tail128_61),(1429224, 331521998, 118625251, 91089469938),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c403_128_61 : Capacity 403 128 61 :=
  ⟨(base128_61, tail128_61),(1433440, 333221046, 118983952, 91774186282),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c404_128_61 : Capacity 404 128 61 :=
  ⟨(base128_61, tail128_61),(1437656, 334924310, 119342653, 92462304938),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c405_128_61 : Capacity 405 128 61 :=
  ⟨(base128_61, tail128_61),(1441872, 336631790, 119701354, 93153834338),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c406_128_61 : Capacity 406 128 61 :=
  ⟨(base128_61, tail128_61),(1446088, 338343486, 120060055, 93848782914),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c411_128_61 : Capacity 411 128 61 :=
  ⟨(base128_61, tail128_61),(1467168, 346965206, 121853560, 97375108554),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c412_128_61 : Capacity 412 128 61 :=
  ⟨(base128_61, tail128_61),(1471384, 348702198, 122212261, 98090749258),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c413_128_61 : Capacity 413 128 61 :=
  ⟨(base128_61, tail128_61),(1475600, 350443406, 122570962, 98809868162),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c415_128_61 : Capacity 415 128 61 :=
  ⟨(base128_61, tail128_61),(1484032, 353938470, 123288364, 100258574298),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c418_128_61 : Capacity 418 128 61 :=
  ⟨(base128_61, tail128_61),(1496680, 359212686, 124364467, 102457930802),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c420_128_61 : Capacity 420 128 61 :=
  ⟨(base128_61, tail128_61),(1505112, 362749910, 125081869, 103941798378),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c421_128_61 : Capacity 421 128 61 :=
  ⟨(base128_61, tail128_61),(1509328, 364524846, 125440570, 104689046434),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c422_128_61 : Capacity 422 128 61 :=
  ⟨(base128_61, tail128_61),(1513544, 366303998, 125799271, 105439848578),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c423_128_61 : Capacity 423 128 61 :=
  ⟨(base128_61, tail128_61),(1517760, 368087366, 126157972, 106194213242),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c424_128_61 : Capacity 424 128 61 :=
  ⟨(base128_61, tail128_61),(1521976, 369874950, 126516673, 106952148858),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c425_128_61 : Capacity 425 128 61 :=
  ⟨(base128_61, tail128_61),(1526192, 371666750, 126875374, 107713663858),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c426_128_61 : Capacity 426 128 61 :=
  ⟨(base128_61, tail128_61),(1530408, 373462766, 127234075, 108478766674),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c427_128_61 : Capacity 427 128 61 :=
  ⟨(base128_61, tail128_61),(1534624, 375262998, 127592776, 109247465738),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c428_128_61 : Capacity 428 128 61 :=
  ⟨(base128_61, tail128_61),(1538840, 377067446, 127951477, 110019769482),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c429_128_61 : Capacity 429 128 61 :=
  ⟨(base128_61, tail128_61),(1543056, 378876110, 128310178, 110795686338),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c430_128_61 : Capacity 430 128 61 :=
  ⟨(base128_61, tail128_61),(1547272, 380688990, 128668879, 111575224738),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c432_128_61 : Capacity 432 128 61 :=
  ⟨(base128_61, tail128_61),(1555704, 384327398, 129386281, 113145199898),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c435_128_61 : Capacity 435 128 61 :=
  ⟨(base128_61, tail128_61),(1568352, 389816630, 130462384, 115527535018),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩
def c443_128_61 : Capacity 443 128 61 :=
  ⟨(base128_61, tail128_61),(1602080, 404640086, 133331992, 122042621002),ranks128_61,
    statsWU_of_cached (by decide) start128_61 plate128_61 (by decide +kernel),by decide⟩

private def base117_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3539 7135 10788) (quad 17976 25275 32685 43623)) (n (quad 54723 65985 80765 95755) (quad 110955 129660 148620 167835))) (n (n (quad 190539 213540 236838 263606) (quad 290710 318150 349038 380298)) (n (quad 411930 446985 482445 518310) (quad 557570 597265 637395 680889)))) (n (n (n (quad 724845 769263 817011 865245) (quad 913965 965978 1018498 1071525)) (n (quad 1127805 1184610 1241940 1302480) (quad 1363560 1425180 1489964 1555300))) (n (n (quad 1621188 1690191 1759755 1829880) (quad 1903068 1976823 2051145 2128475)) (n (quad 2206375 2284845 2366265 2448255) (quad 2530816 2616267 2702288 2788880))))) (n (n (n (n (quad 2878303 2968295 3058859 3152194) (quad 3246098 3340574 3437762 3535518)) (n (quad 3633847 3734828 3836377 3938499) (quad 4043214 4148496 4254352 4362741))) (n (n (quad 4471697 4581227 4693231 4805801) (quad 4918946 5034505 5150630 5267330)) (n (quad 5386385 5506005 5626201 5748692) (quad 5871748 5995380 6121248 6247680)))) (n (n (n (quad 6374689 6503874 6633623 6763949) (quad 6896392 7029398 7162982 7298623)) (n (quad 7434827 7571609 7710389 7849731) (quad 7989652 8131511 8273932 8416932))) (n (n (quad 8561811 8707251 8853271 9001110) (quad 9149510 9298490 9449230 9600530)) (n (quad 9752411 9905992 10060133 10214855) (quad 10371218 10528140 10685644 10844729)))))) (n (n (n (n (n (quad 11004373 11164599 11326347 11488653) (quad 11651542 11815893 11980802 12146294)) (n (quad 12313189 12480641 12648677 12818056) (quad 12987992 13158512 13330316 13502676))) (n (n (quad 13675621 13849790 14024515 14199825) (quad 14376300 14553330 14730946 14909667)) (n (quad 15088943 15268805 15449713 15631175) (quad 15813224 15996259 16179848 16364024)))) (n (n (n (quad 16549127 16734783 16921027 17108138) (quad 17295802 17484054 17673114 17862726)) (n (quad 18052927 18243876 18435377 18627467) (quad 18820246 19013576 19207496 19402045))) (n (n (quad 19597145 19792835 19989095 20185906) (quad 20383249 20581105 20779456 20978284)) (n (quad 21177571 21377300 21577454 21778016) (quad 21978970 22180300 22381990 22584025))))) (n (n (n (n (quad 22786390 22989070 23192051 23395319) (quad 23598860 23802661 24006709 24210991)) (n (quad 24415495 24620209 24825121 25030220) (quad 25235495 25440935 25646530 25852270))) (n (n (quad 26058145 26264146 26470264 26676490) (quad 26882816 27089234 27295736 27502315)) (n (quad 27708964 27915676 28122445 28329265) (quad 28536130 28743035 28949975 29156945)))) (n (n (n (quad 29363941 29570959 29777995 29985046) (quad 30192109 30399181 30606260 30813344)) (n (quad 31020431 31227520 31434610 31641700) (quad 31848790 32055880 32262970 32470060))) (quadraticTree 4 32677150 207090 0))))) (quadraticTree 8 35990590 207090 0)) (quadraticTree 9 89005630 207090 0))
private def tail117_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211574 225453 240001 255238))))) (n (n (n (n (quad 271184 287859 305282 323474) (quad 342454 362242 382858 404322)) (n (quad 426653 449872 473998 499051) (quad 525051 552018 579971 608931))) (n (n (quad 638917 669949 702047 735231) (quad 769520 804935 841495 879220)) (n (quad 918130 958245 999584 1042168) (quad 1086016 1131148 1177584 1225344)))) (n (n (n (quad 1274447 1324914 1376764 1430017) (quad 1484693 1540812 1598393 1657457)) (n (quad 1718023 1780111 1843741 1908933) (quad 1975706 2044081 2114077 2185714))) (n (n (quad 2259012 2333991 2410670 2489070) (quad 2569210 2651110 2734790 2820270)) (n (quad 2907569 2996708 3087706 3180583) (quad 3275359 3372054 3470687 3571279)))))) (n (n (n (n (n (quad 3673849 3778417 3885003 3993627) (quad 4104308 4217067 4331923 4448896)) (n (quad 4568006 4689273 4812716 4938356) (quad 5066212 5196304 5328652 5463276))) (n (n (quad 5600195 5739430 5881000 6024925) (quad 6171225 6319920 6471029 6624573)) (n (quad 6780571 6939043 7100009 7263489) (quad 7429502 7598069 7769209 7942942)))) (n (n (n (quad 8119288 8298267 8479898 8664202) (quad 8851198 9040906 9233346 9428538)) (n (quad 9626501 9827256 10030822 10237219) (quad 10446467 10658586 10873595 11091515))) (n (n (quad 11312365 11536165 11762935 11992694) (quad 12225461 12461255 12700094 12941996)) (n (quad 13186979 13435060 13686256 13940584) (quad 14198060 14458700 14722520 14989535))))) (n (n (n (n (quad 15259760 15533210 15809899 16089841) (quad 16373050 16659539 16949321 17242409)) (n (quad 17538815 17838551 18141629 18448060) (quad 18757855 19071025 19387580 19707530))) (n (n (quad 20030885 20357654 20687846 21021470) (quad 21358534 21699046 22043014 22390445)) (n (quad 22741346 23095724 23453585 23814935) (quad 24179780 24548125 24919975 25295335)))) (n (n (n (quad 25674209 26056601 26442515 26831954) (quad 27224921 27621419 28021450 28425016)) (n (quad 28832119 29242760 29656940 30074660) (quad 30495920 30920720 31349060 31780940))) (quadraticTree 4 32216360 438960 3540))))) (quadraticTree 8 39664520 495600 3540)) (quadraticTree 9 282083720 1401840 3540))
private theorem ranks117_58 : buildWUTables 117 58 = (base117_58, tail117_58) := by decide +kernel
private theorem start117_58 : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plate117_58 : tailPlate 117 58 = (3540, 275530) := by decide +kernel
def c287_117_58 : Capacity 287 117 58 :=
  ⟨(base117_58, tail117_58),(812430, 139303130, 61145830, 27689711260),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c288_117_58 : Capacity 288 117 58 :=
  ⟨(base117_58, tail117_58),(815970, 140322650, 61421360, 27983333020),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c289_117_58 : Capacity 289 117 58 :=
  ⟨(base117_58, tail117_58),(819510, 141345710, 61696890, 28278997360),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c299_117_58 : Capacity 299 117 58 :=
  ⟨(base117_58, tail117_58),(854910, 151771010, 64452190, 31349540260),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c300_117_58 : Capacity 300 117 58 :=
  ⟨(base117_58, tail117_58),(858450, 152833010, 64727720, 31668140260),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c301_117_58 : Capacity 301 117 58 :=
  ⟨(base117_58, tail117_58),(861990, 153898550, 65003250, 31988867800),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c306_117_58 : Capacity 306 117 58 :=
  ⟨(base117_58, tail117_58),(879690, 159279350, 66380900, 33624666400),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c307_117_58 : Capacity 307 117 58 :=
  ⟨(base117_58, tail117_58),(883230, 160366130, 66656430, 33958307860),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c310_117_58 : Capacity 310 117 58 :=
  ⟨(base117_58, tail117_58),(893850, 163647710, 67483020, 34972323160),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c311_117_58 : Capacity 311 117 58 :=
  ⟨(base117_58, tail117_58),(897390, 164748650, 67758550, 35314715500),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c312_117_58 : Capacity 312 117 58 :=
  ⟨(base117_58, tail117_58),(900930, 165853130, 68034080, 35659313260),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c318_117_58 : Capacity 318 117 58 :=
  ⟨(base117_58, tail117_58),(922170, 172554350, 69687260, 37773610120),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c327_117_58 : Capacity 327 117 58 :=
  ⟨(base117_58, tail117_58),(954030, 182845130, 72167030, 41097744460),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c328_117_58 : Capacity 328 117 58 :=
  ⟨(base117_58, tail117_58),(957570, 184006250, 72442560, 41478591820),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c329_117_58 : Capacity 329 117 58 :=
  ⟨(base117_58, tail117_58),(961110, 185170910, 72718090, 41861764960),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c333_117_58 : Capacity 333 117 58 :=
  ⟨(base117_58, tail117_58),(975270, 189864950, 73820210, 43417856920),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c334_117_58 : Capacity 334 117 58 :=
  ⟨(base117_58, tail117_58),(978810, 191047310, 74095740, 43812765160),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c337_117_58 : Capacity 337 117 58 :=
  ⟨(base117_58, tail117_58),(989430, 194615630, 74922330, 45011727760),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c338_117_58 : Capacity 338 117 58 :=
  ⟨(base117_58, tail117_58),(992970, 195812150, 75197860, 45416151520),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c339_117_58 : Capacity 339 117 58 :=
  ⟨(base117_58, tail117_58),(996510, 197012210, 75473390, 45822971860),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c344_117_58 : Capacity 344 117 58 :=
  ⟨(base117_58, tail117_58),(1014210, 203065610, 76851040, 47893270060),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c346_117_58 : Capacity 346 117 58 :=
  ⟨(base117_58, tail117_58),(1021290, 205511750, 77402100, 48738413200),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c355_117_58 : Capacity 355 117 58 :=
  ⟨(base117_58, tail117_58),(1053150, 216694610, 79881870, 52663809460),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c362_117_58 : Capacity 362 117 58 :=
  ⟨(base117_58, tail117_58),(1077930, 225590630, 81810580, 55857579760),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c363_117_58 : Capacity 363 117 58 :=
  ⟨(base117_58, tail117_58),(1081470, 226875650, 82086110, 56324042020),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c364_117_58 : Capacity 364 117 58 :=
  ⟨(base117_58, tail117_58),(1085010, 228164210, 82361640, 56793077860),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c372_117_58 : Capacity 372 117 58 :=
  ⟨(base117_58, tail117_58),(1113330, 238600130, 84565880, 60638863060),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c377_117_58 : Capacity 377 117 58 :=
  ⟨(base117_58, tail117_58),(1131030, 245237630, 85943530, 63127960960),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c378_117_58 : Capacity 378 117 58 :=
  ⟨(base117_58, tail117_58),(1134570, 246575750, 86219060, 63633770320),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c386_117_58 : Capacity 386 117 58 :=
  ⟨(base117_58, tail117_58),(1162890, 257408150, 88423300, 67777312000),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c388_117_58 : Capacity 388 117 58 :=
  ⟨(base117_58, tail117_58),(1169970, 260151650, 88974360, 68840420020),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c402_117_58 : Capacity 402 117 58 :=
  ⟨(base117_58, tail117_58),(1219530, 279752630, 92831780, 76593412960),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c403_117_58 : Capacity 403 117 58 :=
  ⟨(base117_58, tail117_58),(1223070, 281179250, 93107310, 77168340820),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c406_117_58 : Capacity 406 117 58 :=
  ⟨(base117_58, tail117_58),(1233690, 285480350, 93933900, 78910293400),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c407_117_58 : Capacity 407 117 58 :=
  ⟨(base117_58, tail117_58),(1237230, 286921130, 94209430, 79496690860),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c408_117_58 : Capacity 408 117 58 :=
  ⟨(base117_58, tail117_58),(1240770, 288365450, 94484960, 80085973420),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c409_117_58 : Capacity 409 117 58 :=
  ⟨(base117_58, tail117_58),(1244310, 289813310, 94760490, 80678148160),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c410_117_58 : Capacity 410 117 58 :=
  ⟨(base117_58, tail117_58),(1247850, 291264710, 95036020, 81273222160),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c411_117_58 : Capacity 411 117 58 :=
  ⟨(base117_58, tail117_58),(1251390, 292719650, 95311550, 81871202500),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c412_117_58 : Capacity 412 117 58 :=
  ⟨(base117_58, tail117_58),(1254930, 294178130, 95587080, 82472096260),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c413_117_58 : Capacity 413 117 58 :=
  ⟨(base117_58, tail117_58),(1258470, 295640150, 95862610, 83075910520),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c414_117_58 : Capacity 414 117 58 :=
  ⟨(base117_58, tail117_58),(1262010, 297105710, 96138140, 83682652360),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c415_117_58 : Capacity 415 117 58 :=
  ⟨(base117_58, tail117_58),(1265550, 298574810, 96413670, 84292328860),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c417_117_58 : Capacity 417 117 58 :=
  ⟨(base117_58, tail117_58),(1272630, 301523630, 96964730, 85520514160),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c420_117_58 : Capacity 420 117 58 :=
  ⟨(base117_58, tail117_58),(1283250, 305973410, 97791320, 87384979060),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c422_117_58 : Capacity 422 117 58 :=
  ⟨(base117_58, tail117_58),(1290330, 308957630, 98342380, 88642829560),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c423_117_58 : Capacity 423 117 58 :=
  ⟨(base117_58, tail117_58),(1293870, 310455050, 98617910, 89276238220),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c424_117_58 : Capacity 424 117 58 :=
  ⟨(base117_58, tail117_58),(1297410, 311956010, 98893440, 89912645260),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c425_117_58 : Capacity 425 117 58 :=
  ⟨(base117_58, tail117_58),(1300950, 313460510, 99168970, 90552057760),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c427_117_58 : Capacity 427 117 58 :=
  ⟨(base117_58, tail117_58),(1308030, 316480130, 99720030, 91839927460),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c428_117_58 : Capacity 428 117 58 :=
  ⟨(base117_58, tail117_58),(1311570, 317995250, 99995560, 92488398820),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c431_117_58 : Capacity 431 117 58 :=
  ⟨(base117_58, tail117_58),(1322190, 322561850, 100822150, 94452043900),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c435_117_58 : Capacity 435 117 58 :=
  ⟨(base117_58, tail117_58),(1336350, 328700210, 101924270, 97113040660),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c436_117_58 : Capacity 436 117 58 :=
  ⟨(base117_58, tail117_58),(1339890, 330243650, 102199800, 97785980500),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c437_117_58 : Capacity 437 117 58 :=
  ⟨(base117_58, tail117_58),(1343430, 331790630, 102475330, 98462010760),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩
def c441_117_58 : Capacity 441 117 58 :=
  ⟨(base117_58, tail117_58),(1357590, 338013950, 103577450, 101197177600),ranks117_58,
    statsWU_of_cached (by decide) start117_58 plate117_58 (by decide +kernel),by decide⟩

private def base126_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4095 8252 12470) (quad 20779 29209 37758 50391)) (n (quad 63201 76185 93243 110531) (quad 128045 149620 171475 193605))) (n (n (quad 219780 246282 273105 303954) (quad 335174 366758 402346 438346)) (n (quad 474750 515133 555966 597240) (quad 642465 688175 734360 784465)))) (n (n (n (quad 835087 886215 941229 996789) (quad 1052883 1112826 1173341 1234415)) (n (quad 1299298 1364776 1430835 1500660) (quad 1571100 1642140 1716900 1792292))) (n (n (quad 1868300 1947979 2028304 2109258) (quad 2193831 2279061 2364930 2454363)) (n (quad 2544461 2635205 2729455 2824375) (quad 2919945 3018960 3118647 3218985))))) (n (n (n (n (quad 3322704 3427095 3532137 3640496) (quad 3749527 3859209 3972144 4085751)) (n (quad 4200009 4317456 4435575 4554345) (quad 4676240 4798807 4922025 5048304))) (n (n (quad 5175255 5302857 5433456 5564727) (quad 5696649 5831504 5967031 6103209)) (n (quad 6242256 6381975 6522345 6665520) (quad 6809367 6953865 7101104 7249015)))) (n (n (n (quad 7397577 7548816 7700727 7853289) (quad 8008464 8164311 8320809 8479856)) (n (quad 8639575 8799945 8962800 9126327) (quad 9290505 9457104 9624375 9792297))) (n (n (quad 9962576 10133527 10305129 10479024) (quad 10653591 10828809 11006256 11184375)) (n (quad 11363145 11544080 11725687 11907945) (quad 12092304 12277335 12463017 12650736)))))) (n (n (n (n (n (quad 12839127 13028169 13219184 13410871) (quad 13603209 13797456 13992375 14187945)) (n (quad 14385360 14583447 14782185 14982704) (quad 15183895 15385737 15589296 15793527))) (n (n (quad 15998409 16204944 16412151 16620009) (quad 16829456 17039575 17250345 17462640)) (n (quad 17675607 17889225 18104304 18320055) (quad 18536457 18754256 18972727 19191849)))) (n (n (n (quad 19412304 19633431 19855209 20078256) (quad 20301975 20526345 20751920 20978167)) (n (quad 21205065 21433104 21661815 21891177) (quad 22121616 22352727 22584489 22817264))) (n (n (quad 23050711 23284809 23519856 23755575) (quad 23991945 24229200 24467127 24705705)) (n (quad 24945104 25185175 25425897 25667376) (quad 25909527 26152329 26395824 26639991))))) (n (n (n (n (quad 26884809 27130257 27376315 27622963) (quad 27870181 28117950 28366251 28615065)) (n (quad 28864374 29114160 29364405 29615092) (quad 29866204 30117724 30369636 30621924))) (n (n (quad 30874572 31127565 31380888 31634526) (quad 31888465 32142691 32397190 32651949)) (n (quad 32906955 33162195 33417657 33673329) (quad 33929199 34185256 34441489 34697887)))) (n (n (n (quad 34954440 35211138 35467971 35724930) (quad 35982006 36239190 36496474 36753850)) (n (quad 37011310 37268847 37526454 37784124) (quad 38041851 38299629 38557452 38815315))) (n (n (quad 39073213 39331141 39589095 39847071) (quad 40105065 40363074 40621095 40879125)) (n (quad 41137162 41395204 41653249 41911296) (quad 42169344 42427392 42685440 42943488))))))) (quadraticTree 8 43201536 258048 0)) (quadraticTree 9 109261824 258048 0))
private def tail126_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287913 305367 323600) (quad 342633 362487 383184 404745)) (n (quad 427191 450544 474825 500055) (quad 526256 553449 581655 610896))) (n (n (quad 641193 672567 705040 738633) (quad 773367 809264 846345 884631)) (n (quad 924144 964905 1006935 1050256) (quad 1094889 1140855 1188176 1236873)))) (n (n (n (quad 1286967 1338480 1391433 1445847) (quad 1501744 1559145 1618071 1678544)) (n (quad 1740585 1804215 1869456 1936329) (quad 2004855 2075056 2146953 2220567))) (n (n (quad 2295920 2373033 2451927 2532624) (quad 2615145 2699511 2785744 2873865)) (n (quad 2963895 3055856 3149769 3245655) (quad 3343536 3443433 3545367 3649360)))))) (n (n (n (n (n (quad 3755433 3863607 3973904 4086345) (quad 4200951 4317744 4436745 4557975)) (n (quad 4681456 4807209 4935255 5065616) (quad 5198313 5333367 5470800 5610633))) (n (n (quad 5752887 5897584 6044745 6194391) (quad 6346544 6501225 6658455 6818256)) (n (quad 6980649 7145655 7313296 7483593) (quad 7656567 7832240 8010633 8191767)))) (n (n (n (quad 8375664 8562345 8751831 8944144) (quad 9139305 9337335 9538256 9742089)) (n (quad 9948855 10158576 10371273 10586967) (quad 10805680 11027433 11252247 11480144))) (n (n (quad 11711145 11945271 12182544 12422985) (quad 12666615 12913456 13163529 13416855)) (n (quad 13673456 13933353 14196567 14463120) (quad 14733033 15006327 15283024 15563145))))) (n (n (n (n (quad 15846711 16133743 16424261 16718285) (quad 17015835 17316930 17621589 17929831)) (n (quad 18241674 18557136 18876235 19198988) (quad 19525412 19855524 20189340 20526876))) (n (n (quad 20868148 21213171 21561960 21914530) (quad 22270895 22631069 22995066 23362899)) (n (quad 23734581 24110125 24489543 24872847) (quad 25260049 25651160 26046191 26445153)))) (n (n (n (quad 26848056 27254910 27665725 28080510) (quad 28499274 28922026 29348774 29779526)) (n (quad 30214290 30653073 31095882 31542724) (quad 31993605 32448531 32907508 33370541))) (n (n (quad 33837635 34308795 34784025 35263329) (quad 35746711 36234174 36725721 37221355)) (n (quad 37721078 38224892 38732799 39244800) (quad 39760896 40281088 40805376 41333760))))))) (quadraticTree 8 41866240 536576 4096)) (quadraticTree 9 312923136 1585152 4096))
private theorem ranks126_68 : buildWUTables 126 68 = (base126_68, tail126_68) := by decide +kernel
private theorem start126_68 : tailBase 126 68 = (258048, 22858752, 18838176, 2190720000) := by decide +kernel
private theorem plate126_68 : tailPlate 126 68 = (4096, 343392) := by decide +kernel
def c354_126_68 : Capacity 354 126 68 :=
  ⟨(base126_68, tail126_68),(1196032, 247974912, 97474944, 60317588480),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c364_126_68 : Capacity 364 126 68 :=
  ⟨(base126_68, tail126_68),(1236992, 262700032, 100908864, 65611607040),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c377_126_68 : Capacity 377 126 68 :=
  ⟨(base126_68, tail126_68),(1290240, 282455040, 105372960, 72941460480),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c379_126_68 : Capacity 379 126 68 :=
  ⟨(base126_68, tail126_68),(1298432, 285555712, 106059744, 74115066880),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c385_126_68 : Capacity 385 126 68 :=
  ⟨(base126_68, tail126_68),(1323008, 294956032, 108120096, 77710760960),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c386_126_68 : Capacity 386 126 68 :=
  ⟨(base126_68, tail126_68),(1327104, 296537088, 108463488, 78321048576),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c388_126_68 : Capacity 388 126 68 :=
  ⟨(base126_68, tail126_68),(1335296, 299711488, 109150272, 79551130624),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c389_126_68 : Capacity 389 126 68 :=
  ⟨(base126_68, tail126_68),(1339392, 301304832, 109493664, 80170941440),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c390_126_68 : Capacity 390 126 68 :=
  ⟨(base126_68, tail126_68),(1343488, 302902272, 109837056, 80793943040),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c391_126_68 : Capacity 391 126 68 :=
  ⟨(base126_68, tail126_68),(1347584, 304503808, 110180448, 81420143616),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c392_126_68 : Capacity 392 126 68 :=
  ⟨(base126_68, tail126_68),(1351680, 306109440, 110523840, 82049551360),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c393_126_68 : Capacity 393 126 68 :=
  ⟨(base126_68, tail126_68),(1355776, 307719168, 110867232, 82682174464),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c394_126_68 : Capacity 394 126 68 :=
  ⟨(base126_68, tail126_68),(1359872, 309332992, 111210624, 83318021120),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c395_126_68 : Capacity 395 126 68 :=
  ⟨(base126_68, tail126_68),(1363968, 310950912, 111554016, 83957099520),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c396_126_68 : Capacity 396 126 68 :=
  ⟨(base126_68, tail126_68),(1368064, 312572928, 111897408, 84599417856),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c397_126_68 : Capacity 397 126 68 :=
  ⟨(base126_68, tail126_68),(1372160, 314199040, 112240800, 85244984320),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c398_126_68 : Capacity 398 126 68 :=
  ⟨(base126_68, tail126_68),(1376256, 315829248, 112584192, 85893807104),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c399_126_68 : Capacity 399 126 68 :=
  ⟨(base126_68, tail126_68),(1380352, 317463552, 112927584, 86545894400),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c400_126_68 : Capacity 400 126 68 :=
  ⟨(base126_68, tail126_68),(1384448, 319101952, 113270976, 87201254400),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c410_126_68 : Capacity 410 126 68 :=
  ⟨(base126_68, tail126_68),(1425408, 335711232, 116704896, 93936655360),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c411_126_68 : Capacity 411 126 68 :=
  ⟨(base126_68, tail126_68),(1429504, 337394688, 117048288, 94628555776),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c423_126_68 : Capacity 423 126 68 :=
  ⟨(base126_68, tail126_68),(1478656, 357915648, 121168992, 103196642304),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩
def c425_126_68 : Capacity 425 126 68 :=
  ⟨(base126_68, tail126_68),(1486848, 361393152, 121855776, 104672844800),ranks126_68,
    statsWU_of_cached (by decide) start126_68 plate126_68 (by decide +kernel),by decide⟩

private def base107_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2969 5990 9063) (quad 15101 21240 27480 36678)) (n (quad 46023 55515 67955 80585) (quad 93405 109160 125145 141360))) (n (n (quad 160494 179895 199563 222131) (quad 245000 268170 294218 320598)) (n (quad 347310 376875 406800 437085) (quad 470195 503690 537570 574244)))) (n (n (n (quad 611325 648813 689061 729735) (quad 770835 814658 858923 903630)) (n (quad 951020 998865 1047165 1098105) (quad 1149510 1201380 1255844 1310780))) (n (n (quad 1366188 1424141 1482570 1541475) (quad 1602873 1664748 1727100 1791891)) (n (quad 1857158 1922903 1991032 2059637) (quad 2128720 2200133 2272021 2344388))))) (n (n (n (n (quad 2419030 2494147 2569743 2647560) (quad 2725851 2804622 2885559 2966970)) (n (quad 3048861 3132864 3217340 3302297) (quad 3389311 3476798 3564766 3654737))) (n (n (quad 3745180 3836105 3928978 4022323) (quad 4116150 4211871 4308063 4404738)) (n (quad 4503252 4602237 4701705 4802958) (quad 4904681 5006888 5110825 5215232)))) (n (n (n (quad 5320123 5426690 5533726 5641247) (quad 5750389 5860000 5970096 6081759)) (n (quad 6193890 6306507 6420636 6535233) (quad 6650316 6766857 6883865 7001360))) (n (n (quad 7120258 7239623 7359475 7480676) (quad 7602343 7724498 7847947 7971862)) (n (quad 8096265 8221908 8348016 8474613) (quad 8602395 8730642 8859378 8989245)))))) (n (n (n (n (n (quad 9119576 9250397 9382294 9514655) (quad 9647506 9781379 9915715 10050542)) (n (quad 10186336 10322593 10459341 10597002) (quad 10735125 10873740 11013213 11153148))) (n (n (quad 11293575 11434806 11576498 11718683) (quad 11861617 12005012 12148900 12293483)) (n (quad 12438526 12584063 12730240 12876877) (quad 13024008 13171725 13319901 13468572)))) (n (n (n (quad 13617774 13767435 13917591 14068224) (quad 14219316 14370850 14522809 14675176)) (n (quad 14827935 14981070 15134565 15288405) (quad 15442575 15597060 15751846 15906919))) (n (n (quad 16062265 16217871 16373724 16529811) (quad 16686120 16842639 16999356 17156260)) (n (quad 17313340 17470585 17627985 17785530) (quad 17943210 18101016 18258939 18416970))))) (n (n (n (n (quad 18575101 18733324 18891631 19050015) (quad 19208469 19366986 19525560 19684185)) (n (quad 19842855 20001565 20160310 20319085) (quad 20477886 20636709 20795550 20954406))) (n (n (quad 21113274 21272151 21431035 21589924) (quad 21748816 21907710 22066605 22225500)) (n (quad 22384395 22543290 22702185 22861080) (quad 23019975 23178870 23337765 23496660)))) (quadraticTree 5 23655555 158895 0)))) (quadraticTree 8 28740195 158895 0)) (quadraticTree 9 69417315 158895 0))
private def tail107_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185728 198313) (quad 211520 225367 239873 255055))))) (n (n (n (n (quad 270932 287522 304843 322913) (quad 341751 361374 381801 403050)) (n (quad 425139 448086 471910 496628) (quad 522259 548821 576332 604810))) (n (n (quad 634274 664741 696230 728759) (quad 762346 797009 832767 869637)) (n (quad 907638 946788 987105 1028607) (quad 1071313 1115240 1160407 1206832)))) (n (n (n (quad 1254533 1303528 1353836 1405474) (quad 1458461 1512815 1568554 1625696)) (n (quad 1684260 1744263 1805724 1868661) (quad 1933092 1999035 2066509 2135531))) (n (n (quad 2206120 2278294 2352071 2427469) (quad 2504507 2583202 2663573 2745638)) (n (quad 2829415 2914922 3002178 3091200) (quad 3182007 3274617 3369048 3465318)))))) (n (n (n (n (n (quad 3563446 3663449 3765346 3869155) (quad 3974894 4082581 4192235 4303873)) (n (quad 4417514 4533176 4650877 4770635) (quad 4892469 5016396 5142435 5270604))) (n (n (quad 5400921 5533404 5668072 5804942) (quad 5944033 6085363 6228950 6374812)) (n (quad 6522968 6673435 6826232 6981377) (quad 7138888 7298783 7461081 7625799)))) (n (n (n (quad 7792956 7962570 8134659 8309241) (quad 8486334 8665955 8848121 9032849)) (n (quad 9220155 9410055 9602565 9797700) (quad 9995475 10195905 10399004 10604786))) (n (n (quad 10813265 11024454 11238366 11455014) (quad 11674410 11896566 12121494 12349205)) (n (quad 12579710 12813020 13049145 13288095) (quad 13529880 13774509 14021991 14272335))))) (n (n (n (n (quad 14525549 14781641 15040619 15302490) (quad 15567261 15834939 16105530 16379040)) (n (quad 16655475 16934840 17217140 17502380) (quad 17790564 18081696 18375780 18672819))) (n (n (quad 18972816 19275774 19581695 19890581) (quad 20202434 20517255 20835045 21155805)) (n (quad 21479535 21806235 22135905 22468545) (quad 22804155 23142735 23484285 23828805)))) (quadraticTree 5 24176295 350460 2970)))) (quadraticTree 8 36864135 445500 2970)) (quadraticTree 9 247852935 1205820 2970))
private theorem ranks107_56 : buildWUTables 107 56 = (base107_56, tail107_56) := by decide +kernel
private theorem start107_56 : tailBase 107 56 = (158895, 11936925, 9838125, 970563825) := by decide +kernel
private theorem plate107_56 : tailPlate 107 56 = (2970, 211365) := by decide +kernel
def c300_107_56 : Capacity 300 107 56 :=
  ⟨(base107_56, tail107_56),(735075, 129189555, 50842935, 26638518555),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c312_107_56 : Capacity 312 107 56 :=
  ⟨(base107_56, tail107_56),(770715, 140113215, 53379315, 29987045055),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c313_107_56 : Capacity 313 107 56 :=
  ⟨(base107_56, tail107_56),(773685, 141042825, 53590680, 30278012985),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c320_107_56 : Capacity 320 107 56 :=
  ⟨(base107_56, tail107_56),(794475, 147633255, 55070235, 32367262455),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c324_107_56 : Capacity 324 107 56 :=
  ⟨(base107_56, tail107_56),(806355, 151464555, 55915695, 33602871555),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c325_107_56 : Capacity 325 107 56 :=
  ⟨(base107_56, tail107_56),(809325, 152429805, 56127060, 33916577805),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c326_107_56 : Capacity 326 107 56 :=
  ⟨(base107_56, tail107_56),(812295, 153398025, 56338425, 34232217525),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c327_107_56 : Capacity 327 107 56 :=
  ⟨(base107_56, tail107_56),(815265, 154369215, 56549790, 34549796655),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c328_107_56 : Capacity 328 107 56 :=
  ⟨(base107_56, tail107_56),(818235, 155343375, 56761155, 34869321135),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c329_107_56 : Capacity 329 107 56 :=
  ⟨(base107_56, tail107_56),(821205, 156320505, 56972520, 35190796905),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c330_107_56 : Capacity 330 107 56 :=
  ⟨(base107_56, tail107_56),(824175, 157300605, 57183885, 35514229905),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c335_107_56 : Capacity 335 107 56 :=
  ⟨(base107_56, tail107_56),(839025, 162245655, 58240710, 37160961255),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c343_107_56 : Capacity 343 107 56 :=
  ⟨(base107_56, tail107_56),(862785, 170312175, 59931630, 39899669535),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c344_107_56 : Capacity 344 107 56 :=
  ⟨(base107_56, tail107_56),(865755, 171333855, 60142995, 40251127455),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c345_107_56 : Capacity 345 107 56 :=
  ⟨(base107_56, tail107_56),(868725, 172358505, 60354360, 40604631705),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c346_107_56 : Capacity 346 107 56 :=
  ⟨(base107_56, tail107_56),(871695, 173386125, 60565725, 40960188225),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c347_107_56 : Capacity 347 107 56 :=
  ⟨(base107_56, tail107_56),(874665, 174416715, 60777090, 41317802955),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c348_107_56 : Capacity 348 107 56 :=
  ⟨(base107_56, tail107_56),(877635, 175450275, 60988455, 41677481835),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c349_107_56 : Capacity 349 107 56 :=
  ⟨(base107_56, tail107_56),(880605, 176486805, 61199820, 42039230805),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c350_107_56 : Capacity 350 107 56 :=
  ⟨(base107_56, tail107_56),(883575, 177526305, 61411185, 42403055805),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c352_107_56 : Capacity 352 107 56 :=
  ⟨(base107_56, tail107_56),(889515, 179614215, 61833915, 43136957655),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c354_107_56 : Capacity 354 107 56 :=
  ⟨(base107_56, tail107_56),(895455, 181714005, 62256645, 43879234905),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c355_107_56 : Capacity 355 107 56 :=
  ⟨(base107_56, tail107_56),(898425, 182768355, 62468010, 44253529155),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c358_107_56 : Capacity 358 107 56 :=
  ⟨(base107_56, tail107_56),(907335, 185949225, 63102105, 45389105685),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c363_107_56 : Capacity 363 107 56 :=
  ⟨(base107_56, tail107_56),(922185, 191310075, 64158930, 47324402235),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c364_107_56 : Capacity 364 107 56 :=
  ⟨(base107_56, tail107_56),(925155, 192391155, 64370295, 47717915355),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c365_107_56 : Capacity 365 107 56 :=
  ⟨(base107_56, tail107_56),(928125, 193475205, 64581660, 48113593605),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c381_107_56 : Capacity 381 107 56 :=
  ⟨(base107_56, tail107_56),(975645, 211223925, 67963500, 54743750325),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c382_107_56 : Capacity 382 107 56 :=
  ⟨(base107_56, tail107_56),(978615, 212358465, 68174865, 55177144605),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c383_107_56 : Capacity 383 107 56 :=
  ⟨(base107_56, tail107_56),(981585, 213495975, 68386230, 55612810935),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c384_107_56 : Capacity 384 107 56 :=
  ⟨(base107_56, tail107_56),(984555, 214636455, 68597595, 56050755255),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c396_107_56 : Capacity 396 107 56 :=
  ⟨(base107_56, tail107_56),(1020195, 228553875, 71133975, 61485932475),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c397_107_56 : Capacity 397 107 56 :=
  ⟨(base107_56, tail107_56),(1023165, 229732965, 71345340, 61954031205),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c402_107_56 : Capacity 402 107 56 :=
  ⟨(base107_56, tail107_56),(1038015, 235672965, 72402165, 64330060905),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c404_107_56 : Capacity 404 107 56 :=
  ⟨(base107_56, tail107_56),(1043955, 238069755, 72824895, 65297167155),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c405_107_56 : Capacity 405 107 56 :=
  ⟨(base107_56, tail107_56),(1046925, 239272605, 73036260, 65784321405),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c407_107_56 : Capacity 407 107 56 :=
  ⟨(base107_56, tail107_56),(1052865, 241687215, 73458990, 66765861855),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c408_107_56 : Capacity 408 107 56 :=
  ⟨(base107_56, tail107_56),(1055835, 242898975, 73670355, 67260259935),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c420_107_56 : Capacity 420 107 56 :=
  ⟨(base107_56, tail107_56),(1091475, 257671755, 76206735, 73384001955),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c432_107_56 : Capacity 432 107 56 :=
  ⟨(base107_56, tail107_56),(1127115, 272872215, 78743115, 79867422855),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c433_107_56 : Capacity 433 107 56 :=
  ⟨(base107_56, tail107_56),(1130085, 274158225, 78954480, 80424265185),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c434_107_56 : Capacity 434 107 56 :=
  ⟨(base107_56, tail107_56),(1133055, 275447205, 79165845, 80983682505),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c435_107_56 : Capacity 435 107 56 :=
  ⟨(base107_56, tail107_56),(1136025, 276739155, 79377210, 81545680755),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c436_107_56 : Capacity 436 107 56 :=
  ⟨(base107_56, tail107_56),(1138995, 278034075, 79588575, 82110265875),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c437_107_56 : Capacity 437 107 56 :=
  ⟨(base107_56, tail107_56),(1141965, 279331965, 79799940, 82677443805),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩
def c438_107_56 : Capacity 438 107 56 :=
  ⟨(base107_56, tail107_56),(1144935, 280632825, 80011305, 83247220485),ranks107_56,
    statsWU_of_cached (by decide) start107_56 plate107_56 (by decide +kernel),by decide⟩

private def base114_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3362 6779 10252) (quad 17082 24020 31067 41463)) (n (quad 52017 62730 76781 91037) (quad 105499 123285 141320 159605))) (n (n (quad 181197 203079 225252 250712) (quad 276500 302617 331998 361742)) (n (quad 391850 425196 458937 493074) (quad 530420 568190 606385 647757)))) (n (n (n (quad 689579 731852 777267 823155) (quad 869517 918983 968942 1019395)) (n (quad 1072911 1126937 1181474 1239030) (quad 1297110 1355715 1417292 1479404))) (n (n (quad 1542052 1607622 1673735 1740392) (quad 1809918 1879992 1950615 2024051)) (n (quad 2098037 2172574 2249866 2327708) (quad 2406103 2487193 2568834 2651028))))) (n (n (n (n (quad 2735859 2821240 2907176 2995689) (quad 3084753 3174372 3266510 3359198)) (n (quad 3452443 3548147 3644402 3741214) (quad 3840427 3940190 4040512 4143175))) (n (n (quad 4246389 4350162 4456218 4562824) (quad 4669991 4779381 4889322 4999824)) (n (quad 5112491 5225708 5339488 5455373) (quad 5571809 5688808 5807854 5927450)))) (n (n (n (quad 6047611 6169759 6292458 6415722) (quad 6540915 6666658 6792968 6921147)) (n (quad 7049877 7179174 7310282 7441940) (quad 7574167 7708145 7842674 7977772))) (n (n (quad 8114563 8251904 8389816 8529361) (quad 8669457 8810124 8952366 9095158)) (n (quad 9238523 9383403 9528834 9674838) (quad 9822299 9970310 10118896 10268879)))))) (n (n (n (n (n (quad 10419413 10570522 10722970 10875968) (quad 11029543 11184397 11339802 11495784)) (n (quad 11652987 11810740 11969072 12128565) (quad 12288609 12449232 12610958 12773234))) (n (n (quad 12936091 13099991 13264442 13429474) (quad 13595491 13762058 13929208 14097283)) (n (quad 14265909 14435118 14605194 14775820) (quad 14947031 15119049 15291618 15464772)))) (n (n (n (quad 15638675 15813128 15988168 16163897) (quad 16340177 16517044 16694542 16872590)) (n (quad 17051227 17230435 17410194 17590542) (quad 17771403 17952815 18134759 18317216))) (n (n (quad 18500168 18683597 18867485 19051815) (quad 19236570 19421733 19607288 19793219)) (n (quad 19979510 20166146 20353112 20540393) (quad 20727975 20915844 21103986 21292388))))) (n (n (n (n (quad 21481037 21669920 21859025 22048340) (quad 22237853 22427553 22617429 22807470)) (n (quad 22997666 23188007 23378483 23569085) (quad 23759804 23950631 24141558 24332577))) (n (n (quad 24523680 24714860 24906110 25097423) (quad 25288793 25480214 25671680 25863186)) (n (quad 26054727 26246298 26437895 26629514) (quad 26821151 27012803 27204467 27396140)))) (n (n (n (quad 27587820 27779505 27971193 28162883) (quad 28354574 28546265 28737956 28929647)) (n (quad 29121338 29313029 29504720 29696411) (quad 29888102 30079793 30271484 30463175))) (quadraticTree 4 30654866 191691 0))))) (quadraticTree 8 33721922 191691 0)) (quadraticTree 9 82794818 191691 0))
private def tail114_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225440 239979 255204))))) (n (n (n (n (quad 271134 287789 305187 323349) (quad 342293 362039 382606 404014)) (n (quad 426281 449428 473473 498436) (quad 524336 551193 579025 607853))) (n (n (quad 637695 668571 700500 733502) (quad 767595 802800 839135 876620)) (n (quad 915274 955117 996167 1038445) (quad 1081969 1126759 1172834 1220214)))) (n (n (n (quad 1268917 1318964 1370373 1423164) (quad 1477356 1532969 1590021 1648533)) (n (quad 1708523 1770011 1833016 1897558) (quad 1963655 2031328 2100595 2171476))) (n (n (quad 2243990 2318157 2393995 2471525) (quad 2550765 2631735 2714454 2798942)) (n (quad 2885217 2973300 3063209 3154964) (quad 3248584 3344089 3441497 3540829)))))) (n (n (n (n (n (quad 3642103 3745339 3850556 3957774) (quad 4067011 4178288 4291623 4407036)) (n (quad 4524546 4644173 4765935 4889853) (quad 5015945 5144231 5274730 5407462))) (n (n (quad 5542445 5679700 5819245 5961100) (quad 6105284 6251817 6400717 6552005)) (n (quad 6705699 6861819 7020384 7181414) (quad 7344927 7510944 7679483 7850564)))) (n (n (n (quad 8024206 8200429 8379251 8560693) (quad 8744773 8931511 9120926 9313038)) (n (quad 9507865 9705428 9905745 10108836) (quad 10314720 10523416 10734943 10949320))) (n (n (quad 11166565 11386696 11609731 11835687) (quad 12064581 12296430 12531250 12769057)) (n (quad 13009867 13253695 13500556 13750465) (quad 14003436 14259483 14518620 14780860))))) (n (n (n (n (quad 15046216 15314701 15586327 15861106) (quad 16139050 16420170 16704477 16991982)) (n (quad 17282695 17576626 17873785 18174181) (quad 18477823 18784720 19094880 19408311))) (n (n (quad 19725021 20045017 20368306 20694895) (quad 21024790 21357997 21694522 22034370)) (n (quad 22377546 22724055 23073901 23427088) (quad 23783620 24143500 24506731 24873316)))) (n (n (n (quad 25243257 25616556 25993215 26373235) (quad 26756617 27143362 27533470 27926941)) (n (quad 28323775 28723972 29127532 29534455) (quad 29944741 30358390 30775402 31195777))) (quadraticTree 4 31619515 427101 3363))))) (quadraticTree 8 38856691 480909 3363)) (quadraticTree 9 271737715 1341837 3363))
private theorem ranks114_56 : buildWUTables 114 56 = (base114_56, tail114_56) := by decide +kernel
private theorem start114_56 : tailBase 114 56 = (191691, 15350974, 12649421, 1330319846) := by decide +kernel
private theorem plate114_56 : tailPlate 114 56 = (3363, 254999) := by decide +kernel
def c288_114_56 : Capacity 288 114 56 :=
  ⟨(base114_56, tail114_56),(780216, 133644499, 57274246, 26609234171),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c292_114_56 : Capacity 292 114 56 :=
  ⟨(base114_56, tail114_56),(793668, 137552305, 58294242, 27744468629),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c293_114_56 : Capacity 293 114 56 :=
  ⟨(base114_56, tail114_56),(797031, 138537664, 58549241, 28033178816),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c306_114_56 : Capacity 306 114 56 :=
  ⟨(base114_56, tail114_56),(840750, 151653364, 61864228, 31968500882),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c307_114_56 : Capacity 307 114 56 :=
  ⟨(base114_56, tail114_56),(844113, 152685805, 62119227, 32285460269),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c308_114_56 : Capacity 308 114 56 :=
  ⟨(base114_56, tail114_56),(847476, 153721609, 62374226, 32604487901),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c316_114_56 : Capacity 316 114 56 :=
  ⟨(base114_56, tail114_56),(874380, 162129109, 64414218, 35231972897),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c317_114_56 : Capacity 317 114 56 :=
  ⟨(base114_56, tail114_56),(877743, 163195180, 64669217, 35569917404),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c318_114_56 : Capacity 318 114 56 :=
  ⟨(base114_56, tail114_56),(881106, 164264614, 64924216, 35909997416),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c327_114_56 : Capacity 327 114 56 :=
  ⟨(base114_56, tail114_56),(911373, 174040855, 67219207, 39067925039),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c346_114_56 : Capacity 346 114 56 :=
  ⟨(base114_56, tail114_56),(975270, 195574144, 72064188, 46326560342),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c354_114_56 : Capacity 354 114 56 :=
  ⟨(base114_56, tail114_56),(1002174, 205003996, 74104180, 49631864714),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c356_114_56 : Capacity 356 114 56 :=
  ⟨(base114_56, tail114_56),(1008900, 207395089, 74614178, 50481899957),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c363_114_56 : Capacity 363 114 56 :=
  ⟨(base114_56, tail114_56),(1032441, 215869849, 76399171, 53532907721),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c364_114_56 : Capacity 364 114 56 :=
  ⟨(base114_56, tail114_56),(1035804, 217093981, 76654170, 53978491769),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c391_114_56 : Capacity 391 114 56 :=
  ⟨(base114_56, tail114_56),(1126605, 251416759, 83539143, 66958010447),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c392_114_56 : Capacity 392 114 56 :=
  ⟨(base114_56, tail114_56),(1129968, 252735055, 83794142, 67474782479),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩
def c393_114_56 : Capacity 393 114 56 :=
  ⟨(base114_56, tail114_56),(1133331, 254056714, 84049141, 67994194466),ranks114_56,
    statsWU_of_cached (by decide) start114_56 plate114_56 (by decide +kernel),by decide⟩

private def base94_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2303 4652 7046) (quad 11739 16521 21390 28551)) (n (quad 35841 43257 52955 62819) (quad 72845 85140 97635 110325))) (n (n (quad 125268 140442 155841 173474) (quad 191366 209510 229866 250506)) (n (quad 271422 294525 317934 341640) (quad 367505 393695 420200 448833)))) (n (n (n (quad 477807 507111 538509 570261) (quad 602355 636506 671021 705887)) (n (quad 742770 780024 817635 857220) (quad 897180 937500 979748 1022372))) (n (n (quad 1065356 1110220 1155460 1201060) (quad 1248492 1296300 1344468 1394420)) (n (quad 1444748 1495436 1547860 1600660) (quad 1653820 1708668 1763892 1819476))))) (n (n (n (n (quad 1876700 1934300 1992260 2051812) (quad 2111740 2172028 2233860 2296068)) (n (quad 2358636 2422700 2487140 2551940) (quad 2618188 2684812 2751796 2820180))) (n (n (quad 2888940 2958060 3028532 3099380) (quad 3170588 3243100 3315988 3389236)) (n (quad 3463740 3538620 3613860 3690308) (quad 3767132 3844316 3922660 4001380)))) (n (n (n (quad 4080460 4160652 4241220 4322148) (quad 4404140 4486508 4569236 4652980)) (n (quad 4737100 4821580 4907028 4992852) (quad 5079036 5166140 5253620 5341460))) (n (n (quad 5430172 5519260 5608708 5698980) (quad 5789628 5880636 5972420 6064580)) (n (quad 6157100 6250348 6343972 6437956) (quad 6532620 6627660 6723060 6819092)))))) (n (n (n (n (n (quad 6915500 7012268 7109620 7207348) (quad 7305436 7404060 7503060 7602420)) (n (quad 7702268 7802492 7903076 8004100) (quad 8105500 8207260 8309412 8411940))) (n (n (quad 8514828 8618061 8721624 8825502) (quad 8929681 9034147 9138886 9243885)) (n (quad 9349131 9454611 9560313 9666225) (quad 9772335 9878632 9985105 10091743)))) (n (n (n (quad 10198536 10305474 10412547 10519746) (quad 10627062 10734486 10842010 10949626)) (n (quad 11057326 11165103 11272950 11380860) (quad 11488827 11596845 11704908 11813011))) (n (n (quad 11921149 12029317 12137511 12245727) (quad 12353961 12462210 12570471 12678741)) (n (quad 12787018 12895300 13003585 13111872) (quad 13220160 13328448 13436736 13545024))))) (quadraticTree 6 13653312 108288 0))) (quadraticTree 8 20583744 108288 0)) (quadraticTree 9 48305472 108288 0))
private def tail94_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105260 113516) (quad 122244 131460 141180 151420)) (n (quad 162196 173524 185420 197900) (quad 210980 224676 239004 253980))))) (n (n (n (n (quad 269620 285940 302956 320684) (quad 339140 358340 378300 399036)) (n (quad 420564 442900 466060 490060) (quad 514916 540644 567260 594780))) (n (n (quad 623220 652596 682924 714220) (quad 746500 779780 814076 849404)) (n (quad 885780 923220 961740 1001356) (quad 1042084 1083940 1126940 1171100)))) (n (n (n (quad 1216436 1262964 1310700 1359660) (quad 1409860 1461316 1514044 1568060)) (n (quad 1623380 1680020 1737996 1797324) (quad 1858020 1920100 1983580 2048476))) (n (n (quad 2114804 2182580 2251820 2322540) (quad 2394756 2468484 2543740 2620540)) (n (quad 2698900 2778836 2860364 2943500) (quad 3028260 3114660 3202716 3292444)))))) (n (n (n (n (n (quad 3383860 3476980 3571820 3668396) (quad 3766724 3866820 3968700 4072380)) (n (quad 4177876 4285204 4394380 4505420) (quad 4618340 4733156 4849884 4968540))) (n (n (quad 5089140 5211699 5336232 5462754) (quad 5591279 5721821 5854394 5989011)) (n (quad 6125685 6264429 6405255 6548175) (quad 6693201 6840344 6989615 7141025)))) (n (n (n (quad 7294584 7450302 7608189 7768254) (quad 7930506 8094954 8261606 8430470)) (n (quad 8601554 8774865 8950410 9128196) (quad 9308229 9490515 9675060 9861869))) (n (n (quad 10050947 10242299 10435929 10631841) (quad 10830039 11030526 11233305 11438379)) (n (quad 11645750 11855420 12067391 12281664) (quad 12498240 12717120 12938304 13161792))))) (quadraticTree 6 13387584 228096 2304))) (quadraticTree 8 32630592 375552 2304)) (quadraticTree 9 203974464 965376 2304))
private theorem ranks94_47 : buildWUTables 94 47 = (base94_47, tail94_47) := by decide +kernel
private theorem start94_47 : tailBase 94 47 = (108288, 7137984, 5884024, 509413824) := by decide +kernel
private theorem plate94_47 : tailPlate 94 47 = (2304, 144008) := by decide +kernel
def c287_94_47 : Capacity 287 94 47 :=
  ⟨(base94_47, tail94_47),(555264, 92286912, 33821576, 18132113088),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c288_94_47 : Capacity 288 94 47 :=
  ⟨(base94_47, tail94_47),(557568, 92950464, 33965584, 18323216064),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c289_94_47 : Capacity 289 94 47 :=
  ⟨(base94_47, tail94_47),(559872, 93616320, 34109592, 18515648448),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c290_94_47 : Capacity 290 94 47 :=
  ⟨(base94_47, tail94_47),(562176, 94284480, 34253600, 18709414848),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c291_94_47 : Capacity 291 94 47 :=
  ⟨(base94_47, tail94_47),(564480, 94954944, 34397608, 18904519872),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c292_94_47 : Capacity 292 94 47 :=
  ⟨(base94_47, tail94_47),(566784, 95627712, 34541616, 19100968128),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c293_94_47 : Capacity 293 94 47 :=
  ⟨(base94_47, tail94_47),(569088, 96302784, 34685624, 19298764224),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c294_94_47 : Capacity 294 94 47 :=
  ⟨(base94_47, tail94_47),(571392, 96980160, 34829632, 19497912768),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c295_94_47 : Capacity 295 94 47 :=
  ⟨(base94_47, tail94_47),(573696, 97659840, 34973640, 19698418368),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c296_94_47 : Capacity 296 94 47 :=
  ⟨(base94_47, tail94_47),(576000, 98341824, 35117648, 19900285632),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c297_94_47 : Capacity 297 94 47 :=
  ⟨(base94_47, tail94_47),(578304, 99026112, 35261656, 20103519168),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c298_94_47 : Capacity 298 94 47 :=
  ⟨(base94_47, tail94_47),(580608, 99712704, 35405664, 20308123584),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c299_94_47 : Capacity 299 94 47 :=
  ⟨(base94_47, tail94_47),(582912, 100401600, 35549672, 20514103488),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c300_94_47 : Capacity 300 94 47 :=
  ⟨(base94_47, tail94_47),(585216, 101092800, 35693680, 20721463488),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c379_94_47 : Capacity 379 94 47 :=
  ⟨(base94_47, tail94_47),(767232, 162978240, 47070312, 41857161408),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c381_94_47 : Capacity 381 94 47 :=
  ⟨(base94_47, tail94_47),(771840, 164731584, 47358328, 42524309952),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c407_94_47 : Capacity 407 94 47 :=
  ⟨(base94_47, tail94_47),(831744, 188363712, 51102536, 51850554048),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c408_94_47 : Capacity 408 94 47 :=
  ⟨(base94_47, tail94_47),(834048, 189303744, 51246544, 52234087104),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c409_94_47 : Capacity 409 94 47 :=
  ⟨(base94_47, tail94_47),(836352, 190246080, 51390552, 52619502528),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c410_94_47 : Capacity 410 94 47 :=
  ⟨(base94_47, tail94_47),(838656, 191190720, 51534560, 53006804928),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c411_94_47 : Capacity 411 94 47 :=
  ⟨(base94_47, tail94_47),(840960, 192137664, 51678568, 53395998912),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c412_94_47 : Capacity 412 94 47 :=
  ⟨(base94_47, tail94_47),(843264, 193086912, 51822576, 53787089088),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c413_94_47 : Capacity 413 94 47 :=
  ⟨(base94_47, tail94_47),(845568, 194038464, 51966584, 54180080064),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c414_94_47 : Capacity 414 94 47 :=
  ⟨(base94_47, tail94_47),(847872, 194992320, 52110592, 54574976448),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c415_94_47 : Capacity 415 94 47 :=
  ⟨(base94_47, tail94_47),(850176, 195948480, 52254600, 54971782848),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c416_94_47 : Capacity 416 94 47 :=
  ⟨(base94_47, tail94_47),(852480, 196906944, 52398608, 55370503872),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c417_94_47 : Capacity 417 94 47 :=
  ⟨(base94_47, tail94_47),(854784, 197867712, 52542616, 55771144128),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c418_94_47 : Capacity 418 94 47 :=
  ⟨(base94_47, tail94_47),(857088, 198830784, 52686624, 56173708224),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c419_94_47 : Capacity 419 94 47 :=
  ⟨(base94_47, tail94_47),(859392, 199796160, 52830632, 56578200768),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩
def c420_94_47 : Capacity 420 94 47 :=
  ⟨(base94_47, tail94_47),(861696, 200763840, 52974640, 56984626368),ranks94_47,
    statsWU_of_cached (by decide) start94_47 plate94_47 (by decide +kernel),by decide⟩

private def base97_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2449 4945 7488) (quad 12476 17555 22725 30333)) (n (quad 38073 45945 56245 66715) (quad 77355 90410 103670 117135))) (n (n (quad 132999 149100 165438 184156) (quad 203140 222390 243998 265898)) (n (quad 288090 312615 337455 362610) (quad 390070 417865 445995 476399)))) (n (n (n (quad 507155 538263 571611 605325) (quad 639405 675688 712348 749385)) (n (quad 788585 828170 868140 910230) (quad 952710 995580 1040524 1085860))) (n (n (quad 1131588 1179341 1227486 1276023) (quad 1326536 1377440 1428737 1481960)) (n (quad 1535574 1589581 1645465 1701739) (quad 1758407 1816902 1875787 1935066))))) (n (n (n (n (quad 1996123 2057569 2119410 2182979) (quad 2246937 2311290 2377322 2443742)) (n (quad 2510558 2579003 2647836 2717065) (quad 2787874 2859070 2930663 3003786))) (n (n (quad 3077296 3151203 3226591 3302365) (quad 3378537 3456140 3534129 3612516)) (n (quad 3692285 3772439 3852992 3934877) (quad 4017147 4099816 4183768 4268104)))) (n (n (n (quad 4352840 4438809 4525162 4611915) (quad 4699852 4788172 4876893 4966748)) (n (quad 5056986 5147625 5239349 5331455) (quad 5423963 5517506 5611431 5705758))) (n (n (quad 5801071 5896765 5992862 6089895) (quad 6187309 6285126 6383830 6482914)) (n (quad 6582402 6682727 6783432 6884541) (quad 6986438 7088714 7191395 7294814)))))) (n (n (n (n (n (quad 7398612 7502815 7607707 7712977) (quad 7818653 7924968 8031661 8138760)) (n (quad 8246449 8354515 8462988 8572001) (quad 8681391 8791188 8901476 9012140))) (n (n (quad 9123212 9234725 9346614 9458911) (quad 9571600 9684665 9798090 9911860)) (n (quad 10025960 10140375 10255091 10370094) (quad 10485370 10600906 10716689 10832706)))) (n (n (n (quad 10948945 11065394 11182041 11298875) (quad 11415885 11533060 11650390 11767865)) (n (quad 11885475 12003211 12121064 12239025) (quad 12357086 12475239 12593476 12711790))) (n (n (quad 12830174 12948621 13067125 13185680) (quad 13304280 13422920 13541595 13660300)) (n (quad 13779031 13897784 14016555 14135341) (quad 14254139 14372946 14491760 14610579))))) (n (n (n (n (quad 14729401 14848225 14967050 15085875) (quad 15204700 15323525 15442350 15561175)) (n (quad 15680000 15798825 15917650 16036475) (quad 16155300 16274125 16392950 16511775))) (quadraticTree 4 16630600 118825 0)) (quadraticTree 5 18531800 118825 0)))) (quadraticTree 8 22334200 118825 0)) (quadraticTree 9 52753400 118825 0))
private def tail97_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113523) (quad 122257 131482 141214 151470)) (n (quad 162266 173619 185545 198061) (quad 211183 224928 239312 254352))))) (n (n (n (n (quad 270064 286465 303571 321399) (quad 339965 359286 379378 400258)) (n (quad 421942 444447 467789 491985) (quad 517051 543004 569860 597636))) (n (n (quad 626348 656013 686647 718267) (quad 750889 784530 819206 854934)) (n (quad 891730 929611 968593 1008693) (quad 1049927 1092312 1135864 1180600)))) (n (n (n (quad 1226536 1273689 1322075 1371711) (quad 1422613 1474798 1528282 1583082)) (n (quad 1639214 1696695 1755541 1815769) (quad 1877395 1940436 2004908 2070828))) (n (n (quad 2138212 2207077 2277439 2349315) (quad 2422721 2497674 2574190 2652286)) (n (quad 2731978 2813283 2896217 2980797) (quad 3067039 3154960 3244576 3335904)))))) (n (n (n (n (n (quad 3428960 3523761 3620323 3718663) (quad 3818797 3920742 4024514 4130130)) (n (quad 4237606 4346959 4458205 4571361) (quad 4686443 4803468 4922452 5043412))) (n (n (quad 5166364 5291325 5418311 5547339) (quad 5678425 5811585 5946835 6084190)) (n (quad 6223665 6365275 6509034 6654956) (quad 6803055 6953344 7105836 7260544)))) (n (n (n (quad 7417480 7576656 7738084 7901775) (quad 8067740 8235990 8406535 8579385)) (n (quad 8754550 8932039 9111861 9294025) (quad 9478539 9665411 9854649 10046260))) (n (n (quad 10240251 10436629 10635400 10836570) (quad 11040145 11246130 11454530 11665350)) (n (quad 11878594 12094266 12312370 12532909) (quad 12755886 12981304 13209165 13439471))))) (n (n (n (n (quad 13672224 13907425 14145075 14385175) (quad 14627725 14872725 15120175 15370075)) (n (quad 15622425 15877225 16134475 16394175) (quad 16656325 16920925 17187975 17457475))) (quadraticTree 4 17729425 274400 2450)) (quadraticTree 5 22413825 313600 2450)))) (quadraticTree 8 33664225 392000 2450)) (quadraticTree 9 213984225 1019200 2450))
private theorem ranks97_49 : buildWUTables 97 49 = (base97_49, tail97_49) := by decide +kernel
private theorem start97_49 : tailBase 97 49 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plate97_49 : tailPlate 97 49 = (2450, 158025) := by decide +kernel
def c302_97_49 : Capacity 302 97 49 :=
  ⟨(base97_49, tail97_49),(623525, 108772650, 39217150, 22467477550),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c303_97_49 : Capacity 303 97 49 :=
  ⟨(base97_49, tail97_49),(625975, 109515000, 39375175, 22692409600),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c304_97_49 : Capacity 304 97 49 :=
  ⟨(base97_49, tail97_49),(628425, 110259800, 39533200, 22918828800),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c305_97_49 : Capacity 305 97 49 :=
  ⟨(base97_49, tail97_49),(630875, 111007050, 39691225, 23146740050),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c308_97_49 : Capacity 308 97 49 :=
  ⟨(base97_49, tail97_49),(638225, 113263500, 40165300, 23839475100),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c310_97_49 : Capacity 310 97 49 :=
  ⟨(base97_49, tail97_49),(643125, 114780050, 40481350, 24308848550),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c313_97_49 : Capacity 313 97 49 :=
  ⟨(base97_49, tail97_49),(650475, 117073250, 40955425, 25024331850),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c314_97_49 : Capacity 314 97 49 :=
  ⟨(base97_49, tail97_49),(652925, 117842550, 41113450, 25265892050),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c315_97_49 : Capacity 315 97 49 :=
  ⟨(base97_49, tail97_49),(655375, 118614300, 41271475, 25508993300),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c316_97_49 : Capacity 316 97 49 :=
  ⟨(base97_49, tail97_49),(657825, 119388500, 41429500, 25753640500),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c317_97_49 : Capacity 317 97 49 :=
  ⟨(base97_49, tail97_49),(660275, 120165150, 41587525, 25999838550),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c318_97_49 : Capacity 318 97 49 :=
  ⟨(base97_49, tail97_49),(662725, 120944250, 41745550, 26247592350),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c320_97_49 : Capacity 320 97 49 :=
  ⟨(base97_49, tail97_49),(667625, 122509800, 42061600, 26747786800),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c349_97_49 : Capacity 349 97 49 :=
  ⟨(base97_49, tail97_49),(738675, 146311550, 46644325, 34726346550),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c350_97_49 : Capacity 350 97 49 :=
  ⟨(base97_49, tail97_49),(741125, 147169050, 46802350, 35026471550),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
def c351_97_49 : Capacity 351 97 49 :=
  ⟨(base97_49, tail97_49),(743575, 148029000, 46960375, 35328314000),ranks97_49,
    statsWU_of_cached (by decide) start97_49 plate97_49 (by decide +kernel),by decide⟩
private def base185_93 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 8741 17573 26496) (quad 44156 61995 80013 106761)) (n (quad 133773 161049 197045 233387) (quad 270075 315470 361290 407535))) (n (n (quad 462471 517908 573846 638456) (quad 703640 769398 843806 918858)) (n (quad 994554 1078875 1163907 1249650) (quad 1343990 1439105 1534995 1639451)))) (n (n (n (quad 1744743 1850871 1965531 2081085) (quad 2197533 2322476 2448368 2575209)) (n (quad 2710505 2846802 2984100 3129810) (quad 3276570 3424380 3580556 3737828))) (n (n (quad 3896196 4062881 4230705 4399668) (quad 4576896 4755303 4934889 5122685)) (n (quad 5311697 5501925 5700305 5899935) (quad 6100815 6309786 6520038 6731571))))) (n (n (n (n (quad 6951131 7172000 7394178 7624316) (quad 7855788 8088594 8329290 8571342)) (n (quad 8814750 9065975 9318575 9572550) (quad 9834266 10097373 10361871 10634031))) (n (n (quad 10907595 11182563 11465111 11749073) (quad 12034449 12327320 12621612 12917325)) (n (quad 13220445 13524990 13830960 14144246) (quad 14458958 14775096 15098457 15423243)))) (n (n (n (quad 15749456 16082798 16417565 16753759) (quad 17096989 17441643 17787725 18140749)) (n (quad 18495197 18851073 19213798 19577946) (quad 19943523 20315855 20689610 21064794))) (n (n (quad 21446640 21829908 22214606 22605872) (quad 22998560 23392678 23793271 24195285)) (n (quad 24598730 25008556 25419803 25832481) (quad 26251447 26671833 27093651 27521663)))))) (n (n (n (n (n (quad 27951095 28381959 28818924 29257308) (quad 29697125 30142949 30590192 31038868)) (n (quad 31493458 31949466 32406908 32870170) (quad 33334850 33800964 34272805 34746063))) (n (n (quad 35220756 35701082 36182825 36666003) (quad 37154721 37644855 38136425 38633441)) (n (quad 39131873 39631741 40136962 40643598) (quad 41151671 41665003 42179750 42695934)))) (n (n (n (quad 43217284 43740048 44264250 44793524) (quad 45324212 45856338 46393443 46931961)) (n (quad 47471918 48016760 48563015 49110709) (quad 49663195 50217093 50772431 51332467))) (n (n (quad 51893915 52456803 53024296 53593200) (quad 54163545 54738401 55314668 55892376)) (n (quad 56474502 57058038 57643016 58232318) (quad 58823030 59415184 60011569 60609363))))) (n (n (n (n (quad 61208600 61811974 62416757 63022983) (quad 63633253 64244931 64858053 65475125)) (n (quad 66093605 66713529 67337310 67962498) (quad 68589131 69219527 69851330 70484578))) (n (n (quad 71121496 71759820 72399590 73042936) (quad 73687688 74333886 74983567 75634653)) (n (quad 76287186 76943108 77600435 78259209) (quad 78921279 79584753 80249675 80917799)))) (n (n (n (quad 81587327 82258303 82932388 83607876) (quad 84284813 84964765 85646120 86328924)) (n (quad 87014650 87701778 88390356 89081762) (quad 89774570 90468828 91165821 91864215))) (n (n (quad 92564060 93266546 93970433 94675771) (quad 95383657 96092943 96803681 97516873)) (n (quad 98231465 98947509 99665914 100385718) (quad 101106975 101830499 102555422 103281798))))))) (n (n (n (n (n (n (quad 104010348 104740296 105471698 106205180) (quad 106940060 107676394 108414715 109154433)) (n (quad 109895606 110638672 111383135 112129053) (quad 112876771 113625885 114376455 115128731))) (n (n (quad 115882403 116637531 117394272 118152408) (quad 118912001 119673113 120435620 121199584)) (n (quad 121964974 122731759 123499909 124269394) (quad 125040184 125812250 126585563 127360094)))) (n (n (n (quad 128135815 128912698 129690715 130469839) (quad 131250043 132031300 132813584 133596869)) (n (quad 134381129 135166339 135952474 136739509) (quad 137527420 138316183 139105774 139896170))) (n (n (quad 140687348 141479285 142271959 143065348) (quad 143859430 144654184 145449589 146245624)) (n (quad 147042269 147839504 148637309 149435665) (quad 150234553 151033954 151833850 152634223))))) (n (n (n (n (quad 153435055 154236329 155038028 155840135) (quad 156642634 157445509 158248744 159052324)) (n (quad 159856234 160660459 161464985 162269798) (quad 163074884 163880230 164685823 165491650))) (n (n (quad 166297699 167103958 167910415 168717059) (quad 169523879 170330864 171138004 171945289)) (n (quad 172752709 173560255 174367918 175175689) (quad 175983560 176791523 177599570 178407694)))) (n (n (n (quad 179215888 180024145 180832459 181640824) (quad 182449234 183257684 184066169 184874684)) (n (quad 185683225 186491788 187300369 188108965) (quad 188917573 189726190 190534814 191343443))) (n (n (quad 192152075 192960709 193769344 194577979) (quad 195386614 196195249 197003884 197812519)) (quadraticTree 3 198621154 808635 0))))) (quadraticTree 7 205090234 808635 0))) (quadraticTree 9 308595514 808635 0))
private def tail185_93 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450775 475150 500500) (quad 526851 554229 582660 612171))) (n (n (quad 642789 674541 707455 741559) (quad 776881 813450 851295 890445)) (n (quad 930930 972780 1016025 1060696) (quad 1106824 1154440 1203575 1254261)))) (n (n (n (quad 1306528 1360408 1415932 1473131) (quad 1532036 1592679 1655090 1719301)) (n (quad 1785343 1853247 1923044 1994766) (quad 2068443 2144107 2221789 2301520))) (n (n (quad 2383331 2467254 2553319 2641558) (quad 2732002 2824682 2919629 3016875)) (n (quad 3116450 3218386 3322714 3429465) (quad 3538670 3650361 3764568 3881323)))))) (n (n (n (n (n (quad 4000657 4122601 4247186 4374444) (quad 4504405 4637101 4772563 4910822)) (n (quad 5051909 5195856 5342693 5492452) (quad 5645164 5800860 5959571 6121329))) (n (n (quad 6286164 6454108 6625192 6799447) (quad 6976904 7157595 7341550 7528801)) (n (quad 7719379 7913315 8110640 8311386) (quad 8515583 8723263 8934457 9149196)))) (n (n (n (quad 9367511 9589434 9814995 10044226) (quad 10277158 10513822 10754249 10998471)) (n (quad 11246518 11498422 11754214 12013925) (quad 12277586 12545229 12816884 13092583))) (n (n (quad 13372357 13656237 13944254 14236440) (quad 14532825 14833441 15138319 15447490)) (n (quad 15760985 16078836 16401073 16727728) (quad 17058832 17394416 17734511 18079149))))) (n (n (n (n (quad 18428360 18782176 19140628 19503747) (quad 19871564 20244111 20621418 21003517)) (n (quad 21390439 21782215 22178876 22580454) (quad 22986979 23398483 23814997 24236552))) (n (n (quad 24663179 25094910 25531775 25973806) (quad 26421034 26873490 27331205 27794211)) (n (quad 28262538 28736218 29215282 29699761) (quad 30189686 30685089 31186000 31692451)))) (n (n (n (quad 32204473 32722097 33245354 33774276) (quad 34308893 34849237 35395339 35947230)) (n (quad 36504941 37068504 37637949 38213308) (quad 38794612 39381892 39975179 40574505))) (n (n (quad 41179900 41791396 42409024 43032815) (quad 43662800 44299011 44941478 45590233)) (n (quad 46245307 46906731 47574536 48248754) (quad 48929415 49616551 50310193 51010372))))))) (n (n (n (n (n (n (quad 51717119 52430466 53150443 53877082) (quad 54610414 55350470 56097281 56850879)) (n (quad 57611294 58378558 59152702 59933757) (quad 60721754 61516725 62318700 63127711))) (n (n (quad 63943789 64766965 65597270 66434736) (quad 67279393 68131273 68990407 69856826)) (n (quad 70730561 71611643 72500102 73395968) (quad 74299271 75210040 76128304 77054092)))) (n (n (n (quad 77987432 78928352 79876880 80833043) (quad 81796868 82768382 83747611 84734581)) (n (quad 85729318 86731847 87742193 88760381) (quad 89786435 90820379 91862237 92912032))) (n (n (quad 93969787 95035525 96109268 97191038) (quad 98280857 99378746 100484726 101598818)) (n (quad 102721042 103851418 104989966 106136705) (quad 107291654 108454832 109626257 110805947))))) (n (n (n (n (quad 111993920 113190193 114394783 115607707) (quad 116828981 118058621 119296643 120543062)) (n (quad 121797893 123061151 124332850 125613004) (quad 126901627 128198732 129504332 130818440))) (n (n (quad 132141068 133472228 134811932 136160191) (quad 137517016 138882418 140256407 141638993)) (n (quad 143030186 144429995 145838429 147255497) (quad 148681207 150115567 151558585 153010268)))) (n (n (n (quad 154470623 155939657 157417376 158903786) (quad 160398893 161902702 163415218 164936446)) (n (quad 166466390 168005054 169552442 171108557) (quad 172673402 174246980 175829293 177420343))) (n (n (quad 179020132 180628661 182245931 183871943) (quad 185506697 187150193 188802431 190463411)) (quadraticTree 3 192133133 1678464 8742))))) (quadraticTree 7 205805621 1748400 8742))) (quadraticTree 9 500655797 2867376 8742))
private theorem ranks185_93 : buildWUTables 185 93 = (base185_93, tail185_93) := by decide +kernel
private theorem start185_93 : tailBase 185 93 = (808635, 105425606, 86860512, 14860251884) := by decide +kernel
private theorem plate185_93 : tailPlate 185 93 = (8742, 1076723) := by decide +kernel
def c555_185_93 : Capacity 555 185 93 :=
  ⟨(base185_93, tail185_93),(4051917, 1305439946, 486324745, 496066002224),ranks185_93,
    statsWU_of_cached (by decide) start185_93 plate185_93 (by decide +kernel),by decide⟩

end
end Koala7049
