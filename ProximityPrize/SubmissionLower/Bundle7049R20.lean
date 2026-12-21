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

private def base127_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4157 8375 12656) (quad 21088 29641 38316 51134)) (n (quad 64130 77304 94610 112148) (quad 129917 151804 173974 196425))) (n (n (quad 222977 249860 277071 308363) (quad 340031 372071 408169 444685)) (n (quad 481614 522575 563993 605862) (quad 651734 698099 744950 795772)))) (n (n (n (quad 847120 898986 954788 1011146) (quad 1068051 1128854 1190240 1252199)) (n (quad 1318015 1384438 1451457 1522289) (quad 1593749 1665825 1741667 1818155))) (n (n (quad 1895276 1976113 2057611 2139756) (quad 2225564 2312045 2399184 2489930)) (n (quad 2581358 2673452 2769094 2865424) (quad 2962425 3062912 3164090 3265941))))) (n (n (n (n (quad 3371214 3477179 3583819 3693815) (quad 3804505 3915869 4030525 4145874)) (n (quad 4261899 4381149 4501094 4621714) (quad 4745495 4869970 4995122 5123368))) (n (n (quad 5252310 5381928 5514576 5647919) (quad 5781940 5918924 6056605 6194963)) (n (quad 6336220 6478173 6620805 6766269) (quad 6912431 7059271 7208879 7359184)))) (n (n (n (quad 7510169 7663855 7818240 7973304) (quad 8131005 8289404 8448484 8610134)) (n (quad 8772484 8935514 9101050 9267285) (quad 9434202 9603558 9773615 9944353))) (n (n (quad 10117466 10291279 10465775 10642579) (quad 10820085 10998273 11178705 11359838)) (n (quad 11541655 11725649 11910346 12095726) (quad 12283219 12471414 12660294 12851220)))))) (n (n (n (n (n (quad 13042850 13235164 13429460 13624459) (quad 13820144 14017744 14216049 14415039)) (n (quad 14615880 14817425 15019657 15223673) (quad 15428395 15633803 15840931 16048764))) (n (n (quad 16257285 16467459 16678340 16889908) (quad 17103065 17316928 17531480 17747554)) (n (quad 17964336 18181806 18400734 18620369) (quad 18840694 19062410 19284835 19507949)))) (n (n (n (quad 19732390 19957539 20183379 20410479) (quad 20638289 20866789 21096485 21326890)) (n (quad 21557987 21790213 22023150 22256778) (quad 22491471 22726874 22962970 23200064))) (n (n (quad 23437870 23676368 23915800 24155943) (quad 24396780 24638484 24880901 25124011)) (n (quad 25367924 25612549 25857869 26103925) (quad 26350695 26598159 26846295 27095145))))) (n (n (n (n (quad 27344625 27594777 27845580 28097013) (quad 28349056 28601689 28854892 29108646)) (n (quad 29362932 29617731 29873025 30128796) (quad 30385026 30641698 30898795 31156300))) (n (n (quad 31414197 31672470 31931103 32190081) (quad 32449389 32709012 32968936 33229147)) (n (quad 33489631 33750375 34011366 34272591) (quad 34534038 34795695 35057550 35319592)))) (n (n (n (quad 35581810 35844193 36106731 36369414) (quad 36632232 36895176 37158237 37421406)) (n (quad 37684675 37948036 38211481 38475003) (quad 38738595 39002250 39265962 39529725))) (n (n (quad 39793533 40057381 40321264 40585177) (quad 40849116 41113077 41377056 41641050)) (n (quad 41905056 42169071 42433093 42697120) (quad 42961150 43225182 43489215 43753248))))))) (quadraticTree 8 44017281 264033 0)) (quadraticTree 9 111609729 264033 0))
private def tail127_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271215 287911 305363 323594) (quad 342624 362476 383170 404729)) (n (quad 427173 450525 474805 500036) (quad 526238 553434 581644 610891))) (n (n (quad 641195 672579 705063 738670) (quad 773420 809336 846438 884749)) (n (quad 924289 965081 1007145 1050504) (quad 1095178 1141190 1188560 1237311)))) (n (n (n (quad 1287463 1339039 1392059 1446546) (quad 1502520 1560004 1619018 1679585)) (n (quad 1741725 1805461 1870813 1937804) (quad 2006454 2076786 2148820 2222579))) (n (n (quad 2298083 2375355 2454415 2535286) (quad 2617988 2702544 2788974 2877301)) (n (quad 2967545 3059729 3153873 3250000) (quad 3348130 3448286 3550488 3654759)))))) (n (n (n (n (n (quad 3761119 3869591 3980195 4092954) (quad 4207888 4325020 4444370 4565961)) (n (quad 4689813 4815949 4944389 5075156) (quad 5208270 5343754 5481628 5621915))) (n (n (quad 5764635 5909811 6057463 6207614) (quad 6360284 6515496 6673270 6833629)) (n (quad 6996593 7162185 7330425 7501336) (quad 7674938 7851254 8030304 8212111)))) (n (n (n (quad 8396695 8584079 8774283 8967330) (quad 9163240 9362036 9563738 9768369)) (n (quad 9975949 10186501 10400045 10616604) (quad 10836198 11058850 11284580 11513411))) (n (n (quad 11745363 11980459 12218719 12460166) (quad 12704820 12952704 13203838 13458245)) (n (quad 13715945 13976961 14241313 14509024) (quad 14780114 15054606 15332520 15613878))))) (n (n (n (n (quad 15898701 16187010 16478826 16774170) (quad 17073062 17375522 17681570 17991225)) (n (quad 18304506 18621432 18942021 19266291) (quad 19594260 19925945 20261363 20600531))) (n (n (quad 20943465 21290181 21640695 21995022) (quad 22353177 22715175 23081030 23450756)) (n (quad 23824367 24201876 24583296 24968640) (quad 25357920 25751148 26148336 26549495)))) (n (n (n (quad 26954636 27363770 27776907 28194057) (quad 28615230 29040435 29469681 29902977)) (n (quad 30340331 30781751 31227245 31676820) (quad 32130483 32588241 33050100 33516066))) (n (n (quad 33986145 34460342 34938662 35421110) (quad 35907690 36398406 36893262 37392261)) (n (quad 37895406 38402700 38914145 39429743) (quad 39949496 40473405 41001471 41533695))))))) (quadraticTree 8 42070077 540540 4158)) (quadraticTree 9 316165437 1604988 4158))
private theorem ranks127_62 : buildWUTables 127 62 = (base127_62, tail127_62) := by decide +kernel
private theorem start127_62 : tailBase 127 62 = (264033, 23575167, 19421535, 2277384417) := by decide +kernel
private theorem plate127_62 : tailPlate 127 62 = (4158, 351267) := by decide +kernel
def c318_127_62 : Capacity 318 127 62 :=
  ⟨(base127_62, tail127_62),(1062369, 201204927, 86864799, 44252427681),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c319_127_62 : Capacity 319 127 62 :=
  ⟨(base127_62, tail127_62),(1066527, 202531329, 87216066, 44675549919),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c322_127_62 : Capacity 322 127 62 :=
  ⟨(base127_62, tail127_62),(1079001, 206535483, 88269867, 45960891669),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c323_127_62 : Capacity 323 127 62 :=
  ⟨(base127_62, tail127_62),(1083159, 207878517, 88621134, 46394691651),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c325_127_62 : Capacity 325 127 62 :=
  ⟨(base127_62, tail127_62),(1091475, 210577059, 89323668, 47270370609),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c327_127_62 : Capacity 327 127 62 :=
  ⟨(base127_62, tail127_62),(1099791, 213292233, 90026202, 48156876999),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c329_127_62 : Capacity 329 127 62 :=
  ⟨(base127_62, tail127_62),(1108107, 216024039, 90728736, 49054277349),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c330_127_62 : Capacity 330 127 62 :=
  ⟨(base127_62, tail127_62),(1112265, 217396179, 91080003, 49507083549),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c332_127_62 : Capacity 332 127 62 :=
  ⟨(base127_62, tail127_62),(1120581, 220152933, 91782537, 50420949579),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c333_127_62 : Capacity 333 127 62 :=
  ⟨(base127_62, tail127_62),(1124739, 221537547, 92133804, 50882026041),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c334_127_62 : Capacity 334 127 62 :=
  ⟨(base127_62, tail127_62),(1128897, 222926319, 92485071, 51345875889),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c335_127_62 : Capacity 335 127 62 :=
  ⟨(base127_62, tail127_62),(1133055, 224319249, 92836338, 51812507439),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c337_127_62 : Capacity 337 127 62 :=
  ⟨(base127_62, tail127_62),(1141371, 227117583, 93538872, 52754148909),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c338_127_62 : Capacity 338 127 62 :=
  ⟨(base127_62, tail127_62),(1145529, 228522987, 93890139, 53229175461),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c340_127_62 : Capacity 340 127 62 :=
  ⟨(base127_62, tail127_62),(1153845, 231346269, 94592673, 54187681779),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c341_127_62 : Capacity 341 127 62 :=
  ⟨(base127_62, tail127_62),(1158003, 232764147, 94943940, 54671178177),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c344_127_62 : Capacity 344 127 62 :=
  ⟨(base127_62, tail127_62),(1170477, 237042729, 95997741, 56138740119),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c345_127_62 : Capacity 345 127 62 :=
  ⟨(base127_62, tail127_62),(1174635, 238477239, 96349008, 56633646069),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c346_127_62 : Capacity 346 127 62 :=
  ⟨(base127_62, tail127_62),(1178793, 239915907, 96700275, 57131425197),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c347_127_62 : Capacity 347 127 62 :=
  ⟨(base127_62, tail127_62),(1182951, 241358733, 97051542, 57632085819),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c348_127_62 : Capacity 348 127 62 :=
  ⟨(base127_62, tail127_62),(1187109, 242805717, 97402809, 58135636251),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c349_127_62 : Capacity 349 127 62 :=
  ⟨(base127_62, tail127_62),(1191267, 244256859, 97754076, 58642084809),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c350_127_62 : Capacity 350 127 62 :=
  ⟨(base127_62, tail127_62),(1195425, 245712159, 98105343, 59151439809),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c352_127_62 : Capacity 352 127 62 :=
  ⟨(base127_62, tail127_62),(1203741, 248635233, 98807877, 60178902399),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c353_127_62 : Capacity 353 127 62 :=
  ⟨(base127_62, tail127_62),(1207899, 250103007, 99159144, 60697026621),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c355_127_62 : Capacity 355 127 62 :=
  ⟨(base127_62, tail127_62),(1216215, 253051029, 99861678, 61742102499),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c356_127_62 : Capacity 356 127 62 :=
  ⟨(base127_62, tail127_62),(1220373, 254531277, 100212945, 62269070787),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c358_127_62 : Capacity 358 127 62 :=
  ⟨(base127_62, tail127_62),(1228689, 257504247, 100915479, 63331909641),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c359_127_62 : Capacity 359 127 62 :=
  ⟨(base127_62, tail127_62),(1232847, 258996969, 101266746, 63867796839),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c360_127_62 : Capacity 360 127 62 :=
  ⟨(base127_62, tail127_62),(1237005, 260493849, 101618013, 64406673639),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c361_127_62 : Capacity 361 127 62 :=
  ⟨(base127_62, tail127_62),(1241163, 261994887, 101969280, 64948548357),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c363_127_62 : Capacity 363 127 62 :=
  ⟨(base127_62, tail127_62),(1249479, 265009437, 102671814, 66041324811),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c364_127_62 : Capacity 364 127 62 :=
  ⟨(base127_62, tail127_62),(1253637, 266522949, 103023081, 66592243179),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c365_127_62 : Capacity 365 127 62 :=
  ⟨(base127_62, tail127_62),(1257795, 268040619, 103374348, 67146192729),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c367_127_62 : Capacity 367 127 62 :=
  ⟨(base127_62, tail127_62),(1266111, 271088433, 104076882, 68263218639),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c369_127_62 : Capacity 369 127 62 :=
  ⟨(base127_62, tail127_62),(1274427, 274152879, 104779416, 69392469069),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c371_127_62 : Capacity 371 127 62 :=
  ⟨(base127_62, tail127_62),(1282743, 277233957, 105481950, 70534010547),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c372_127_62 : Capacity 372 127 62 :=
  ⟨(base127_62, tail127_62),(1286901, 278780733, 105833217, 71109411219),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c377_127_62 : Capacity 377 127 62 :=
  ⟨(base127_62, tail127_62),(1307691, 286576983, 107589552, 74033046549),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c378_127_62 : Capacity 378 127 62 :=
  ⟨(base127_62, tail127_62),(1311849, 288148707, 107940819, 74627158221),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c382_127_62 : Capacity 382 127 62 :=
  ⟨(base127_62, tail127_62),(1328481, 294477183, 109345887, 77035164129),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c383_127_62 : Capacity 383 127 62 :=
  ⟨(base127_62, tail127_62),(1332639, 296069697, 109697154, 77645096991),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c384_127_62 : Capacity 384 127 62 :=
  ⟨(base127_62, tail127_62),(1336797, 297666369, 110048421, 78258219039),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c385_127_62 : Capacity 385 127 62 :=
  ⟨(base127_62, tail127_62),(1340955, 299267199, 110399688, 78874538589),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c386_127_62 : Capacity 386 127 62 :=
  ⟨(base127_62, tail127_62),(1345113, 300872187, 110750955, 79494063957),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c387_127_62 : Capacity 387 127 62 :=
  ⟨(base127_62, tail127_62),(1349271, 302481333, 111102222, 80116803459),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c389_127_62 : Capacity 389 127 62 :=
  ⟨(base127_62, tail127_62),(1357587, 305712099, 111804756, 81371958129),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c390_127_62 : Capacity 390 127 62 :=
  ⟨(base127_62, tail127_62),(1361745, 307333719, 112156023, 82004389929),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c391_127_62 : Capacity 391 127 62 :=
  ⟨(base127_62, tail127_62),(1365903, 308959497, 112507290, 82640069127),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c393_127_62 : Capacity 393 127 62 :=
  ⟨(base127_62, tail127_62),(1374219, 312223527, 113209824, 83921202981),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c395_127_62 : Capacity 395 127 62 :=
  ⟨(base127_62, tail127_62),(1382535, 315504189, 113912358, 85215426219),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c396_127_62 : Capacity 396 127 62 :=
  ⟨(base127_62, tail127_62),(1386693, 317150757, 114263625, 85867467147),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c397_127_62 : Capacity 397 127 62 :=
  ⟨(base127_62, tail127_62),(1390851, 318801483, 114614892, 86522805369),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c398_127_62 : Capacity 398 127 62 :=
  ⟨(base127_62, tail127_62),(1395009, 320456367, 114966159, 87181449201),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c399_127_62 : Capacity 399 127 62 :=
  ⟨(base127_62, tail127_62),(1399167, 322115409, 115317426, 87843406959),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c401_127_62 : Capacity 401 127 62 :=
  ⟨(base127_62, tail127_62),(1407483, 325445967, 116019960, 89177297517),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c404_127_62 : Capacity 404 127 62 :=
  ⟨(base127_62, tail127_62),(1419957, 330472989, 117073761, 91203195699),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c405_127_62 : Capacity 405 127 62 :=
  ⟨(base127_62, tail127_62),(1424115, 332156979, 117425028, 91885211649),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c406_127_62 : Capacity 406 127 62 :=
  ⟨(base127_62, tail127_62),(1428273, 333845127, 117776295, 92570599737),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c408_127_62 : Capacity 408 127 62 :=
  ⟨(base127_62, tail127_62),(1436589, 337233897, 118478829, 93951525591),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c412_127_62 : Capacity 412 127 62 :=
  ⟨(base127_62, tail127_62),(1453221, 344061333, 119883897, 96754208859),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c413_127_62 : Capacity 413 127 62 :=
  ⟨(base127_62, tail127_62),(1457379, 345778587, 120235164, 97463434761),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c416_127_62 : Capacity 416 127 62 :=
  ⟨(base127_62, tail127_62),(1469853, 350955297, 121288965, 99611777727),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c417_127_62 : Capacity 417 127 62 :=
  ⟨(base127_62, tail127_62),(1474011, 352689183, 121640232, 100334808189),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c418_127_62 : Capacity 418 127 62 :=
  ⟨(base127_62, tail127_62),(1478169, 354427227, 121991499, 101061310581),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c419_127_62 : Capacity 419 127 62 :=
  ⟨(base127_62, tail127_62),(1482327, 356169429, 122342766, 101791293219),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c420_127_62 : Capacity 420 127 62 :=
  ⟨(base127_62, tail127_62),(1486485, 357915789, 122694033, 102524764419),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c427_127_62 : Capacity 427 127 62 :=
  ⟨(base127_62, tail127_62),(1515591, 370256733, 125152902, 107757441099),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c428_127_62 : Capacity 428 127 62 :=
  ⟨(base127_62, tail127_62),(1519749, 372036357, 125504169, 108519120171),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c429_127_62 : Capacity 429 127 62 :=
  ⟨(base127_62, tail127_62),(1523907, 373820139, 125855436, 109284362649),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c430_127_62 : Capacity 430 127 62 :=
  ⟨(base127_62, tail127_62),(1528065, 375608079, 126206703, 110053176849),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c431_127_62 : Capacity 431 127 62 :=
  ⟨(base127_62, tail127_62),(1532223, 377400177, 126557970, 110825571087),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c432_127_62 : Capacity 432 127 62 :=
  ⟨(base127_62, tail127_62),(1536381, 379196433, 126909237, 111601553679),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c433_127_62 : Capacity 433 127 62 :=
  ⟨(base127_62, tail127_62),(1540539, 380996847, 127260504, 112381132941),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c434_127_62 : Capacity 434 127 62 :=
  ⟨(base127_62, tail127_62),(1544697, 382801419, 127611771, 113164317189),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c435_127_62 : Capacity 435 127 62 :=
  ⟨(base127_62, tail127_62),(1548855, 384610149, 127963038, 113951114739),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c436_127_62 : Capacity 436 127 62 :=
  ⟨(base127_62, tail127_62),(1553013, 386423037, 128314305, 114741533907),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c437_127_62 : Capacity 437 127 62 :=
  ⟨(base127_62, tail127_62),(1557171, 388240083, 128665572, 115535583009),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c438_127_62 : Capacity 438 127 62 :=
  ⟨(base127_62, tail127_62),(1561329, 390061287, 129016839, 116333270361),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c439_127_62 : Capacity 439 127 62 :=
  ⟨(base127_62, tail127_62),(1565487, 391886649, 129368106, 117134604279),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c440_127_62 : Capacity 440 127 62 :=
  ⟨(base127_62, tail127_62),(1569645, 393716169, 129719373, 117939593079),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c441_127_62 : Capacity 441 127 62 :=
  ⟨(base127_62, tail127_62),(1573803, 395549847, 130070640, 118748245077),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c442_127_62 : Capacity 442 127 62 :=
  ⟨(base127_62, tail127_62),(1577961, 397387683, 130421907, 119560568589),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩
def c443_127_62 : Capacity 443 127 62 :=
  ⟨(base127_62, tail127_62),(1582119, 399229677, 130773174, 120376571931),ranks127_62,
    statsWU_of_cached (by decide) start127_62 plate127_62 (by decide +kernel),by decide⟩

private def base118_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3599 7256 10970) (quad 18279 25701 33234 44355)) (n (quad 55641 67089 82115 97355) (quad 112805 131820 151095 170625))) (n (n (quad 193704 217086 240765 267974) (quad 295526 323414 354810 386586)) (n (quad 418734 454365 490410 526860) (quad 566765 607115 647900 692109)))) (n (n (n (quad 736791 781935 830469 879501) (quad 929019 981890 1035281 1089179)) (n (quad 1146390 1204140 1262415 1323960) (quad 1386060 1448700 1514564 1580996))) (n (n (quad 1647980 1718139 1788876 1860174) (quad 1934595 2009601 2085174 2163815)) (n (quad 2243045 2322845 2405655 2489055) (quad 2573025 2659945 2747455 2835535))))) (n (n (n (n (quad 2926505 3018065 3110195 3205155) (quad 3300705 3396825 3495715 3595195)) (n (quad 3695245 3798005 3901355 4005275) (quad 4111845 4219005 4326735 4437055))) (n (n (quad 4547965 4659445 4773455 4888055) (quad 5003225 5120865 5239095 5357895)) (n (quad 5479105 5600905 5723275 5847995) (quad 5973305 6099185 6227355 6356115)))) (n (n (n (quad 6485445 6617005 6749155 6881875) (quad 7016765 7152245 7288295 7426455)) (n (quad 7565205 7704525 7845895 7987855) (quad 8130385 8274905 8420015 8565695))) (n (n (quad 8713305 8861505 9010275 9160915) (quad 9312145 9463945 9617555 9771755)) (n (quad 9926525 10083045 10240155 10397835) (quad 10557205 10717165 10877695 11039855)))))) (n (n (n (n (n (quad 11202605 11365925 11530815 11696295) (quad 11862345 12029905 12198055 12366775)) (n (quad 12536945 12707705 12879035 13051755) (quad 13225065 13398945 13574155 13749955))) (n (n (quad 13926325 14103965 14282195 14460995) (quad 14641005 14821605 15002775 15185095)) (n (quad 15368005 15551485 15736055 15921215) (quad 16106945 16293705 16481055 16668975)))) (n (n (n (quad 16857865 17047345 17237395 17428355) (quad 17619905 17812025 18004995 18198555)) (n (quad 18392685 18587605 18783115 18979195) (quad 19176005 19373405 19571375 19770015))) (n (n (quad 19969245 20169045 20369455 20570455) (quad 20772025 20974146 21176799 21379965)) (n (quad 21583626 21787764 21992361 22197400) (quad 22402864 22608736 22815000 23021640))))) (n (n (n (n (quad 23228640 23435985 23643660 23851650) (quad 24059941 24268519 24477370 24686481)) (n (quad 24895839 25105431 25315245 25525269) (quad 25735491 25945900 26156485 26367235))) (n (n (quad 26578140 26789190 27000375 27211686) (quad 27423114 27634650 27846286 28058014)) (n (quad 28269826 28481715 28693674 28905696) (quad 29117775 29329905 29542080 29754295)))) (n (n (n (quad 29966545 30178825 30391131 30603459) (quad 30815805 31028166 31240539 31452921)) (n (quad 31665310 31877704 32090101 32302500) (quad 32514900 32727300 32939700 33152100))) (quadraticTree 4 33364500 212400 0))))) (quadraticTree 8 36762900 212400 0)) (quadraticTree 9 91137300 212400 0))
private def tail118_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225455 240005 255245))))) (n (n (n (n (quad 271195 287875 305305 323505) (quad 342495 362295 382925 404405)) (n (quad 426755 449995 474145 499225) (quad 525255 552255 580245 609245))) (n (n (quad 639275 670355 702505 735745) (quad 770095 805575 842205 880005)) (n (quad 918995 959195 1000625 1043305) (quad 1087255 1132495 1179045 1226925)))) (n (n (n (quad 1276155 1326755 1378745 1432145) (quad 1486975 1543255 1601005 1660245)) (n (quad 1720995 1783275 1847105 1912505) (quad 1979495 2048095 2118325 2190205))) (n (n (quad 2263755 2338995 2415945 2494625) (quad 2575055 2657255 2741245 2827045)) (n (quad 2914675 3004155 3095505 3188745) (quad 3283895 3380975 3480005 3581005)))))) (n (n (n (n (n (quad 3683995 3788995 3896025 4005105) (quad 4116255 4229495 4344845 4462325)) (n (quad 4581955 4703755 4827745 4953945) (quad 5082375 5213055 5346005 5481245))) (n (n (quad 5618795 5758675 5900905 6045505) (quad 6192495 6341895 6493725 6648005)) (n (quad 6804755 6963995 7125745 7290025) (quad 7456855 7626255 7798245 7972845)))) (n (n (n (quad 8150075 8329955 8512505 8697745) (quad 8885695 9076375 9269805 9466005)) (n (quad 9664995 9866795 10071425 10278905) (quad 10489255 10702495 10918645 11137725))) (n (n (quad 11359755 11584755 11812745 12043745) (quad 12277775 12514854 12755001 12998235)) (n (quad 13244574 13494036 13746639 14002400) (quad 14261336 14523464 14788800 15057360))))) (n (n (n (n (quad 15329160 15604215 15882540 16164150) (quad 16449059 16737281 17028830 17323719)) (n (quad 17621961 17923569 18228555 18536931) (quad 18848709 19163900 19482515 19804565))) (n (n (quad 20130060 20459010 20791425 21127314) (quad 21466686 21809550 22155914 22505786)) (n (quad 22859174 23216085 23576526 23940504) (quad 24308025 24679095 25053720 25431905)))) (n (n (n (quad 25813655 26198975 26587869 26980341) (quad 27376395 27776034 28179261 28586079)) (n (quad 28996490 29410496 29828099 30249300) (quad 30674100 31102500 31534500 31970100))) (quadraticTree 4 32409300 442800 3600))))) (quadraticTree 8 39926100 500400 3600)) (quadraticTree 9 285532500 1422000 3600))
private theorem ranks118_59 : buildWUTables 118 59 = (base118_59, tail118_59) := by decide +kernel
private theorem start118_59 : tailBase 118 59 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plate118_59 : tailPlate 118 59 = (3600, 282610) := by decide +kernel
def c288_118_59 : Capacity 288 118 59 :=
  ⟨(base118_59, tail118_59),(828000, 142578300, 62840900, 28448369100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c289_118_59 : Capacity 289 118 59 :=
  ⟨(base118_59, tail118_59),(831600, 143618700, 63123510, 28749044700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c299_118_59 : Capacity 299 118 59 :=
  ⟨(base118_59, tail118_59),(867600, 154220700, 65949610, 31871630700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c300_118_59 : Capacity 300 118 59 :=
  ⟨(base118_59, tail118_59),(871200, 155300700, 66232220, 32195630700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c301_118_59 : Capacity 301 118 59 :=
  ⟨(base118_59, tail118_59),(874800, 156384300, 66514830, 32521794300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c306_118_59 : Capacity 306 118 59 :=
  ⟨(base118_59, tail118_59),(892800, 161856300, 67927880, 34185318300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c310_118_59 : Capacity 310 118 59 :=
  ⟨(base118_59, tail118_59),(907200, 166298700, 69058320, 35555816700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c319_118_59 : Capacity 319 118 59 :=
  ⟨(base118_59, tail118_59),(939600, 176504700, 71601810, 38770922700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c320_118_59 : Capacity 320 118 59 :=
  ⟨(base118_59, tail118_59),(943200, 177656700, 71884420, 39139562700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c321_118_59 : Capacity 321 118 59 :=
  ⟨(base118_59, tail118_59),(946800, 178812300, 72167030, 39510510300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c332_118_59 : Capacity 332 118 59 :=
  ⟨(base118_59, tail118_59),(986400, 191761500, 75275740, 43745294700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c335_118_59 : Capacity 335 118 59 :=
  ⟨(base118_59, tail118_59),(997200, 195368700, 76123570, 44950106700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c336_118_59 : Capacity 336 118 59 :=
  ⟨(base118_59, tail118_59),(1000800, 196578300, 76406180, 45356532300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c340_118_59 : Capacity 340 118 59 :=
  ⟨(base118_59, tail118_59),(1015200, 201452700, 77536620, 47006534700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c341_118_59 : Capacity 341 118 59 :=
  ⟨(base118_59, tail118_59),(1018800, 202680300, 77819230, 47425146300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c343_118_59 : Capacity 343 118 59 :=
  ⟨(base118_59, tail118_59),(1026000, 205146300, 78384450, 48269753100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c344_118_59 : Capacity 344 118 59 :=
  ⟨(base118_59, tail118_59),(1029600, 206384700, 78667060, 48695762700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c346_118_59 : Capacity 346 118 59 :=
  ⟨(base118_59, tail118_59),(1036800, 208872300, 79232280, 49555230300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c347_118_59 : Capacity 347 118 59 :=
  ⟨(base118_59, tail118_59),(1040400, 210121500, 79514890, 49988702700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c363_118_59 : Capacity 363 118 59 :=
  ⟨(base118_59, tail118_59),(1098000, 230598300, 84036650, 57269429100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c370_118_59 : Capacity 370 118 59 :=
  ⟨(base118_59, tail118_59),(1123200, 239846700, 86014920, 60663692700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c374_118_59 : Capacity 374 118 59 :=
  ⟨(base118_59, tail118_59),(1137600, 245210700, 87145360, 62661800700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c380_118_59 : Capacity 380 118 59 :=
  ⟨(base118_59, tail118_59),(1159200, 253364700, 88841020, 65739998700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c381_118_59 : Capacity 381 118 59 :=
  ⟨(base118_59, tail118_59),(1162800, 254736300, 89123630, 66262578300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c382_118_59 : Capacity 382 118 59 :=
  ⟨(base118_59, tail118_59),(1166400, 256111500, 89406240, 66787904700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c383_118_59 : Capacity 383 118 59 :=
  ⟨(base118_59, tail118_59),(1170000, 257490300, 89688850, 67315985100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c384_118_59 : Capacity 384 118 59 :=
  ⟨(base118_59, tail118_59),(1173600, 258872700, 89971460, 67846826700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c388_118_59 : Capacity 388 118 59 :=
  ⟨(base118_59, tail118_59),(1188000, 264438300, 91101900, 69997949100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c389_118_59 : Capacity 389 118 59 :=
  ⟨(base118_59, tail118_59),(1191600, 265838700, 91384510, 70542704700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c394_118_59 : Capacity 394 118 59 :=
  ⟨(base118_59, tail118_59),(1209600, 272894700, 92797560, 73308692700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c395_118_59 : Capacity 395 118 59 :=
  ⟨(base118_59, tail118_59),(1213200, 274316700, 93080170, 73870382700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c396_118_59 : Capacity 396 118 59 :=
  ⟨(base118_59, tail118_59),(1216800, 275742300, 93362780, 74434920300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c397_118_59 : Capacity 397 118 59 :=
  ⟨(base118_59, tail118_59),(1220400, 277171500, 93645390, 75002312700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c398_118_59 : Capacity 398 118 59 :=
  ⟨(base118_59, tail118_59),(1224000, 278604300, 93928000, 75572567100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c399_118_59 : Capacity 399 118 59 :=
  ⟨(base118_59, tail118_59),(1227600, 280040700, 94210610, 76145690700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c401_118_59 : Capacity 401 118 59 :=
  ⟨(base118_59, tail118_59),(1234800, 282924300, 94775830, 77300574300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c402_118_59 : Capacity 402 118 59 :=
  ⟨(base118_59, tail118_59),(1238400, 284371500, 95058440, 77882348700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c404_118_59 : Capacity 404 118 59 :=
  ⟨(base118_59, tail118_59),(1245600, 287276700, 95623660, 79054598700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c405_118_59 : Capacity 405 118 59 :=
  ⟨(base118_59, tail118_59),(1249200, 288734700, 95906270, 79645088700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c407_118_59 : Capacity 407 118 59 :=
  ⟨(base118_59, tail118_59),(1256400, 291661500, 96471490, 80834834700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c413_118_59 : Capacity 413 118 59 :=
  ⟨(base118_59, tail118_59),(1278000, 300528300, 98167150, 84474719100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c414_118_59 : Capacity 414 118 59 :=
  ⟨(base118_59, tail118_59),(1281600, 302018700, 98449760, 85091744700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c415_118_59 : Capacity 415 118 59 :=
  ⟨(base118_59, tail118_59),(1285200, 303512700, 98732370, 85711754700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c416_118_59 : Capacity 416 118 59 :=
  ⟨(base118_59, tail118_59),(1288800, 305010300, 99014980, 86334756300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c417_118_59 : Capacity 417 118 59 :=
  ⟨(base118_59, tail118_59),(1292400, 306511500, 99297590, 86960756700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c418_118_59 : Capacity 418 118 59 :=
  ⟨(base118_59, tail118_59),(1296000, 308016300, 99580200, 87589763100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c419_118_59 : Capacity 419 118 59 :=
  ⟨(base118_59, tail118_59),(1299600, 309524700, 99862810, 88221782700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c420_118_59 : Capacity 420 118 59 :=
  ⟨(base118_59, tail118_59),(1303200, 311036700, 100145420, 88856822700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c421_118_59 : Capacity 421 118 59 :=
  ⟨(base118_59, tail118_59),(1306800, 312552300, 100428030, 89494890300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c423_118_59 : Capacity 423 118 59 :=
  ⟨(base118_59, tail118_59),(1314000, 315594300, 100993250, 90780137100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c424_118_59 : Capacity 424 118 59 :=
  ⟨(base118_59, tail118_59),(1317600, 317120700, 101275860, 91427330700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c426_118_59 : Capacity 426 118 59 :=
  ⟨(base118_59, tail118_59),(1324800, 320184300, 101841080, 92730894300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c427_118_59 : Capacity 427 118 59 :=
  ⟨(base118_59, tail118_59),(1328400, 321721500, 102123690, 93387278700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c428_118_59 : Capacity 428 118 59 :=
  ⟨(base118_59, tail118_59),(1332000, 323262300, 102406300, 94046741100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c429_118_59 : Capacity 429 118 59 :=
  ⟨(base118_59, tail118_59),(1335600, 324806700, 102688910, 94709288700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c430_118_59 : Capacity 430 118 59 :=
  ⟨(base118_59, tail118_59),(1339200, 326354700, 102971520, 95374928700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c431_118_59 : Capacity 431 118 59 :=
  ⟨(base118_59, tail118_59),(1342800, 327906300, 103254130, 96043668300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c432_118_59 : Capacity 432 118 59 :=
  ⟨(base118_59, tail118_59),(1346400, 329461500, 103536740, 96715514700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c433_118_59 : Capacity 433 118 59 :=
  ⟨(base118_59, tail118_59),(1350000, 331020300, 103819350, 97390475100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c434_118_59 : Capacity 434 118 59 :=
  ⟨(base118_59, tail118_59),(1353600, 332582700, 104101960, 98068556700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c435_118_59 : Capacity 435 118 59 :=
  ⟨(base118_59, tail118_59),(1357200, 334148700, 104384570, 98749766700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c436_118_59 : Capacity 436 118 59 :=
  ⟨(base118_59, tail118_59),(1360800, 335718300, 104667180, 99434112300),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c437_118_59 : Capacity 437 118 59 :=
  ⟨(base118_59, tail118_59),(1364400, 337291500, 104949790, 100121600700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c438_118_59 : Capacity 438 118 59 :=
  ⟨(base118_59, tail118_59),(1368000, 338868300, 105232400, 100812239100),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c440_118_59 : Capacity 440 118 59 :=
  ⟨(base118_59, tail118_59),(1375200, 342032700, 105797620, 102202994700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩
def c444_118_59 : Capacity 444 118 59 :=
  ⟨(base118_59, tail118_59),(1389600, 348404700, 106928060, 105022622700),ranks118_59,
    statsWU_of_cached (by decide) start118_59 plate118_59 (by decide +kernel),by decide⟩

private def base122_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3843 7746 11708) (quad 19509 27427 35460 47325)) (n (quad 59361 71565 87591 103839) (quad 120305 140580 161125 181935))) (n (n (quad 206538 231456 256683 285684) (quad 315042 344750 378210 412066)) (n (quad 446310 484281 522684 561510) (quad 604035 647025 690470 737583)))) (n (n (n (quad 785191 833283 885009 937257) (quad 990015 1046370 1103271 1160705)) (n (quad 1221696 1283254 1345365 1410990) (quad 1477200 1543980 1614228 1685076))) (n (n (quad 1756508 1831359 1906822 1982880) (quad 2062305 2142351 2223000 2306961)) (n (quad 2391549 2476745 2565195 2654275) (quad 2743965 2836848 2930361 3024484))))) (n (n (n (n (quad 3121738 3219622 3318116 3419679) (quad 3521872 3624675 3730485 3836925)) (n (quad 3943975 4053970 4164595 4275830) (quad 4389948 4504696 4620054 4738233))) (n (n (quad 4857042 4976461 5098639 5221447) (quad 5344865 5470980 5597725 5725080)) (n (quad 5855070 5985690 6116920 6250723) (quad 6385156 6520199 6657753 6795937)))) (n (n (n (quad 6934731 7075974 7217847 7360330) (quad 7505200 7650700 7796810 7945245)) (n (quad 8094310 8243985 8395923 8548491) (quad 8701669 8857048 9013057 9169676))) (n (n (quad 9328434 9487822 9647820 9809895) (quad 9972600 10135915 10301245 10467205)) (n (quad 10633775 10802298 10971451 11141214) (quad 11312868 11485152 11658046 11832769)))))) (n (n (n (n (n (quad 12008122 12184085 12361815 12540175) (quad 12719145 12899820 13081125 13263040)) (n (quad 13446598 13630786 13815584 14001963) (quad 14188972 14376591 14565729 14755497))) (n (n (quad 14945875 15137710 15330175 15523250) (quad 15717720 15912820 16108530 16305573)) (n (quad 16503246 16701529 16901083 17101267) (quad 17302061 17504064 17706697 17909940)))) (n (n (n (quad 18114330 18319350 18524980 18731695) (quad 18939040 19146995 19355973 19565581)) (n (quad 19775799 19986978 20198787 20411206) (quad 20624524 20838472 21053030 21268425))) (n (n (quad 21484450 21701085 21918495 22136535) (quad 22355185 22574548 22794541 23015144)) (n (quad 23236398 23458282 23680776 23903860) (quad 24127514 24351719 24576456 24801706))))) (n (n (n (n (quad 25027451 25253673 25480354 25707477) (quad 25935025 26162981 26391329 26620053)) (n (quad 26849137 27078566 27308325 27538399) (quad 27768774 27999436 28230371 28461566))) (n (n (quad 28693008 28924684 29156582 29388690) (quad 29620996 29853489 30086158 30318992)) (n (quad 30551981 30785115 31018384 31251779) (quad 31485291 31718911 31952631 32186443)))) (n (n (n (quad 32420339 32654312 32888355 33122461) (quad 33356624 33590838 33825097 34059396)) (n (quad 34293730 34528094 34762484 34996896) (quad 35231326 35465771 35700228 35934694))) (n (n (quad 36169167 36403645 36638126 36872609) (quad 37107093 37341577 37576061 37810545)) (n (quad 38045029 38279513 38513997 38748481) (quad 38982965 39217449 39451933 39686417))))))) (quadraticTree 8 39920901 234484 0)) (quadraticTree 9 99948805 234484 0))
private def tail122_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255254))))) (n (n (n (n (quad 271212 287904 305350 323571) (quad 342588 362421 383091 404619)) (n (quad 427025 450330 474555 499720) (quad 525846 552954 581064 610197))) (n (n (quad 640374 671615 703941 737373) (quad 771931 807636 844509 882570)) (n (quad 921840 962340 1004090 1047111) (quad 1091424 1137049 1184007 1232319)))) (n (n (n (quad 1282005 1333086 1385583 1439516) (quad 1494906 1551774 1610140 1670025)) (n (quad 1731450 1794435 1859001 1925169) (quad 1992959 2062392 2133489 2206270))) (n (n (quad 2280756 2356968 2434926 2514651) (quad 2596164 2679485 2764635 2851635)) (n (quad 2940505 3031266 3123939 3218544) (quad 3315102 3413634 3514160 3616701)))))) (n (n (n (n (n (quad 3721278 3827911 3936621 4047429) (quad 4160355 4275420 4392645 4512050)) (n (quad 4633656 4757484 4883554 5011887) (quad 5142504 5275425 5410671 5548263))) (n (n (quad 5688221 5830566 5975319 6122500) (quad 6272130 6424230 6578820 6735921)) (n (quad 6895554 7057739 7222497 7389849) (quad 7559815 7732416 7907673 8085606)))) (n (n (n (quad 8266236 8449584 8635670 8824515) (quad 9016140 9210565 9407811 9607899)) (n (quad 9810849 10016682 10225419 10437080) (quad 10651686 10869258 11089816 11313381))) (n (n (quad 11539974 11769615 12002325 12238125) (quad 12477035 12719076 12964269 13212634)) (n (quad 13464192 13718964 13976970 14238230) (quad 14502764 14770591 15041730 15316200))))) (n (n (n (n (quad 15594019 15875205 16159776 16447749) (quad 16739141 17033969 17332249 17633997)) (n (quad 17939229 18247960 18560205 18875979) (quad 19195296 19518170 19844615 20174644))) (n (n (quad 20508270 20845506 21186364 21530856) (quad 21878994 22230789 22586252 22945394)) (n (quad 23308225 23674755 24044994 24418951) (quad 24796635 25178055 25563219 25952135)))) (n (n (n (quad 26344811 26741254 27141471 27545469) (quad 27953254 28364832 28780209 29199390)) (n (quad 29622380 30049184 30479806 30914250) (quad 31352520 31794619 32240550 32690316))) (n (n (quad 33143919 33601361 34062644 34527769) (quad 34996737 35469549 35946205 36426705)) (n (quad 36911049 37399237 37891269 38387145) (quad 38886865 39390429 39897837 40409089))))))) (quadraticTree 8 40924185 518940 3844)) (quadraticTree 9 299240985 1503004 3844))
private theorem ranks122_62 : buildWUTables 122 62 = (base122_62, tail122_62) := by decide +kernel
private theorem start122_62 : tailBase 122 62 = (234484, 20107003, 16570833, 1865496083) := by decide +kernel
private theorem plate122_62 : tailPlate 122 62 = (3844, 312015) := by decide +kernel
def c323_122_62 : Capacity 323 122 62 :=
  ⟨(base122_62, tail122_62),(1010972, 192875583, 79597863, 42946758455),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c325_122_62 : Capacity 325 122 62 :=
  ⟨(base122_62, tail122_62),(1018660, 195370339, 80221893, 43756308699),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c327_122_62 : Capacity 327 122 62 :=
  ⟨(base122_62, tail122_62),(1026348, 197880471, 80845923, 44575868719),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c329_122_62 : Capacity 329 122 62 :=
  ⟨(base122_62, tail122_62),(1034036, 200405979, 81469953, 45405500019),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c338_122_62 : Capacity 338 122 62 :=
  ⟨(base122_62, tail122_62),(1068632, 211961043, 84278088, 49265122035),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c340_122_62 : Capacity 340 122 62 :=
  ⟨(base122_62, tail122_62),(1076320, 214571119, 84902118, 50151244759),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c344_122_62 : Capacity 344 122 62 :=
  ⟨(base122_62, tail122_62),(1091696, 219837399, 86150178, 51954964879),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c345_122_62 : Capacity 345 122 62 :=
  ⟨(base122_62, tail122_62),(1095540, 221163579, 86462193, 52412496979),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c351_122_62 : Capacity 351 122 62 :=
  ⟨(base122_62, tail122_62),(1118604, 229201383, 88334283, 55213738943),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c356_122_62 : Capacity 356 122 62 :=
  ⟨(base122_62, tail122_62),(1137824, 236005263, 89894358, 57622350903),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c358_122_62 : Capacity 358 122 62 :=
  ⟨(base122_62, tail122_62),(1145512, 238753723, 90518388, 58604927275),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c378_122_62 : Capacity 378 122 62 :=
  ⟨(base122_62, tail122_62),(1222392, 267084003, 96758688, 69047191715),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c382_122_62 : Capacity 382 122 62 :=
  ⟨(base122_62, tail122_62),(1237768, 272934571, 98006748, 71273352059),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c384_122_62 : Capacity 384 122 62 :=
  ⟨(base122_62, tail122_62),(1245456, 275882919, 98630778, 72404045439),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c388_122_62 : Capacity 388 122 62 :=
  ⟨(base122_62, tail122_62),(1260832, 281825743, 99878838, 74700966135),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c390_122_62 : Capacity 390 122 62 :=
  ⟨(base122_62, tail122_62),(1268520, 284820219, 100502868, 75867316459),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c400_122_62 : Capacity 400 122 62 :=
  ⟨(base122_62, tail122_62),(1306960, 300023239, 103623018, 81880427999),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c404_122_62 : Capacity 404 122 62 :=
  ⟨(base122_62, tail122_62),(1322336, 306212079, 104871078, 84371455319),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c406_122_62 : Capacity 406 122 62 :=
  ⟨(base122_62, tail122_62),(1330024, 309329563, 105495108, 85635597003),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c407_122_62 : Capacity 407 122 62 :=
  ⟨(base122_62, tail122_62),(1333868, 310894071, 105807123, 86272351759),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c408_122_62 : Capacity 408 122 62 :=
  ⟨(base122_62, tail122_62),(1337712, 312462423, 106119138, 86912239375),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c409_122_62 : Capacity 409 122 62 :=
  ⟨(base122_62, tail122_62),(1341556, 314034619, 106431153, 87555267539),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c410_122_62 : Capacity 410 122 62 :=
  ⟨(base122_62, tail122_62),(1345400, 315610659, 106743168, 88201443939),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c412_122_62 : Capacity 412 122 62 :=
  ⟨(base122_62, tail122_62),(1353088, 318774271, 107367198, 89503272199),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c415_122_62 : Capacity 415 122 62 :=
  ⟨(base122_62, tail122_62),(1364620, 323548519, 108303243, 91479818559),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c416_122_62 : Capacity 416 122 62 :=
  ⟨(base122_62, tail122_62),(1368464, 325147623, 108615258, 92145045823),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c418_122_62 : Capacity 418 122 62 :=
  ⟨(base122_62, tail122_62),(1376152, 328357363, 109239288, 93485114195),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c419_122_62 : Capacity 419 122 62 :=
  ⟨(base122_62, tail122_62),(1379996, 329967999, 109551303, 94159970679),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c420_122_62 : Capacity 420 122 62 :=
  ⟨(base122_62, tail122_62),(1383840, 331582479, 109863318, 94838052279),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c421_122_62 : Capacity 421 122 62 :=
  ⟨(base122_62, tail122_62),(1387684, 333200803, 110175333, 95519366683),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c422_122_62 : Capacity 422 122 62 :=
  ⟨(base122_62, tail122_62),(1391528, 334822971, 110487348, 96203921579),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c423_122_62 : Capacity 423 122 62 :=
  ⟨(base122_62, tail122_62),(1395372, 336448983, 110799363, 96891724655),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c424_122_62 : Capacity 424 122 62 :=
  ⟨(base122_62, tail122_62),(1399216, 338078839, 111111378, 97582783599),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c425_122_62 : Capacity 425 122 62 :=
  ⟨(base122_62, tail122_62),(1403060, 339712539, 111423393, 98277106099),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c429_122_62 : Capacity 429 122 62 :=
  ⟨(base122_62, tail122_62),(1418436, 346285779, 112671453, 101087185419),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c430_122_62 : Capacity 430 122 62 :=
  ⟨(base122_62, tail122_62),(1422280, 347938699, 112983468, 101797941019),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c431_122_62 : Capacity 431 122 62 :=
  ⟨(base122_62, tail122_62),(1426124, 349595463, 113295483, 102512006303),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c432_122_62 : Capacity 432 122 62 :=
  ⟨(base122_62, tail122_62),(1429968, 351256071, 113607498, 103229388959),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c438_122_62 : Capacity 438 122 62 :=
  ⟨(base122_62, tail122_62),(1453032, 361300443, 115479588, 107603780235),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩
def c439_122_62 : Capacity 439 122 62 :=
  ⟨(base122_62, tail122_62),(1456876, 362987959, 115791603, 108344599759),ranks122_62,
    statsWU_of_cached (by decide) start122_62 plate122_62 (by decide +kernel),by decide⟩

private def base133_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4525 9110 13765) (quad 22931 32224 41645 55569)) (n (quad 69676 83974 102757 121783) (quad 141054 164795 188831 213168))) (n (n (quad 241953 271086 300570 334480) (quad 368786 403492 442598 482146)) (n (quad 522140 566505 611355 656694) (quad 706372 756575 807307 862343)))) (n (n (n (quad 917941 974105 1034535 1095561) (quad 1157187 1223038 1289516 1356625)) (n (quad 1427915 1499860 1572464 1649202) (quad 1726620 1804722 1886908 1969796))) (n (n (quad 2053390 2141015 2229361 2318432) (quad 2411478 2505261 2599785 2698225)) (n (quad 2797415 2897359 3001157 3105715) (quad 3211037 3320148 3430026 3540676))))) (n (n (n (n (quad 3655048 3770194 3886118 4005698) (quad 4126056 4247200 4371930 4497445)) (n (quad 4623749 4753573 4884183 5015590) (quad 5150444 5286091 5422535 5562360))) (n (n (quad 5702976 5844397 5989123 6134647) (quad 6280973 6430538 6580897 6732066)) (n (quad 6886397 7041529 7197468 7356503) (quad 7516335 7676982 7840648 8005118)))) (n (n (n (quad 8170400 8338635 8507670 8677525) (quad 8850256 9023794 9198149 9375314)) (n (quad 9553282 9732075 9913601 10095937) (quad 10279095 10464920 10651551 10839012))) (n (n (quad 11029063 11219927 11411618 11605833) (quad 11800857 11996716 12195022 12394144)) (n (quad 12594098 12796433 12999580 13203567) (quad 13409858 13616968 13824915 14035100)))))) (n (n (n (n (n (quad 14246100 14457945 14671951 14886779) (quad 15102449 15320214 15538797 15758230)) (n (quad 15979681 16201957 16425080 16650155) (quad 16876051 17102802 17331428 17560882))) (n (n (quad 17791188 18023303 18256242 18490041) (quad 18725572 18961934 19199153 19438038)) (n (quad 19677750 19918327 20160493 20403493) (quad 20647355 20892740 21138955 21386040)))) (n (n (n (quad 21634571 21883939 22134174 22385789) (quad 22638237 22891560 23146186 23401652)) (n (quad 23657990 23915565 24173976 24433267) (quad 24693718 24955012 25217183 25480448))) (n (n (quad 25744552 26009541 26275547 26542399) (quad 26810133 27078818 27348345 27618762)) (n (quad 27890053 28162193 28435220 28709055) (quad 28983736 29259239 29535547 29812636))))) (n (n (n (n (quad 30090545 30369194 30648622 30928806) (quad 31209728 31491365 31773757 32056823)) (n (quad 32340603 32625075 32910220 33196016) (quad 33482504 33769602 34057351 34345730))) (n (n (quad 34634719 34924298 35214447 35505147) (quad 35796379 36088124 36380364 36673081)) (n (quad 36966257 37259875 37553918 37848369) (quad 38143212 38438431 38734010 39029934)))) (n (n (n (quad 39326188 39622757 39919627 40216784) (quad 40514214 40811904 41109841 41408012)) (n (quad 41706405 42005008 42303809 42602797) (quad 42901961 43201290 43500774 43800403))) (n (n (quad 44100167 44400057 44700064 45000179) (quad 45300394 45600701 45901092 46201560)) (n (quad 46502098 46802699 47103357 47404066) (quad 47704820 48005614 48306443 48607302))))))) (n (n (n (n (n (n (quad 48908187 49209094 49510019 49810959) (quad 50111911 50412872 50713840 51014813)) (n (quad 51315789 51616767 51917746 52218725) (quad 52519704 52820683 53121662 53422641))) (quadraticTree 4 53723620 300979 0)) (quadraticTree 5 58539284 300979 0)) (quadraticTree 6 68170612 300979 0)) (quadraticTree 7 87433268 300979 0))) (quadraticTree 9 125958580 300979 0))
private def tail133_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255254))))) (n (n (n (n (quad 271213 287906 305355 323580) (quad 342604 362446 383130 404675)) (n (quad 427105 450439 474702 499912) (quad 526095 553269 581460 610686))) (n (n (quad 640974 672341 704815 738413) (quad 773163 809082 846198 884528)) (n (quad 924100 964931 1007049 1050471) (quad 1095225 1141328 1188808 1237682)))) (n (n (n (quad 1287978 1339713 1392915 1447601) (quad 1503799 1561526 1620810 1681668)) (n (quad 1744128 1808207 1873933 1941323) (quad 2010405 2081196 2153724 2228006))) (n (n (quad 2304070 2381933 2461623 2543157) (quad 2626563 2711858 2799070 2888216)) (n (quad 2979324 3072411 3167505 3264623) (quad 3363793 3465032 3568368 3673818)))))) (n (n (n (n (n (quad 3781410 3891161 4003099 4117241) (quad 4233615 4352238 4473138 4596332)) (n (quad 4721848 4849703 4979925 5112531) (quad 5247549 5384996 5524900 5667278))) (n (n (quad 5812158 5959557 6109503 6262013) (quad 6417115 6574826 6735174 6898176)) (n (quad 7063860 7232243 7403353 7577207) (quad 7753833 7933248 8115480 8300546)))) (n (n (n (quad 8488474 8679281 8872995 9069633) (quad 9269223 9471782 9677338 9885908)) (n (quad 10097520 10312191 10529949 10750811) (quad 10974805 11201948 11432268 11665782))) (n (n (quad 11902518 12142493 12385735 12632261) (quad 12882099 13135266 13391790 13651688)) (n (quad 13914988 14181707 14451873 14725503) (quad 15002624 15283254 15567419 15855137))))) (n (n (n (n (quad 16146434 16441328 16739844 17042001) (quad 17347823 17657329 17970543 18287484)) (n (quad 18608175 18932636 19260889 19592954) (quad 19928853 20268606 20612234 20959758))) (n (n (quad 21311198 21666574 22025906 22389213) (quad 22756514 23127828 23503173 23882567)) (n (quad 24266028 24653573 25045219 25440983) (quad 25840881 26244929 26653143 27065538)))) (n (n (n (quad 27482129 27902931 28327958 28757224) (quad 29190743 29628528 30070592 30516948)) (n (quad 30967608 31422584 31881888 32345531) (quad 32813524 33285878 33762603 34243709))) (n (n (quad 34729206 35219103 35713409 36212133) (quad 36715283 37222867 37734893 38251368)) (n (quad 38772299 39297693 39827556 40361894) (quad 40900713 41444018 41991814 42544106))))))) (n (n (n (n (n (n (quad 43100898 43662194 44227998 44798313) (quad 45373142 45952488 46536353 47124739)) (n (quad 47717648 48315081 48917039 49523523) (quad 50134533 50750069 51370131 51994719))) (quadraticTree 4 52623833 633640 4526)) (quadraticTree 5 63305193 706056 4526)) (quadraticTree 6 88143881 850888 4526)) (quadraticTree 7 151725129 1140552 4526))) (quadraticTree 9 334503113 1719880 4526))
private theorem ranks133_61 : buildWUTables 133 61 = (base133_61, tail133_61) := by decide +kernel
private theorem start133_61 : tailBase 133 61 = (300979, 28142668, 23095186, 2847410698) := by decide +kernel
private theorem plate133_61 : tailPlate 133 61 = (4526, 399311) := by decide +kernel
def c486_133_61 : Capacity 486 133 61 :=
  ⟨(base133_61, tail133_61),(1903183, 524024806, 164451280, 173054615264),ranks133_61,
    statsWU_of_cached (by decide) start133_61 plate133_61 (by decide +kernel),by decide⟩

private def base108_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3023 6098 9226) (quad 15372 21620 27971 37332)) (n (quad 46842 56502 69161 82013) (quad 95059 111090 127355 143855))) (n (n (quad 163323 183063 203076 226037) (quad 249305 272881 299382 326222)) (n (quad 353402 383481 413928 444744) (quad 478430 512510 546985 584298)))) (n (n (n (quad 622028 660176 701127 742515) (quad 784341 828932 873977 919477)) (n (quad 967701 1016393 1065554 1117395) (quad 1169715 1222515 1277948 1333868))) (n (n (quad 1390276 1449267 1508750 1568726) (quad 1631232 1694232 1757727 1823697)) (n (quad 1890161 1957122 2026501 2096375) (quad 2166746 2239480 2312708 2386435))))) (n (n (n (n (quad 2462468 2538996 2616023 2695301) (quad 2775073 2855346 2937813 3020775)) (n (quad 3104238 3189840 3275936 3362535) (quad 3451216 3540392 3630071 3721777))) (n (n (quad 3813977 3906682 4001357 4096527) (quad 4192202 4289792 4387876 4486467)) (n (quad 4586916 4687860 4789311 4892565) (quad 4996313 5100570 5206573 5313071)))) (n (n (n (quad 5420078 5528776 5637968 5747671) (quad 5859008 5970840 6083183 6197105)) (n (quad 6311521 6426450 6542901 6659847) (quad 6777306 6896232 7015652 7135587))) (n (n (quad 7256932 7378772 7501127 7624837) (quad 7749041 7873762 7999781 8126295)) (n (quad 8253326 8381600 8510368 8639655) (quad 8770128 8901096 9032583 9165201)))))) (n (n (n (n (n (quad 9298313 9431946 9566653 9701855) (quad 9837578 9974320 10111556 10249315)) (n (quad 10388036 10527252 10666991 10807637) (quad 10948777 11090442 11232957 11375967))) (n (n (quad 11519502 11663832 11808656 11954007) (quad 12100096 12246680 12393791 12541585)) (n (quad 12689873 12838690 12988133 13138071) (quad 13288538 13439576 13591108 13743171)))) (n (n (n (quad 13895748 14048820 14202423 14356485) (quad 14511042 14666076 14821569 14977504)) (n (quad 15133864 15290632 15447792 15605328) (quad 15763224 15921465 16080036 16238922))) (n (n (quad 16398109 16557583 16717330 16877337) (quad 17037591 17198079 17358789 17519709)) (n (quad 17680827 17842132 18003613 18165259) (quad 18327060 18489006 18651087 18813294))))) (n (n (n (n (quad 18975618 19138050 19300582 19463206) (quad 19625914 19788699 19951554 20114472)) (n (quad 20277447 20440473 20603544 20766655) (quad 20929801 21092977 21256179 21419403))) (n (n (quad 21582645 21745902 21909171 22072449) (quad 22235734 22399024 22562317 22725612)) (n (quad 22888908 23052204 23215500 23378796) (quad 23542092 23705388 23868684 24031980)))) (quadraticTree 5 24195276 163296 0)))) (quadraticTree 8 29420748 163296 0)) (quadraticTree 9 71224524 163296 0))
private def tail108_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185729 198315) (quad 211524 225374 239884 255071))))) (n (n (n (n (quad 270955 287553 304884 322966) (quad 341818 361457 381903 403173)) (n (quad 425286 448260 472114 496865) (quad 522533 549135 576690 605216))) (n (n (quad 634732 665255 696805 729399) (quad 763056 797794 833632 870587)) (n (quad 908679 947925 988344 1029954) (quad 1072774 1116821 1162115 1208673)))) (n (n (n (quad 1256514 1305656 1356118 1407917) (quad 1461073 1515603 1571526 1628860)) (n (quad 1687624 1747835 1809513 1872675) (quad 1937340 2003526 2071252 2140535))) (n (n (quad 2211395 2283849 2357916 2433614) (quad 2510962 2589977 2670679 2753085)) (n (quad 2837214 2923084 3010714 3100121) (quad 3191325 3284343 3379194 3475896)))))) (n (n (n (n (n (quad 3574468 3674927 3777293 3881583) (quad 3987816 4096010 4206184 4318355)) (n (quad 4432543 4548765 4667040 4787386) (quad 4909822 5034365 5161035 5289849))) (n (n (quad 5420826 5553984 5689342 5826917) (quad 5966729 6108795 6253134 6399764)) (n (quad 6548704 6699971 6853585 7009563) (quad 7167924 7328686 7491868 7657487)))) (n (n (n (quad 7825563 7996113 8169156 8344710) (quad 8522793 8703423 8886618 9072395)) (n (quad 9260771 9451763 9645387 9841659) (quad 10040595 10242210 10446519 10653537))) (n (n (quad 10863278 11075756 11290985 11508978) (quad 11729748 11953308 12179670 12408846)) (n (quad 12640848 12875687 13113374 13353920) (quad 13597335 13843629 14092812 14344893))))) (n (n (n (n (quad 14599881 14857785 15118613 15382373) (quad 15649073 15918720 16191321 16466883)) (n (quad 16745412 17026914 17311395 17598860) (quad 17889314 18182762 18479208 18778656))) (n (n (quad 19081110 19386573 19695048 20006538) (quad 20321045 20638571 20959118 21282687)) (n (quad 21609279 21938895 22271535 22607199) (quad 22945887 23287599 23632335 23980095)))) (quadraticTree 5 24330879 353808 3024)))) (quadraticTree 8 37152639 450576 3024)) (quadraticTree 9 251203455 1224720 3024))
private theorem ranks108_53 : buildWUTables 108 53 = (base108_53, tail108_53) := by decide +kernel
private theorem start108_53 : tailBase 108 53 = (163296, 12383028, 10204038, 1016300124) := by decide +kernel
private theorem plate108_53 : tailPlate 108 53 = (3024, 217197) := by decide +kernel
def c259_108_53 : Capacity 259 108 53 :=
  ⟨(base108_53, tail108_53),(622944, 96728436, 43217982, 17378619804),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c260_108_53 : Capacity 260 108 53 :=
  ⟨(base108_53, tail108_53),(625968, 97514676, 43435179, 17583042204),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c261_108_53 : Capacity 261 108 53 :=
  ⟨(base108_53, tail108_53),(628992, 98303940, 43652376, 17789040108),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c272_108_53 : Capacity 272 108 53 :=
  ⟨(base108_53, tail108_53),(662256, 107185428, 46041543, 20160730044),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c273_108_53 : Capacity 273 108 53 :=
  ⟨(base108_53, tail108_53),(665280, 108010980, 46258740, 20386105740),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c280_108_53 : Capacity 280 108 53 :=
  ⟨(base108_53, tail108_53),(686448, 113874516, 47779119, 22010389884),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c282_108_53 : Capacity 282 108 53 :=
  ⟨(base108_53, tail108_53),(692496, 115577028, 48213513, 22489648524),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c291_108_53 : Capacity 291 108 53 :=
  ⟨(base108_53, tail108_53),(719712, 123388020, 50168286, 24731584668),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c293_108_53 : Capacity 293 108 53 :=
  ⟨(base108_53, tail108_53),(725760, 125157060, 50602680, 25249030380),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c294_108_53 : Capacity 294 108 53 :=
  ⟨(base108_53, tail108_53),(728784, 126046116, 50819877, 25510412844),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c296_108_53 : Capacity 296 108 53 :=
  ⟨(base108_53, tail108_53),(734832, 127833300, 51254271, 26038527228),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c297_108_53 : Capacity 297 108 53 :=
  ⟨(base108_53, tail108_53),(737856, 128731428, 51471468, 26305271244),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c299_108_53 : Capacity 299 108 53 :=
  ⟨(base108_53, tail108_53),(743904, 130536756, 51905862, 26844163164),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c303_108_53 : Capacity 303 108 53 :=
  ⟨(base108_53, tail108_53),(756000, 134183700, 52774650, 27943731900),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c305_108_53 : Capacity 305 108 53 :=
  ⟨(base108_53, tail108_53),(762048, 136025316, 53209044, 28504505484),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c315_108_53 : Capacity 315 108 53 :=
  ⟨(base108_53, tail108_53),(792288, 145414836, 55381014, 31420200924),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c320_108_53 : Capacity 320 108 53 :=
  ⟨(base108_53, tail108_53),(807408, 150222996, 56466999, 32949226044),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c324_108_53 : Capacity 324 108 53 :=
  ⟨(base108_53, tail108_53),(819504, 154123956, 57335787, 34207300764),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c325_108_53 : Capacity 325 108 53 :=
  ⟨(base108_53, tail108_53),(822528, 155106756, 57552984, 34526710764),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c329_108_53 : Capacity 329 108 53 :=
  ⟨(base108_53, tail108_53),(834624, 159068196, 58421772, 35824097484),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c331_108_53 : Capacity 331 108 53 :=
  ⟨(base108_53, tail108_53),(840672, 161067060, 58856166, 36484723548),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c340_108_53 : Capacity 340 108 53 :=
  ⟨(base108_53, tail108_53),(867888, 170211636, 60810939, 39557482524),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c347_108_53 : Capacity 347 108 53 :=
  ⟨(base108_53, tail108_53),(889056, 177493428, 62331318, 42062503644),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c349_108_53 : Capacity 349 108 53 :=
  ⟨(base108_53, tail108_53),(895104, 179601156, 62765712, 42797048364),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c357_108_53 : Capacity 357 108 53 :=
  ⟨(base108_53, tail108_53),(919296, 188153028, 64503288, 45820262124),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c358_108_53 : Capacity 358 108 53 :=
  ⟨(base108_53, tail108_53),(922320, 189235620, 64720485, 46207830060),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c360_108_53 : Capacity 360 108 53 :=
  ⟨(base108_53, tail108_53),(928368, 191409876, 65154879, 46989476604),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c361_108_53 : Capacity 361 108 53 :=
  ⟨(base108_53, tail108_53),(931392, 192501540, 65372076, 47383567308),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c362_108_53 : Capacity 362 108 53 :=
  ⟨(base108_53, tail108_53),(934416, 193596228, 65589273, 47779844364),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c363_108_53 : Capacity 363 108 53 :=
  ⟨(base108_53, tail108_53),(937440, 194693940, 65806470, 48178313820),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c364_108_53 : Capacity 364 108 53 :=
  ⟨(base108_53, tail108_53),(940464, 195794676, 66023667, 48578981724),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c368_108_53 : Capacity 368 108 53 :=
  ⟨(base108_53, tail108_53),(952560, 200227860, 66892455, 50203758780),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c371_108_53 : Capacity 371 108 53 :=
  ⟨(base108_53, tail108_53),(961632, 203584500, 67544046, 51445721628),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c374_108_53 : Capacity 374 108 53 :=
  ⟨(base108_53, tail108_53),(970704, 206968356, 68195637, 52707905964),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c392_108_53 : Capacity 392 108 53 :=
  ⟨(base108_53, tail108_53),(1025136, 227843028, 72105183, 60714807804),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c395_108_53 : Capacity 395 108 53 :=
  ⟨(base108_53, tail108_53),(1034208, 231417396, 72756774, 62123114844),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c404_108_53 : Capacity 404 108 53 :=
  ⟨(base108_53, tail108_53),(1061424, 242303796, 74711547, 66477856284),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c425_108_53 : Capacity 425 108 53 :=
  ⟨(base108_53, tail108_53),(1124928, 268657956, 79272684, 77417161164),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c428_108_53 : Capacity 428 108 53 :=
  ⟨(base108_53, tail108_53),(1134000, 272531700, 79924275, 79071255900),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c433_108_53 : Capacity 433 108 53 :=
  ⟨(base108_53, tail108_53),(1149120, 279048420, 81010260, 81879992460),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c437_108_53 : Capacity 437 108 53 :=
  ⟨(base108_53, tail108_53),(1161216, 284316228, 81879048, 84174137964),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩
def c439_108_53 : Capacity 439 108 53 :=
  ⟨(base108_53, tail108_53),(1167264, 286968276, 82313442, 85337062524),ranks108_53,
    statsWU_of_cached (by decide) start108_53 plate108_53 (by decide +kernel),by decide⟩

private def base108_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3024 6101 9230) (quad 15379 21631 27984 37350)) (n (quad 46866 56529 69195 82055) (quad 95105 111145 127420 143925))) (n (n (quad 163404 183156 203175 226149) (quad 249431 273014 299530 326386)) (n (quad 353574 383670 414135 444960) (quad 478665 512765 547250 584584)))) (n (n (n (quad 622336 660495 701469 742881) (quad 784719 829335 874406 919919)) (n (quad 968170 1016890 1066065 1117935) (quad 1170285 1223100 1278564 1334516))) (n (n (quad 1390940 1449964 1509481 1569474) (quad 1632015 1695051 1758564 1824570)) (n (quad 1891071 1958049 2027465 2097376) (quad 2167764 2240535 2313801 2387544))))) (n (n (n (n (quad 2463615 2540181 2617224 2696540) (quad 2776351 2856639 2939145 3022146)) (n (quad 3105624 3191265 3277401 3364014) (quad 3452735 3541951 3631644 3723390))) (n (n (quad 3815631 3908349 4003065 4098276) (quad 4193964 4291595 4389721 4488324)) (n (quad 4588815 4689801 4791264 4894560) (quad 4998351 5102619 5208665 5315206)))) (n (n (n (quad 5422224 5530965 5640201 5749914) (quad 5861295 5973171 6085524 6199490)) (n (quad 6313951 6428889 6545385 6662376) (quad 6779844 6898815 7018281 7138224))) (n (n (quad 7259615 7381501 7503864 7627620) (quad 7751871 7876599 8002665 8129226)) (n (quad 8256264 8384585 8513401 8642694) (quad 8773215 8904231 9035724 9168390)))))) (n (n (n (n (n (quad 9301551 9435189 9569945 9705196) (quad 9840924 9977715 10115001 10252764)) (n (quad 10391535 10530801 10670544 10811240) (quad 10952431 11094099 11236665 11379726))) (n (n (quad 11523264 11667645 11812521 11957874) (quad 12104015 12250651 12397764 12545610)) (n (quad 12693951 12842769 12992265 13142256) (quad 13292724 13443815 13595401 13747464)))) (n (n (n (quad 13900095 14053221 14206824 14360940) (quad 14515551 14670639 14826186 14982175)) (n (quad 15138589 15295411 15452625 15610215) (quad 15768165 15926460 16085085 16244025))) (n (n (quad 16403266 16562794 16722595 16882656) (quad 17042964 17203506 17364270 17525244)) (n (quad 17686416 17847775 18009310 18171010) (quad 18332865 18494865 18657000 18819261))))) (n (n (n (n (quad 18981639 19144125 19306711 19469389) (quad 19632151 19794990 19957899 20120871)) (n (quad 20283900 20446980 20610105 20773270) (quad 20936470 21099700 21262956 21426234))) (n (n (quad 21589530 21752841 21916164 22079496) (quad 22242835 22406179 22569526 22732875)) (n (quad 22896225 23059575 23222925 23386275) (quad 23549625 23712975 23876325 24039675)))) (quadraticTree 5 24203025 163350 0)))) (quadraticTree 8 29430225 163350 0)) (quadraticTree 9 71247825 163350 0))
private def tail108_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173751 185735 198324) (quad 211536 225390 239904 255096))))) (n (n (n (n (quad 270985 287589 304926 323015) (quad 341874 361521 381975 403254)) (n (quad 425376 448360 472224 496986) (quad 522665 549279 576846 605385))) (n (n (quad 634914 665451 697015 729624) (quad 763296 798050 833904 870876)) (n (quad 908985 948249 988686 1030315) (quad 1073154 1117221 1162535 1209114)))) (n (n (n (quad 1256976 1306140 1356624 1408446) (quad 1461625 1516179 1572126 1629485)) (n (quad 1688274 1748511 1810215 1873404) (quad 1938096 2004310 2072064 2141376))) (n (n (quad 2212265 2284749 2358846 2434575) (quad 2511954 2591001 2671735 2754174)) (n (quad 2838336 2924240 3011904 3101346) (quad 3192585 3285639 3380526 3477265)))))) (n (n (n (n (n (quad 3575874 3676371 3778775 3883104) (quad 3989376 4097610 4207824 4320036)) (n (quad 4434265 4550529 4668846 4789235) (quad 4911714 5036301 5163015 5291874))) (n (n (quad 5422896 5556100 5691504 5829126) (quad 5968985 6111099 6255486 6402165)) (n (quad 6551154 6702471 6856135 7012164) (quad 7170576 7331390 7494624 7660296)))) (n (n (n (quad 7828425 7999029 8172126 8347735) (quad 8525874 8706561 8889814 9075650)) (n (quad 9264086 9455139 9648825 9845160) (quad 10044160 10245840 10450215 10657300))) (n (n (quad 10867109 11079656 11294955 11513019) (quad 11733861 11957494 12183930 12413181)) (n (quad 12645259 12880175 13117940 13358565) (quad 13602060 13848435 14097700 14349864))))) (n (n (n (n (quad 14604936 14862925 15123839 15387686) (quad 15654474 15924210 16196901 16472554)) (n (quad 16751175 17032770 17317345 17604905) (quad 17895455 18189000 18485544 18785091))) (n (n (quad 19087645 19393209 19701786 20013379) (quad 20327990 20645621 20966274 21289950)) (n (quad 21616650 21946375 22279125 22614900) (quad 22953700 23295525 23640375 23988250)))) (quadraticTree 5 24339150 353925 3025)))) (quadraticTree 8 37165150 450725 3025)) (quadraticTree 9 251286750 1225125 3025))
private theorem ranks108_57 : buildWUTables 108 57 = (base108_57, tail108_57) := by decide +kernel
private theorem start108_57 : tailBase 108 57 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plate108_57 : tailPlate 108 57 = (3025, 217305) := by decide +kernel
def c328_108_57 : Capacity 328 108 57 :=
  ⟨(base108_57, tail108_57),(831875, 158125825, 58234275, 35508542025),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c330_108_57 : Capacity 330 108 57 :=
  ⟨(base108_57, tail108_57),(837925, 160119300, 58668885, 36165393550),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c331_108_57 : Capacity 331 108 57 :=
  ⟨(base108_57, tail108_57),(840950, 161120575, 58886190, 36496815575),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c340_108_57 : Capacity 340 108 57 :=
  ⟨(base108_57, tail108_57),(868175, 170268175, 60841935, 39570590675),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c341_108_57 : Capacity 341 108 57 :=
  ⟨(base108_57, tail108_57),(871200, 171299700, 61059240, 39922340700),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c345_108_57 : Capacity 345 108 57 :=
  ⟨(base108_57, tail108_57),(883300, 175456050, 61928460, 41350062050),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c347_108_57 : Capacity 347 108 57 :=
  ⟨(base108_57, tail108_57),(889350, 177552375, 62363070, 42076440175),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c352_108_57 : Capacity 352 108 57 :=
  ⟨(base108_57, tail108_57),(904475, 182846125, 63449595, 43929282925),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c353_108_57 : Capacity 353 108 57 :=
  ⟨(base108_57, tail108_57),(907500, 183913950, 63666900, 44306225150),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c354_108_57 : Capacity 354 108 57 :=
  ⟨(base108_57, tail108_57),(910525, 184984800, 63884205, 44685306050),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c355_108_57 : Capacity 355 108 57 :=
  ⟨(base108_57, tail108_57),(913550, 186058675, 64101510, 45066531675),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c357_108_57 : Capacity 357 108 57 :=
  ⟨(base108_57, tail108_57),(919600, 188215500, 64536120, 45835441300),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c362_108_57 : Capacity 362 108 57 :=
  ⟨(base108_57, tail108_57),(934725, 193660500, 65622645, 47795671550),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c364_108_57 : Capacity 364 108 57 :=
  ⟨(base108_57, tail108_57),(940775, 195859675, 66057255, 48595073175),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c418_108_57 : Capacity 418 108 57 :=
  ⟨(base108_57, tail108_57),(1104125, 259811200, 77791725, 73671775650),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c420_108_57 : Capacity 420 108 57 :=
  ⟨(base108_57, tail108_57),(1110175, 262349175, 78226335, 74736457675),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c422_108_57 : Capacity 422 108 57 :=
  ⟨(base108_57, tail108_57),(1116225, 264899250, 78660945, 75811315800),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c423_108_57 : Capacity 423 108 57 :=
  ⟨(base108_57, tail108_57),(1119250, 266178825, 78878250, 76352576025),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩
def c436_108_57 : Capacity 436 108 57 :=
  ⟨(base108_57, tail108_57),(1158575, 283088575, 81703215, 83624319075),ranks108_57,
    statsWU_of_cached (by decide) start108_57 plate108_57 (by decide +kernel),by decide⟩

private def base105_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2861 5773 8736) (quad 14556 20475 26493 35361)) (n (quad 44373 53529 65525 77707) (quad 90075 105270 120690 136335))) (n (n (quad 154791 173508 192486 214256) (quad 236320 258678 283806 309258)) (n (quad 335034 363555 392427 421650) (quad 453590 485905 518595 553971)))) (n (n (n (quad 589743 625911 664731 703965) (quad 743613 785876 828568 871689)) (n (quad 917385 963522 1010100 1059210) (quad 1108770 1158780 1211276 1264228))) (n (n (quad 1317636 1373481 1429785 1486548) (quad 1545696 1605303 1665370 1727768)) (n (quad 1790625 1853942 1919537 1985590) (quad 2052104 2120842 2190038 2259695))))) (n (n (n (n (quad 2331523 2403808 2476555 2551419) (quad 2626740 2702523 2780370 2858673)) (n (quad 2937439 3018215 3099447 3181142) (quad 3264794 3348901 3433472 3519946))) (n (n (quad 3606875 3694268 3783511 3873208) (quad 3963370 4055328 4147740 4240617)) (n (quad 4335237 4430310 4525849 4623077) (quad 4720758 4818905 4918688 5018923)))) (n (n (n (quad 5119625 5221909 5324645 5427848) (quad 5532580 5637763 5743414 5850540)) (n (quad 5958117 6066162 6175629 6285546) (quad 6395932 6507686 6619890 6732563))) (n (n (quad 6846551 6960988 7075895 7192063) (quad 7308680 7425767 7544062 7662805)) (n (quad 7782019 7902387 8023203 8144490) (quad 8266878 8389713 8513020 8637374)))))) (n (n (n (n (n (quad 8762175 8887448 9013715 9140428) (quad 9267614 9395740 9524312 9653357)) (n (quad 9783289 9913666 10044517 10176201) (quad 10308330 10440933 10574316 10708143))) (n (n (quad 10842445 10977473 11112945 11248892) (quad 11385512 11522575 11660114 11798272)) (n (quad 11936873 12075950 12215593 12355678) (quad 12496240 12637314 12778830 12920823)))) (n (n (n (quad 13063275 13206169 13349488 13493215) (quad 13637334 13781829 13926684 14071884)) (n (quad 14217414 14363259 14509405 14655838) (quad 14802544 14949510 15096723 15244170))) (n (n (quad 15391839 15539718 15687795 15836059) (quad 15984499 16133104 16281864 16430769)) (n (quad 16579809 16728975 16878258 17027649) (quad 17177140 17326723 17476390 17626134))))) (n (n (n (n (quad 17775948 17925825 18075759 18225744) (quad 18375774 18525844 18675949 18826084)) (n (quad 18976245 19126428 19276629 19426845) (quad 19577073 19727310 19877554 20027803))) (n (n (quad 20178055 20328309 20478564 20628819) (quad 20779074 20929329 21079584 21229839)) (n (quad 21380094 21530349 21680604 21830859) (quad 21981114 22131369 22281624 22431879)))) (quadraticTree 5 22582134 150255 0)))) (quadraticTree 8 27390294 150255 0)) (quadraticTree 9 65855574 150255 0))
private def tail105_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173738 185713 198290) (quad 211486 225320 239809 254971))))) (n (n (n (n (quad 270824 287386 304674 322707) (quad 341502 361077 381450 402639)) (n (quad 424661 447535 471278 495908) (quad 521443 547901 575299 603656))) (n (n (quad 632989 663316 694655 727024) (quad 760440 794922 830487 867153)) (n (quad 904938 943860 983936 1025185) (quad 1067624 1111271 1156144 1202261)))) (n (n (n (quad 1249639 1298297 1348252 1399522) (quad 1452125 1506079 1561401 1618110)) (n (quad 1676223 1735758 1796733 1859166) (quad 1923074 1988476 2055389 2123831))) (n (n (quad 2193820 2265374 2338510 2413247) (quad 2489602 2567593 2647238 2728555)) (n (quad 2811561 2896275 2982714 3070896) (quad 3160839 3252561 3346079 3441412)))))) (n (n (n (n (n (quad 3538577 3637592 3738475 3841244) (quad 3945916 4052510 4161043 4271533)) (n (quad 4383998 4498456 4614924 4733421) (quad 4853964 4976571 5101260 5228049))) (n (n (quad 5356955 5487997 5621192 5756558) (quad 5894113 6033875 6175861 6320090)) (n (quad 6466579 6615346 6766409 6919786) (quad 7075494 7233552 7393977 7556787)))) (n (n (n (quad 7722000 7889633 8059703 8232227) (quad 8407221 8584701 8764683 8947182)) (n (quad 9132213 9319791 9509930 9702644) (quad 9897947 10095852 10296372 10499520))) (n (n (quad 10705308 10913748 11124852 11338631) (quad 11555096 11774258 11996127 12220713)) (n (quad 12448026 12678075 12910869 13146417) (quad 13384727 13625807 13869665 14116308))))) (n (n (n (n (quad 14365743 14617977 14873016 15130866) (quad 15391533 15655022 15921338 16190486)) (n (quad 16462470 16737294 17014962 17295477) (quad 17578842 17865060 18154133 18446063))) (n (n (quad 18740852 19038501 19339011 19642383) (quad 19948617 20257713 20569671 20884491)) (n (quad 21202173 21522717 21846123 22172391) (quad 22501521 22833513 23168367 23506083)))) (quadraticTree 5 23846661 343440 2862)))) (quadraticTree 8 36256293 435024 2862)) (quadraticTree 9 241038117 1167696 2862))
private theorem ranks105_55 : buildWUTables 105 55 = (base105_55, tail105_55) := by decide +kernel
private theorem start105_55 : tailBase 105 55 = (150255, 11074986, 9127872, 883543284) := by decide +kernel
private theorem plate105_55 : tailPlate 105 55 = (2862, 199863) := by decide +kernel
def c363_105_55 : Capacity 363 105 55 :=
  ⟨(base105_55, tail105_55),(891513, 184529358, 60892389, 45615498552),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c366_105_55 : Capacity 366 105 55 :=
  ⟨(base105_55, tail105_55),(900099, 187663248, 61491978, 46759374126),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c368_105_55 : Capacity 368 105 55 :=
  ⟨(base105_55, tail105_55),(905823, 189766818, 61891704, 47532437532),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c371_105_55 : Capacity 371 105 55 :=
  ⟨(base105_55, tail105_55),(914409, 192943638, 62491293, 48707866656),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c372_105_55 : Capacity 372 105 55 :=
  ⟨(base105_55, tail105_55),(917271, 194008302, 62691156, 49103921664),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c373_105_55 : Capacity 373 105 55 :=
  ⟨(base105_55, tail105_55),(920133, 195075828, 62891019, 49502108862),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c375_105_55 : Capacity 375 105 55 :=
  ⟨(base105_55, tail105_55),(925857, 197219466, 63290745, 50304902724),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c376_105_55 : Capacity 376 105 55 :=
  ⟨(base105_55, tail105_55),(928719, 198295578, 63490608, 50709520836),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c377_105_55 : Capacity 377 105 55 :=
  ⟨(base105_55, tail105_55),(931581, 199374552, 63690471, 51116294034),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c378_105_55 : Capacity 378 105 55 :=
  ⟨(base105_55, tail105_55),(934443, 200456388, 63890334, 51525228042),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c379_105_55 : Capacity 379 105 55 :=
  ⟨(base105_55, tail105_55),(937305, 201541086, 64090197, 51936328584),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c381_105_55 : Capacity 381 105 55 :=
  ⟨(base105_55, tail105_55),(943029, 203719068, 64489923, 52765052166),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c382_105_55 : Capacity 382 105 55 :=
  ⟨(base105_55, tail105_55),(945891, 204812352, 64689786, 53182686654),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c387_105_55 : Capacity 387 105 55 :=
  ⟨(base105_55, tail105_55),(960201, 210321702, 65689101, 55303815024),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c391_105_55 : Capacity 391 105 55 :=
  ⟨(base105_55, tail105_55),(971649, 214780698, 66488553, 57040608276),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c407_105_55 : Capacity 407 105 55 :=
  ⟨(base105_55, tail105_55),(1017441, 233074602, 69686361, 64349996004),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩
def c420_105_55 : Capacity 420 105 55 :=
  ⟨(base105_55, tail105_55),(1054647, 248477886, 72284580, 70727476464),ranks105_55,
    statsWU_of_cached (by decide) start105_55 plate105_55 (by decide +kernel),by decide⟩

private def base94_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2303 4652 7046) (quad 11739 16521 21390 28551)) (n (quad 35841 43257 52955 62819) (quad 72845 85140 97635 110325))) (n (n (quad 125268 140442 155841 173474) (quad 191366 209510 229866 250506)) (n (quad 271422 294525 317934 341640) (quad 367505 393695 420200 448833)))) (n (n (n (quad 477807 507111 538509 570261) (quad 602355 636506 671021 705887)) (n (quad 742770 780024 817635 857220) (quad 897180 937500 979748 1022372))) (n (n (quad 1065356 1110220 1155460 1201060) (quad 1248492 1296300 1344468 1394420)) (n (quad 1444748 1495436 1547860 1600660) (quad 1653820 1708668 1763892 1819476))))) (n (n (n (n (quad 1876700 1934300 1992260 2051812) (quad 2111740 2172028 2233860 2296068)) (n (quad 2358636 2422700 2487140 2551940) (quad 2618188 2684812 2751796 2820180))) (n (n (quad 2888940 2958060 3028532 3099380) (quad 3170588 3243100 3315988 3389236)) (n (quad 3463740 3538620 3613860 3690308) (quad 3767132 3844316 3922660 4001380)))) (n (n (n (quad 4080460 4160652 4241220 4322148) (quad 4404140 4486508 4569236 4652980)) (n (quad 4737100 4821580 4907028 4992852) (quad 5079036 5166140 5253620 5341460))) (n (n (quad 5430172 5519260 5608708 5698980) (quad 5789628 5880636 5972420 6064580)) (n (quad 6157100 6250348 6343972 6437956) (quad 6532620 6627660 6723060 6819092)))))) (n (n (n (n (n (quad 6915500 7012268 7109620 7207348) (quad 7305436 7404060 7503060 7602420)) (n (quad 7702268 7802492 7903076 8004100) (quad 8105500 8207260 8309412 8411940))) (n (n (quad 8514828 8618061 8721624 8825502) (quad 8929681 9034147 9138886 9243885)) (n (quad 9349131 9454611 9560313 9666225) (quad 9772335 9878632 9985105 10091743)))) (n (n (n (quad 10198536 10305474 10412547 10519746) (quad 10627062 10734486 10842010 10949626)) (n (quad 11057326 11165103 11272950 11380860) (quad 11488827 11596845 11704908 11813011))) (n (n (quad 11921149 12029317 12137511 12245727) (quad 12353961 12462210 12570471 12678741)) (n (quad 12787018 12895300 13003585 13111872) (quad 13220160 13328448 13436736 13545024))))) (quadraticTree 6 13653312 108288 0))) (quadraticTree 8 20583744 108288 0)) (quadraticTree 9 48305472 108288 0))
private def tail94_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105260 113516) (quad 122244 131460 141180 151420)) (n (quad 162196 173524 185420 197900) (quad 210980 224676 239004 253980))))) (n (n (n (n (quad 269620 285940 302956 320684) (quad 339140 358340 378300 399036)) (n (quad 420564 442900 466060 490060) (quad 514916 540644 567260 594780))) (n (n (quad 623220 652596 682924 714220) (quad 746500 779780 814076 849404)) (n (quad 885780 923220 961740 1001356) (quad 1042084 1083940 1126940 1171100)))) (n (n (n (quad 1216436 1262964 1310700 1359660) (quad 1409860 1461316 1514044 1568060)) (n (quad 1623380 1680020 1737996 1797324) (quad 1858020 1920100 1983580 2048476))) (n (n (quad 2114804 2182580 2251820 2322540) (quad 2394756 2468484 2543740 2620540)) (n (quad 2698900 2778836 2860364 2943500) (quad 3028260 3114660 3202716 3292444)))))) (n (n (n (n (n (quad 3383860 3476980 3571820 3668396) (quad 3766724 3866820 3968700 4072380)) (n (quad 4177876 4285204 4394380 4505420) (quad 4618340 4733156 4849884 4968540))) (n (n (quad 5089140 5211699 5336232 5462754) (quad 5591279 5721821 5854394 5989011)) (n (quad 6125685 6264429 6405255 6548175) (quad 6693201 6840344 6989615 7141025)))) (n (n (n (quad 7294584 7450302 7608189 7768254) (quad 7930506 8094954 8261606 8430470)) (n (quad 8601554 8774865 8950410 9128196) (quad 9308229 9490515 9675060 9861869))) (n (n (quad 10050947 10242299 10435929 10631841) (quad 10830039 11030526 11233305 11438379)) (n (quad 11645750 11855420 12067391 12281664) (quad 12498240 12717120 12938304 13161792))))) (quadraticTree 6 13387584 228096 2304))) (quadraticTree 8 32630592 375552 2304)) (quadraticTree 9 203974464 965376 2304))
private theorem ranks94_52 : buildWUTables 94 52 = (base94_52, tail94_52) := by decide +kernel
private theorem start94_52 : tailBase 94 52 = (108288, 7137984, 5884024, 509413824) := by decide +kernel
private theorem plate94_52 : tailPlate 94 52 = (2304, 144008) := by decide +kernel
def c287_94_52 : Capacity 287 94 52 :=
  ⟨(base94_52, tail94_52),(555264, 92286912, 33821576, 18132113088),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c288_94_52 : Capacity 288 94 52 :=
  ⟨(base94_52, tail94_52),(557568, 92950464, 33965584, 18323216064),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c289_94_52 : Capacity 289 94 52 :=
  ⟨(base94_52, tail94_52),(559872, 93616320, 34109592, 18515648448),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c290_94_52 : Capacity 290 94 52 :=
  ⟨(base94_52, tail94_52),(562176, 94284480, 34253600, 18709414848),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c291_94_52 : Capacity 291 94 52 :=
  ⟨(base94_52, tail94_52),(564480, 94954944, 34397608, 18904519872),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c292_94_52 : Capacity 292 94 52 :=
  ⟨(base94_52, tail94_52),(566784, 95627712, 34541616, 19100968128),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c293_94_52 : Capacity 293 94 52 :=
  ⟨(base94_52, tail94_52),(569088, 96302784, 34685624, 19298764224),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c294_94_52 : Capacity 294 94 52 :=
  ⟨(base94_52, tail94_52),(571392, 96980160, 34829632, 19497912768),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c295_94_52 : Capacity 295 94 52 :=
  ⟨(base94_52, tail94_52),(573696, 97659840, 34973640, 19698418368),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c379_94_52 : Capacity 379 94 52 :=
  ⟨(base94_52, tail94_52),(767232, 162978240, 47070312, 41857161408),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c381_94_52 : Capacity 381 94 52 :=
  ⟨(base94_52, tail94_52),(771840, 164731584, 47358328, 42524309952),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c407_94_52 : Capacity 407 94 52 :=
  ⟨(base94_52, tail94_52),(831744, 188363712, 51102536, 51850554048),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c408_94_52 : Capacity 408 94 52 :=
  ⟨(base94_52, tail94_52),(834048, 189303744, 51246544, 52234087104),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c409_94_52 : Capacity 409 94 52 :=
  ⟨(base94_52, tail94_52),(836352, 190246080, 51390552, 52619502528),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c410_94_52 : Capacity 410 94 52 :=
  ⟨(base94_52, tail94_52),(838656, 191190720, 51534560, 53006804928),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c411_94_52 : Capacity 411 94 52 :=
  ⟨(base94_52, tail94_52),(840960, 192137664, 51678568, 53395998912),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c412_94_52 : Capacity 412 94 52 :=
  ⟨(base94_52, tail94_52),(843264, 193086912, 51822576, 53787089088),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c413_94_52 : Capacity 413 94 52 :=
  ⟨(base94_52, tail94_52),(845568, 194038464, 51966584, 54180080064),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c414_94_52 : Capacity 414 94 52 :=
  ⟨(base94_52, tail94_52),(847872, 194992320, 52110592, 54574976448),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
def c415_94_52 : Capacity 415 94 52 :=
  ⟨(base94_52, tail94_52),(850176, 195948480, 52254600, 54971782848),ranks94_52,
    statsWU_of_cached (by decide) start94_52 plate94_52 (by decide +kernel),by decide⟩
private def base174_87 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 7743 15572 23486) (quad 39139 54961 70950 94671)) (n (quad 118641 142857 174795 207059) (quad 239645 279940 320635 361725))) (n (n (quad 410508 459762 509481 566874) (quad 624806 683270 749386 816106)) (n (quad 883422 958365 1033974 1110240) (quad 1194105 1278695 1364000 1456873)))) (n (n (n (quad 1550527 1644951 1746909 1849701) (quad 1953315 2064426 2176421 2289287)) (n (quad 2409610 2530864 2653035 2782620) (quad 2913180 3044700 3183588 3323492))) (n (n (quad 3464396 3612619 3761896 3912210) (quad 4069791 4228461 4388202 4555155)) (n (quad 4723229 4892405 5068735 5246215) (quad 5424825 5610528 5797407 5985441))))) (n (n (n (n (quad 6180504 6376766 6574205 6778606) (quad 6984226 7191042 7404750 7619694)) (n (quad 7835850 8058825 8283050 8508500) (quad 8740693 8974147 9208836 9450189))) (n (n (quad 9692811 9936675 10187121 10438841) (quad 10691807 10951270 11212009 11473995)) (n (quad 11742390 12012061 12282979 12560218) (quad 12838733 13118495 13404490 13691761)))) (n (n (n (quad 13980279 14274942 14570881 14868067) (quad 15171310 15475829 15781595 16093330)) (n (quad 16406341 16720599 17040738 17362153) (quad 17684815 18013270 18343001 18673979))) (n (n (quad 19010662 19348621 19687827 20032650) (quad 20378749 20726095 21078970 21433121)) (n (quad 21788519 22149358 22511473 22874835) (quad 23243550 23613541 23984779 24361282)))))) (n (n (n (n (n (quad 24739061 25118087 25502290 25887769) (quad 26274495 26666310 27059401 27453739)) (n (quad 27853078 28253693 28655555 29062330) (quad 29470381 29879679 30293802 30709201))) (n (n (quad 31125847 31547230 31969889 32393795) (quad 32822350 33252181 33683259 34118898)) (n (quad 34555813 34993975 35436610 35880521) (quad 36325679 36775222 37226041 37678107)))) (n (n (n (quad 38134470 38592109 39050995 39514090) (quad 39978461 40444079 40913818 41384833)) (n (quad 41857095 42333390 42810961 43289779) (quad 43772542 44256581 44741867 45231010))) (n (n (quad 45721429 46213095 46708530 47205241) (quad 47703199 48204838 48707753 49211915)) (n (quad 49719670 50228701 50738979 51252762) (quad 51767821 52284127 52803850 53324849))))) (n (n (n (n (quad 53847095 54372670 54899521 55427619) (quad 55958958 56491573 57025435 57562450)) (n (quad 58100741 58640279 59182882 59726761) (quad 60271887 60819990 61369369 61919995))) (n (n (quad 62473510 63028301 63584339 64143178) (quad 64703293 65264655 65828730 66394081)) (n (quad 66960679 67529902 68100401 68672147) (quad 69246430 69821989 70398795 70978050)))) (n (n (n (quad 71558581 72140359 72724498 73309913) (quad 73896575 74485510 75075721 75667179)) (n (quad 76260822 76855741 77451907 78050170) (quad 78649709 79250495 79853290 80457361))) (n (n (quad 81062679 81669918 82278433 82888195) (quad 83499790 84112661 84726779 85342642)) (n (quad 85959781 86578167 87198210 87819529) (quad 88442095 89066230 89691641 90318299))))))) (n (n (n (n (n (n (quad 90946438 91575853 92206515 92838570) (quad 93471901 94106479 94742362 95379521)) (n (quad 96017927 96657551 97298365 97940341) (quad 98583451 99227668 99872965 100519315))) (n (n (quad 101166692 101815070 102464423 103114726) (quad 103765954 104418082 105071086 105724942)) (n (quad 106379626 107035115 107691386 108348416) (quad 109006183 109664665 110323840 110983687)))) (n (n (n (quad 111644185 112305313 112967051 113629379) (quad 114292277 114955726 115619707 116284201)) (n (quad 116949190 117614656 118280581 118946948) (quad 119613740 120280940 120948532 121616500))) (n (n (quad 122284828 122953501 123622504 124291822) (quad 124961441 125631347 126301526 126971965)) (n (quad 127642651 128313571 128984713 129656065) (quad 130327615 130999352 131671265 132343343))))) (n (n (n (n (quad 133015576 133687954 134360467 135033106) (quad 135705862 136378726 137051690 137724746)) (n (quad 138397886 139071103 139744390 140417740) (quad 141091147 141764605 142438108 143111651))) (n (n (quad 143785229 144458837 145132471 145806127) (quad 146479801 147153490 147827191 148500901)) (n (quad 149174618 149848340 150522065 151195792) (quad 151869520 152543248 153216976 153890704)))) (quadraticTree 5 154564432 673728 0))) (quadraticTree 7 176123728 673728 0))) (quadraticTree 9 262360912 673728 0))
private def tail174_87 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450775 475150 500500) (quad 526851 554229 582660 612171))) (n (n (quad 642789 674541 707455 741559) (quad 776881 813450 851295 890445)) (n (quad 930930 972779 1016021 1060686) (quad 1106803 1154401 1203510 1254159)))) (n (n (n (quad 1306377 1360194 1415639 1472741) (quad 1531530 1592035 1654285 1718310)) (n (quad 1784139 1851801 1921326 1992743) (quad 2066081 2141370 2218639 2297917))) (n (n (quad 2379234 2462619 2548101 2635710) (quad 2725475 2817425 2911590 3007999)) (n (quad 3106681 3207666 3310983 3416661) (quad 3524730 3635219 3748157 3863574)))))) (n (n (n (n (n (quad 3981499 4101961 4224990 4350615) (quad 4478865 4609770 4743359 4879661)) (n (quad 5018706 5160523 5305141 5452590) (quad 5602899 5756097 5912214 6071279))) (n (n (quad 6233321 6398370 6566455 6737605) (quad 6911850 7089219 7269741 7453446)) (n (quad 7640363 7830521 8023950 8220679) (quad 8420737 8624154 8830959 9041181)))) (n (n (n (quad 9254850 9471995 9692645 9916830) (quad 10144579 10375921 10610886 10849503)) (n (quad 11091801 11337810 11587559 11841077) (quad 12098394 12359539 12624541 12893430))) (n (n (quad 13166235 13442985 13723710 14008439) (quad 14297201 14590026 14886943 15187981)) (n (quad 15493170 15802539 16116117 16433934) (quad 16756019 17082401 17413110 17748175))))) (n (n (n (n (quad 18087625 18431490 18779799 19132581) (quad 19489866 19851683 20218061 20589030)) (n (quad 20964619 21344857 21729774 22119399) (quad 22513761 22912890 23316815 23725565))) (n (n (quad 24139170 24557659 24981061 25409406) (quad 25842723 26281041 26724390 27172799)) (n (quad 27626297 28084914 28548679 29017621) (quad 29491770 29971155 30455805 30945750)))) (n (n (n (quad 31441019 31941641 32447646 32959063) (quad 33475921 33998250 34526079 35059437)) (n (quad 35598354 36142859 36692981 37248750) (quad 37810195 38377345 38950230 39528879))) (n (n (quad 40113321 40703586 41299703 41901701) (quad 42509610 43123459 43743277 44369094)) (n (quad 45000939 45638841 46282830 46932935) (quad 47589185 48251610 48920239 49595101))))))) (n (n (n (n (n (n (quad 50276226 50963643 51657381 52357470) (quad 53063939 53776817 54496134 55221919)) (n (quad 55954201 56693009 57438371 58190315) (quad 58948869 59714060 60485915 61264461))) (n (n (quad 62049724 62841730 63640505 64446074) (quad 65258462 66077694 66903794 67736786)) (n (quad 68576694 69423541 70277350 71138144) (quad 72005945 72880775 73762656 74651609)))) (n (n (n (quad 75547655 76450815 77361109 78278557) (quad 79203179 80134994 81074021 82020279)) (n (quad 82973786 83934560 84902619 85877980) (quad 86860660 87850676 88848044 89852780))) (n (n (quad 90864900 91884419 92911352 93945714) (quad 94987519 96036781 97093514 98157731)) (n (quad 99229445 100308669 101395415 102489695) (quad 103591521 104700904 105817855 106942385))))) (n (n (n (n (quad 108074504 109214222 110361549 111516494) (quad 112679066 113849274 115027126 116212630)) (n (quad 117405794 118606625 119815130 121031316) (quad 122255189 123486755 124726020 125972989))) (n (n (quad 127227667 128490059 129760169 131038001) (quad 132323559 133616846 134917865 136226619)) (n (quad 137543110 138867340 140199311 141539024) (quad 142886480 144241680 145604624 146975312)))) (quadraticTree 5 148353744 1386176 7744))) (quadraticTree 7 196552400 1633984 7744))) (quadraticTree 9 468645584 2625216 7744))
private theorem ranks174_87 : buildWUTables 174 87 = (base174_87, tail174_87) := by decide +kernel
private theorem start174_87 : tailBase 174 87 = (673728, 82587824, 68047804, 10946451824) := by decide +kernel
private theorem plate174_87 : tailPlate 174 87 = (7744, 897028) := by decide +kernel
def c570_174_87 : Capacity 570 174 87 :=
  ⟨(base174_87, tail174_87),(3748096, 1226252720, 424167920, 476768542448),ranks174_87,
    statsWU_of_cached (by decide) start174_87 plate174_87 (by decide +kernel),by decide⟩

end
end Koala7049
