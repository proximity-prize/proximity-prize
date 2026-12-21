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

private def base126_63 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4095 8252 12470) (quad 20779 29209 37758 50391)) (n (quad 63201 76185 93243 110531) (quad 128045 149620 171475 193605))) (n (n (quad 219780 246282 273105 303954) (quad 335174 366758 402346 438346)) (n (quad 474750 515133 555966 597240) (quad 642465 688175 734360 784465)))) (n (n (n (quad 835087 886215 941229 996789) (quad 1052883 1112826 1173341 1234415)) (n (quad 1299298 1364776 1430835 1500660) (quad 1571100 1642140 1716900 1792292))) (n (n (quad 1868300 1947979 2028304 2109258) (quad 2193831 2279061 2364930 2454363)) (n (quad 2544461 2635205 2729455 2824375) (quad 2919945 3018960 3118647 3218985))))) (n (n (n (n (quad 3322704 3427095 3532137 3640496) (quad 3749527 3859209 3972144 4085751)) (n (quad 4200009 4317456 4435575 4554345) (quad 4676240 4798807 4922025 5048304))) (n (n (quad 5175255 5302857 5433456 5564727) (quad 5696649 5831504 5967031 6103209)) (n (quad 6242256 6381975 6522345 6665520) (quad 6809367 6953865 7101104 7249015)))) (n (n (n (quad 7397577 7548816 7700727 7853289) (quad 8008464 8164311 8320809 8479856)) (n (quad 8639575 8799945 8962800 9126327) (quad 9290505 9457104 9624375 9792297))) (n (n (quad 9962576 10133527 10305129 10479024) (quad 10653591 10828809 11006256 11184375)) (n (quad 11363145 11544080 11725687 11907945) (quad 12092304 12277335 12463017 12650736)))))) (n (n (n (n (n (quad 12839127 13028169 13219184 13410871) (quad 13603209 13797456 13992375 14187945)) (n (quad 14385360 14583447 14782185 14982704) (quad 15183895 15385737 15589296 15793527))) (n (n (quad 15998409 16204944 16412151 16620009) (quad 16829456 17039575 17250345 17462640)) (n (quad 17675607 17889225 18104304 18320055) (quad 18536457 18754256 18972727 19191849)))) (n (n (n (quad 19412304 19633431 19855209 20078256) (quad 20301975 20526345 20751920 20978167)) (n (quad 21205065 21433104 21661815 21891177) (quad 22121616 22352727 22584489 22817264))) (n (n (quad 23050711 23284809 23519856 23755575) (quad 23991945 24229200 24467127 24705705)) (n (quad 24945104 25185175 25425897 25667376) (quad 25909527 26152329 26395824 26639991))))) (n (n (n (n (quad 26884809 27130257 27376315 27622963) (quad 27870181 28117950 28366251 28615065)) (n (quad 28864374 29114160 29364405 29615092) (quad 29866204 30117724 30369636 30621924))) (n (n (quad 30874572 31127565 31380888 31634526) (quad 31888465 32142691 32397190 32651949)) (n (quad 32906955 33162195 33417657 33673329) (quad 33929199 34185256 34441489 34697887)))) (n (n (n (quad 34954440 35211138 35467971 35724930) (quad 35982006 36239190 36496474 36753850)) (n (quad 37011310 37268847 37526454 37784124) (quad 38041851 38299629 38557452 38815315))) (n (n (quad 39073213 39331141 39589095 39847071) (quad 40105065 40363074 40621095 40879125)) (n (quad 41137162 41395204 41653249 41911296) (quad 42169344 42427392 42685440 42943488))))))) (quadraticTree 8 43201536 258048 0)) (quadraticTree 9 109261824 258048 0))
private def tail126_63 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287913 305367 323600) (quad 342633 362487 383184 404745)) (n (quad 427191 450544 474825 500055) (quad 526256 553449 581655 610896))) (n (n (quad 641193 672567 705040 738633) (quad 773367 809264 846345 884631)) (n (quad 924144 964905 1006935 1050256) (quad 1094889 1140855 1188176 1236873)))) (n (n (n (quad 1286967 1338480 1391433 1445847) (quad 1501744 1559145 1618071 1678544)) (n (quad 1740585 1804215 1869456 1936329) (quad 2004855 2075056 2146953 2220567))) (n (n (quad 2295920 2373033 2451927 2532624) (quad 2615145 2699511 2785744 2873865)) (n (quad 2963895 3055856 3149769 3245655) (quad 3343536 3443433 3545367 3649360)))))) (n (n (n (n (n (quad 3755433 3863607 3973904 4086345) (quad 4200951 4317744 4436745 4557975)) (n (quad 4681456 4807209 4935255 5065616) (quad 5198313 5333367 5470800 5610633))) (n (n (quad 5752887 5897584 6044745 6194391) (quad 6346544 6501225 6658455 6818256)) (n (quad 6980649 7145655 7313296 7483593) (quad 7656567 7832240 8010633 8191767)))) (n (n (n (quad 8375664 8562345 8751831 8944144) (quad 9139305 9337335 9538256 9742089)) (n (quad 9948855 10158576 10371273 10586967) (quad 10805680 11027433 11252247 11480144))) (n (n (quad 11711145 11945271 12182544 12422985) (quad 12666615 12913456 13163529 13416855)) (n (quad 13673456 13933353 14196567 14463120) (quad 14733033 15006327 15283024 15563145))))) (n (n (n (n (quad 15846711 16133743 16424261 16718285) (quad 17015835 17316930 17621589 17929831)) (n (quad 18241674 18557136 18876235 19198988) (quad 19525412 19855524 20189340 20526876))) (n (n (quad 20868148 21213171 21561960 21914530) (quad 22270895 22631069 22995066 23362899)) (n (quad 23734581 24110125 24489543 24872847) (quad 25260049 25651160 26046191 26445153)))) (n (n (n (quad 26848056 27254910 27665725 28080510) (quad 28499274 28922026 29348774 29779526)) (n (quad 30214290 30653073 31095882 31542724) (quad 31993605 32448531 32907508 33370541))) (n (n (quad 33837635 34308795 34784025 35263329) (quad 35746711 36234174 36725721 37221355)) (n (quad 37721078 38224892 38732799 39244800) (quad 39760896 40281088 40805376 41333760))))))) (quadraticTree 8 41866240 536576 4096)) (quadraticTree 9 312923136 1585152 4096))
private theorem ranks126_63 : buildWUTables 126 63 = (base126_63, tail126_63) := by decide +kernel
private theorem start126_63 : tailBase 126 63 = (258048, 22858752, 18838176, 2190720000) := by decide +kernel
private theorem plate126_63 : tailPlate 126 63 = (4096, 343392) := by decide +kernel
def c322_126_63 : Capacity 322 126 63 :=
  ⟨(base126_63, tail126_63),(1064960, 203607040, 86486400, 45287889920),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c323_126_63 : Capacity 323 126 63 :=
  ⟨(base126_63, tail126_63),(1069056, 204930048, 86829792, 45715221504),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c326_126_63 : Capacity 326 126 63 :=
  ⟨(base126_63, tail126_63),(1081344, 208923648, 87859968, 47013149696),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c327_126_63 : Capacity 327 126 63 :=
  ⟨(base126_63, tail126_63),(1085440, 210263040, 88203360, 47451130880),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c328_126_63 : Capacity 328 126 63 :=
  ⟨(base126_63, tail126_63),(1089536, 211606528, 88546752, 47891794944),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c329_126_63 : Capacity 329 126 63 :=
  ⟨(base126_63, tail126_63),(1093632, 212954112, 88890144, 48335150080),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c330_126_63 : Capacity 330 126 63 :=
  ⟨(base126_63, tail126_63),(1097728, 214305792, 89233536, 48781204480),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c331_126_63 : Capacity 331 126 63 :=
  ⟨(base126_63, tail126_63),(1101824, 215661568, 89576928, 49229966336),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c332_126_63 : Capacity 332 126 63 :=
  ⟨(base126_63, tail126_63),(1105920, 217021440, 89920320, 49681443840),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c333_126_63 : Capacity 333 126 63 :=
  ⟨(base126_63, tail126_63),(1110016, 218385408, 90263712, 50135645184),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c334_126_63 : Capacity 334 126 63 :=
  ⟨(base126_63, tail126_63),(1114112, 219753472, 90607104, 50592578560),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c335_126_63 : Capacity 335 126 63 :=
  ⟨(base126_63, tail126_63),(1118208, 221125632, 90950496, 51052252160),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c336_126_63 : Capacity 336 126 63 :=
  ⟨(base126_63, tail126_63),(1122304, 222501888, 91293888, 51514674176),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c338_126_63 : Capacity 338 126 63 :=
  ⟨(base126_63, tail126_63),(1130496, 225266688, 91980672, 52447796224),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c339_126_63 : Capacity 339 126 63 :=
  ⟨(base126_63, tail126_63),(1134592, 226655232, 92324064, 52918512640),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c340_126_63 : Capacity 340 126 63 :=
  ⟨(base126_63, tail126_63),(1138688, 228047872, 92667456, 53392010240),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c342_126_63 : Capacity 342 126 63 :=
  ⟨(base126_63, tail126_63),(1146880, 230845440, 93354240, 54347381760),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c345_126_63 : Capacity 345 126 63 :=
  ⟨(base126_63, tail126_63),(1159168, 235072512, 94384416, 55801502720),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c346_126_63 : Capacity 346 126 63 :=
  ⟨(base126_63, tail126_63),(1163264, 236489728, 94727808, 56291859456),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c347_126_63 : Capacity 347 126 63 :=
  ⟨(base126_63, tail126_63),(1167360, 237911040, 95071200, 56785054720),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c348_126_63 : Capacity 348 126 63 :=
  ⟨(base126_63, tail126_63),(1171456, 239336448, 95414592, 57281096704),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c350_126_63 : Capacity 350 126 63 :=
  ⟨(base126_63, tail126_63),(1179648, 242199552, 96101376, 58281753600),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c351_126_63 : Capacity 351 126 63 :=
  ⟨(base126_63, tail126_63),(1183744, 243637248, 96444768, 58786384896),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c352_126_63 : Capacity 352 126 63 :=
  ⟨(base126_63, tail126_63),(1187840, 245079040, 96788160, 59293895680),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c353_126_63 : Capacity 353 126 63 :=
  ⟨(base126_63, tail126_63),(1191936, 246524928, 97131552, 59804294144),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c354_126_63 : Capacity 354 126 63 :=
  ⟨(base126_63, tail126_63),(1196032, 247974912, 97474944, 60317588480),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c355_126_63 : Capacity 355 126 63 :=
  ⟨(base126_63, tail126_63),(1200128, 249428992, 97818336, 60833786880),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c356_126_63 : Capacity 356 126 63 :=
  ⟨(base126_63, tail126_63),(1204224, 250887168, 98161728, 61352897536),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c357_126_63 : Capacity 357 126 63 :=
  ⟨(base126_63, tail126_63),(1208320, 252349440, 98505120, 61874928640),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c358_126_63 : Capacity 358 126 63 :=
  ⟨(base126_63, tail126_63),(1212416, 253815808, 98848512, 62399888384),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c359_126_63 : Capacity 359 126 63 :=
  ⟨(base126_63, tail126_63),(1216512, 255286272, 99191904, 62927784960),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c360_126_63 : Capacity 360 126 63 :=
  ⟨(base126_63, tail126_63),(1220608, 256760832, 99535296, 63458626560),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c361_126_63 : Capacity 361 126 63 :=
  ⟨(base126_63, tail126_63),(1224704, 258239488, 99878688, 63992421376),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c362_126_63 : Capacity 362 126 63 :=
  ⟨(base126_63, tail126_63),(1228800, 259722240, 100222080, 64529177600),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c363_126_63 : Capacity 363 126 63 :=
  ⟨(base126_63, tail126_63),(1232896, 261209088, 100565472, 65068903424),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c364_126_63 : Capacity 364 126 63 :=
  ⟨(base126_63, tail126_63),(1236992, 262700032, 100908864, 65611607040),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c365_126_63 : Capacity 365 126 63 :=
  ⟨(base126_63, tail126_63),(1241088, 264195072, 101252256, 66157296640),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c366_126_63 : Capacity 366 126 63 :=
  ⟨(base126_63, tail126_63),(1245184, 265694208, 101595648, 66705980416),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c367_126_63 : Capacity 367 126 63 :=
  ⟨(base126_63, tail126_63),(1249280, 267197440, 101939040, 67257666560),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c368_126_63 : Capacity 368 126 63 :=
  ⟨(base126_63, tail126_63),(1253376, 268704768, 102282432, 67812363264),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c369_126_63 : Capacity 369 126 63 :=
  ⟨(base126_63, tail126_63),(1257472, 270216192, 102625824, 68370078720),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c372_126_63 : Capacity 372 126 63 :=
  ⟨(base126_63, tail126_63),(1269760, 274775040, 103656000, 70061419520),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c373_126_63 : Capacity 373 126 63 :=
  ⟨(base126_63, tail126_63),(1273856, 276302848, 103999392, 70631291904),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c376_126_63 : Capacity 376 126 63 :=
  ⟨(base126_63, tail126_63),(1286144, 280910848, 105029568, 72359300096),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c379_126_63 : Capacity 379 126 63 :=
  ⟨(base126_63, tail126_63),(1298432, 285555712, 106059744, 74115066880),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c380_126_63 : Capacity 380 126 63 :=
  ⟨(base126_63, tail126_63),(1302528, 287112192, 106403136, 74706529280),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c385_126_63 : Capacity 385 126 63 :=
  ⟨(base126_63, tail126_63),(1323008, 294956032, 108120096, 77710760960),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c386_126_63 : Capacity 386 126 63 :=
  ⟨(base126_63, tail126_63),(1327104, 296537088, 108463488, 78321048576),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c388_126_63 : Capacity 388 126 63 :=
  ⟨(base126_63, tail126_63),(1335296, 299711488, 109150272, 79551130624),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c390_126_63 : Capacity 390 126 63 :=
  ⟨(base126_63, tail126_63),(1343488, 302902272, 109837056, 80793943040),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c391_126_63 : Capacity 391 126 63 :=
  ⟨(base126_63, tail126_63),(1347584, 304503808, 110180448, 81420143616),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c392_126_63 : Capacity 392 126 63 :=
  ⟨(base126_63, tail126_63),(1351680, 306109440, 110523840, 82049551360),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c393_126_63 : Capacity 393 126 63 :=
  ⟨(base126_63, tail126_63),(1355776, 307719168, 110867232, 82682174464),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c396_126_63 : Capacity 396 126 63 :=
  ⟨(base126_63, tail126_63),(1368064, 312572928, 111897408, 84599417856),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c397_126_63 : Capacity 397 126 63 :=
  ⟨(base126_63, tail126_63),(1372160, 314199040, 112240800, 85244984320),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c398_126_63 : Capacity 398 126 63 :=
  ⟨(base126_63, tail126_63),(1376256, 315829248, 112584192, 85893807104),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c399_126_63 : Capacity 399 126 63 :=
  ⟨(base126_63, tail126_63),(1380352, 317463552, 112927584, 86545894400),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c400_126_63 : Capacity 400 126 63 :=
  ⟨(base126_63, tail126_63),(1384448, 319101952, 113270976, 87201254400),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c401_126_63 : Capacity 401 126 63 :=
  ⟨(base126_63, tail126_63),(1388544, 320744448, 113614368, 87859895296),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c403_126_63 : Capacity 403 126 63 :=
  ⟨(base126_63, tail126_63),(1396736, 324041728, 114301152, 89187052544),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c404_126_63 : Capacity 404 126 63 :=
  ⟨(base126_63, tail126_63),(1400832, 325696512, 114644544, 89855585280),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c405_126_63 : Capacity 405 126 63 :=
  ⟨(base126_63, tail126_63),(1404928, 327355392, 114987936, 90527431680),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c406_126_63 : Capacity 406 126 63 :=
  ⟨(base126_63, tail126_63),(1409024, 329018368, 115331328, 91202599936),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c407_126_63 : Capacity 407 126 63 :=
  ⟨(base126_63, tail126_63),(1413120, 330685440, 115674720, 91881098240),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c409_126_63 : Capacity 409 126 63 :=
  ⟨(base126_63, tail126_63),(1421312, 334031872, 116361504, 93248117760),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c410_126_63 : Capacity 410 126 63 :=
  ⟨(base126_63, tail126_63),(1425408, 335711232, 116704896, 93936655360),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c411_126_63 : Capacity 411 126 63 :=
  ⟨(base126_63, tail126_63),(1429504, 337394688, 117048288, 94628555776),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c412_126_63 : Capacity 412 126 63 :=
  ⟨(base126_63, tail126_63),(1433600, 339082240, 117391680, 95323827200),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c417_126_63 : Capacity 417 126 63 :=
  ⟨(base126_63, tail126_63),(1454080, 347581440, 119108640, 98851036160),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c418_126_63 : Capacity 418 126 63 :=
  ⟨(base126_63, tail126_63),(1458176, 349293568, 119452032, 99566705664),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c419_126_63 : Capacity 419 126 63 :=
  ⟨(base126_63, tail126_63),(1462272, 351009792, 119795424, 100285803520),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c420_126_63 : Capacity 420 126 63 :=
  ⟨(base126_63, tail126_63),(1466368, 352730112, 120138816, 101008337920),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c421_126_63 : Capacity 421 126 63 :=
  ⟨(base126_63, tail126_63),(1470464, 354454528, 120482208, 101734317056),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c422_126_63 : Capacity 422 126 63 :=
  ⟨(base126_63, tail126_63),(1474560, 356183040, 120825600, 102463749120),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c423_126_63 : Capacity 423 126 63 :=
  ⟨(base126_63, tail126_63),(1478656, 357915648, 121168992, 103196642304),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c425_126_63 : Capacity 425 126 63 :=
  ⟨(base126_63, tail126_63),(1486848, 361393152, 121855776, 104672844800),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c426_126_63 : Capacity 426 126 63 :=
  ⟨(base126_63, tail126_63),(1490944, 363138048, 122199168, 105416170496),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c427_126_63 : Capacity 427 126 63 :=
  ⟨(base126_63, tail126_63),(1495040, 364887040, 122542560, 106162990080),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c429_126_63 : Capacity 429 126 63 :=
  ⟨(base126_63, tail126_63),(1503232, 368397312, 123229344, 107667143680),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c430_126_63 : Capacity 430 126 63 :=
  ⟨(base126_63, tail126_63),(1507328, 370158592, 123572736, 108424494080),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c431_126_63 : Capacity 431 126 63 :=
  ⟨(base126_63, tail126_63),(1511424, 371923968, 123916128, 109185371136),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c432_126_63 : Capacity 432 126 63 :=
  ⟨(base126_63, tail126_63),(1515520, 373693440, 124259520, 109949783040),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c433_126_63 : Capacity 433 126 63 :=
  ⟨(base126_63, tail126_63),(1519616, 375467008, 124602912, 110717737984),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c434_126_63 : Capacity 434 126 63 :=
  ⟨(base126_63, tail126_63),(1523712, 377244672, 124946304, 111489244160),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c435_126_63 : Capacity 435 126 63 :=
  ⟨(base126_63, tail126_63),(1527808, 379026432, 125289696, 112264309760),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c436_126_63 : Capacity 436 126 63 :=
  ⟨(base126_63, tail126_63),(1531904, 380812288, 125633088, 113042942976),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c437_126_63 : Capacity 437 126 63 :=
  ⟨(base126_63, tail126_63),(1536000, 382602240, 125976480, 113825152000),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c438_126_63 : Capacity 438 126 63 :=
  ⟨(base126_63, tail126_63),(1540096, 384396288, 126319872, 114610945024),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c439_126_63 : Capacity 439 126 63 :=
  ⟨(base126_63, tail126_63),(1544192, 386194432, 126663264, 115400330240),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c440_126_63 : Capacity 440 126 63 :=
  ⟨(base126_63, tail126_63),(1548288, 387996672, 127006656, 116193315840),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c441_126_63 : Capacity 441 126 63 :=
  ⟨(base126_63, tail126_63),(1552384, 389803008, 127350048, 116989910016),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c442_126_63 : Capacity 442 126 63 :=
  ⟨(base126_63, tail126_63),(1556480, 391613440, 127693440, 117790120960),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c443_126_63 : Capacity 443 126 63 :=
  ⟨(base126_63, tail126_63),(1560576, 393427968, 128036832, 118593956864),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c444_126_63 : Capacity 444 126 63 :=
  ⟨(base126_63, tail126_63),(1564672, 395246592, 128380224, 119401425920),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c445_126_63 : Capacity 445 126 63 :=
  ⟨(base126_63, tail126_63),(1568768, 397069312, 128723616, 120212536320),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩
def c446_126_63 : Capacity 446 126 63 :=
  ⟨(base126_63, tail126_63),(1572864, 398896128, 129067008, 121027296256),ranks126_63,
    statsWU_of_cached (by decide) start126_63 plate126_63 (by decide +kernel),by decide⟩

private def base135_66 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4689 9443 14264) (quad 23768 33401 43164 57602)) (n (quad 72230 87048 106530 126260) (quad 146237 170864 195794 221025))) (n (n (quad 250889 281108 311679 346863) (quad 382451 418439 459017 500045)) (n (quad 541518 587555 634085 681102) (quad 732654 784739 837350 894464)))) (n (n (n (quad 952148 1010394 1073108 1136426) (quad 1200339 1268682 1337660 1407263)) (n (quad 1481255 1555910 1631217 1710869) (quad 1791209 1872225 1957539 2043563))) (n (n (quad 2130284 2221253 2312951 2405364) (quad 2501972 2599325 2697408 2799630)) (n (quad 2902610 3006332 3114134 3222704) (quad 3332025 3445364 3559478 3674349))))) (n (n (n (n (quad 3793173 3912776 4033139 4157387) (quad 4282416 4408206 4537813 4668201)) (n (quad 4799352 4934249 5069929 5206371) (quad 5346491 5487393 5629059 5774332))) (n (n (quad 5920389 6067209 6217568 6368710) (quad 6520617 6675992 6832152 6989076)) (n (quad 7149400 7310508 7472382 7637585) (quad 7803574 7970328 8140343 8311143)))) (n (n (n (quad 8482710 8657467 8833011 9009321) (quad 9188753 9368971 9549957 9733994)) (n (quad 9918819 10104411 10292986 10482348) (quad 10672479 10865522 11059354 11253954))) (n (n (quad 11451398 11649630 11848632 12050407) (quad 12252972 12456306 12662345 12869173)) (n (quad 13076772 13287005 13498029 13709823) (quad 13924183 14139333 14355255 14573672)))))) (n (n (n (n (n (quad 14792881 15012861 15235268 15458466) (quad 15682437 15908764 16135884 16363776)) (n (quad 16593956 16824928 17056674 17290637) (quad 17525394 17760924 17998603 18237075))) (n (n (quad 18476322 18717647 18959767 19202661) (quad 19447565 19693263 19939737 20188150)) (n (quad 20437359 20687343 20939198 21191848) (quad 21445275 21700502 21956526 22213326)))) (n (n (n (quad 22471858 22731186 22991292 23253059) (quad 23515624 23778966 24043901 24309633)) (n (quad 24576144 24844177 25113009 25382619) (quad 25653683 25925545 26198187 26472212))) (n (n (quad 26747037 27022641 27299560 27577278) (quad 27855777 28135520 28416064 28697388)) (n (quad 28979888 29263188 29547270 29832457) (quad 30118446 30405216 30693023 30981631))))) (n (n (n (n (quad 31271022 31561379 31852539 32144481) (quad 32437321 32730963 33025389 33320642)) (n (quad 33616699 33913539 34211138 34509541) (quad 34808659 35108536 35409150 35710479))) (n (n (quad 36012501 36315195 36618540 36922515) (quad 37227100 37532275 37838020 38144316)) (n (quad 38451144 38758485 39066321 39374634) (quad 39683406 39992620 40302259 40612306)))) (n (n (n (quad 40922745 41233560 41544735 41856255) (quad 42168105 42480270 42792736 43105489)) (n (quad 43418515 43731801 44045334 44359101) (quad 44673090 44987289 45301686 45616270))) (n (n (quad 45931030 46245955 46561035 46876260) (quad 47191620 47507106 47822709 48138420)) (n (quad 48454231 48770134 49086121 49402185) (quad 49718319 50034516 50350770 50667075))))))) (n (n (n (n (n (n (quad 50983425 51299815 51616240 51932695) (quad 52249176 52565679 52882200 53198736)) (n (quad 53515284 53831841 54148405 54464974) (quad 54781546 55098120 55414695 55731270))) (quadraticTree 4 56047845 316575 0)) (quadraticTree 5 61113045 316575 0)) (quadraticTree 6 71243445 316575 0)) (quadraticTree 7 91504245 316575 0))) (quadraticTree 9 132025845 316575 0))
private def tail135_66 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342653 362523 383242 404834)) (n (quad 427320 450725 475070 500379) (quad 526674 553979 582315 611707))) (n (n (quad 642176 673746 706439 740279) (quad 775287 811488 848903 887556)) (n (quad 927469 968666 1011168 1055000) (quad 1100183 1146741 1194696 1244072)))) (n (n (n (quad 1294890 1347175 1400948 1456233) (quad 1513052 1571429 1631385 1692945)) (n (quad 1756130 1820964 1887469 1955669) (quad 2025585 2097242 2170661 2245866))) (n (n (quad 2322879 2401724 2482422 2564998) (quad 2649473 2735871 2824214 2914526)) (n (quad 3006828 3101145 3197498 3295911) (quad 3396406 3499007 3603735 3710615)))))) (n (n (n (n (n (quad 3819668 3930918 4044387 4160099) (quad 4278075 4398340 4520915 4645824)) (n (quad 4773089 4902734 5034780 5169252) (quad 5306171 5445561 5587444 5731844))) (n (n (quad 5878782 6028283 6180368 6335061) (quad 6492384 6652361 6815013 6980365)) (n (quad 7148438 7319256 7492841 7669217) (quad 7848405 8030430 8215313 8403078)))) (n (n (n (quad 8593747 8787344 8983890 9183410) (quad 9385925 9591459 9800034 10011674)) (n (quad 10226400 10444237 10665206 10889331) (quad 11116634 11347139 11580867 11817843))) (n (n (quad 12058088 12301626 12548479 12798671) (quad 13052223 13309160 13569503 13833276)) (n (quad 14100501 14371202 14645400 14923120) (quad 15204383 15489213 15777632 16069664))))) (n (n (n (n (quad 16365330 16664655 16967660 17274369) (quad 17584804 17898989 18216945 18538697)) (n (quad 18864266 19193676 19526949 19864108) (quad 20205175 20550173 20899124 21252050))) (n (n (quad 21608973 21969914 22334894 22703934) (quad 23077054 23454274 23835614 24221093)) (n (quad 24610730 25004544 25402553 25804775) (quad 26211228 26621929 27036895 27456143)))) (n (n (n (quad 27879689 28307549 28739739 29176274) (quad 29617169 30062439 30512098 30966160)) (n (quad 31424639 31887548 32354900 32826708) (quad 33302984 33783740 34268988 34758739))) (n (n (quad 35253004 35751794 36255119 36762989) (quad 37275414 37792403 38313965 38840109)) (n (quad 39370843 39906175 40446113 40990664) (quad 41539835 42093633 42652064 43215134))))))) (n (n (n (n (n (n (quad 43782849 44355214 44932234 45513914) (quad 46100258 46691270 47286954 47887313)) (n (quad 48492350 49102068 49716469 50335555) (quad 50959328 51587789 52220939 52858779))) (quadraticTree 4 53501309 647220 4690)) (quadraticTree 5 64419629 722260 4690)) (quadraticTree 6 89858189 872340 4690)) (quadraticTree 7 155142989 1172500 4690))) (quadraticTree 9 343343309 1772820 4690))
private theorem ranks135_66 : buildWUTables 135 66 = (base135_66, tail135_66) := by decide +kernel
private theorem start135_66 : tailBase 135 66 = (316575, 30060555, 24764205, 3087781095) := by decide +kernel
private theorem plate135_66 : tailPlate 135 66 = (4690, 421229) := by decide +kernel
def c368_135_66 : Capacity 368 135 66 :=
  ⟨(base135_66, tail135_66),(1414035, 306071745, 123331791, 77512213905),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c375_135_66 : Capacity 375 135 66 :=
  ⟨(base135_66, tail135_66),(1446865, 318284505, 126280394, 82055491945),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c376_135_66 : Capacity 376 135 66 :=
  ⟨(base135_66, tail135_66),(1451555, 320047945, 126701623, 82718545385),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c377_135_66 : Capacity 377 135 66 :=
  ⟨(base135_66, tail135_66),(1456245, 321816075, 127122852, 83385130395),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c378_135_66 : Capacity 378 135 66 :=
  ⟨(base135_66, tail135_66),(1460935, 323588895, 127544081, 84055256355),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c381_135_66 : Capacity 381 135 66 :=
  ⟨(base135_66, tail135_66),(1475005, 328935495, 128807768, 86086973735),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c387_135_66 : Capacity 387 135 66 :=
  ⟨(base135_66, tail135_66),(1503145, 339755325, 131335142, 90247280445),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c389_135_66 : Capacity 389 135 66 :=
  ⟨(base135_66, tail135_66),(1512525, 343399455, 132177600, 91663027295),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c390_135_66 : Capacity 390 135 66 :=
  ⟨(base135_66, tail135_66),(1517215, 345228555, 132598829, 92376376295),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c391_135_66 : Capacity 391 135 66 :=
  ⟨(base135_66, tail135_66),(1521905, 347062345, 133020058, 93093388185),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c398_135_66 : Capacity 398 135 66 :=
  ⟨(base135_66, tail135_66),(1554735, 360030195, 135968661, 98215820255),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c400_135_66 : Capacity 400 135 66 :=
  ⟨(base135_66, tail135_66),(1564115, 363777505, 136811119, 99712872945),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c402_135_66 : Capacity 402 135 66 :=
  ⟨(base135_66, tail135_66),(1573495, 367543575, 137653577, 101224952395),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c406_135_66 : Capacity 406 135 66 :=
  ⟨(base135_66, tail135_66),(1592255, 375131995, 139338493, 104294491735),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c413_135_66 : Capacity 413 135 66 :=
  ⟨(base135_66, tail135_66),(1625085, 388592295, 142287096, 109813346055),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c417_135_66 : Capacity 417 135 66 :=
  ⟨(base135_66, tail135_66),(1643845, 396387075, 143972012, 113052100595),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c426_135_66 : Capacity 426 135 66 :=
  ⟨(base135_66, tail135_66),(1686055, 414199695, 147763073, 120569307635),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c427_135_66 : Capacity 427 135 66 :=
  ⟨(base135_66, tail135_66),(1690745, 416202325, 148184302, 121424430645),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c428_135_66 : Capacity 428 135 66 :=
  ⟨(base135_66, tail135_66),(1695435, 418209645, 148605531, 122283563605),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c439_135_66 : Capacity 439 135 66 :=
  ⟨(base135_66, tail135_66),(1747025, 440599705, 153239050, 132001365545),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩
def c450_135_66 : Capacity 450 135 66 :=
  ⟨(base135_66, tail135_66),(1798615, 463557255, 157872569, 142217991195),ranks135_66,
    statsWU_of_cached (by decide) start135_66 plate135_66 (by decide +kernel),by decide⟩

private def base132_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4484 9031 13644) (quad 22734 31950 41293 55105)) (n (quad 69102 83285 101926 120808) (quad 139932 163500 187362 211519))) (n (n (quad 240103 269031 298304 331984) (quad 366055 400518 439365 478647)) (n (quad 518365 562441 606993 652022) (quad 701380 751252 801639 856323)))) (n (n (n (quad 911556 967339 1027384 1088010) (quad 1149218 1214650 1280692 1347345)) (n (quad 1418181 1489653 1561762 1638010) (quad 1714917 1792484 1874143 1956481))) (n (n (quad 2039499 2126559 2214315 2302768) (quad 2395210 2488362 2582225 2680021)) (n (quad 2778538 2877777 2980890 3084732) (quad 3189304 3297688 3406806 3516659))))) (n (n (n (n (quad 3630259 3744595 3859669 3978423) (quad 4097915 4218146 4341991 4466573)) (n (quad 4591897 4720765 4850372 4980720) (quad 5114546 5249109 5384416 5523131))) (n (n (quad 5662585 5802782 5946321 6090597) (quad 6235619 6383913 6532946 6682724)) (n (quad 6835708 6989429 7143898 7301503) (quad 7459847 7618938 7781099 7943997)))) (n (n (n (quad 8107645 8274293 8441680 8609816) (quad 8780886 8952693 9125252 9300675)) (n (quad 9476837 9653750 9833461 10013909) (quad 10195111 10379041 10563710 10749132))) (n (n (quad 10937216 11126037 11315614 11507783) (quad 11700691 11894354 12090543 12287469)) (n (quad 12485153 12685293 12886172 13087808) (quad 13291834 13496597 13702120 13909963)))))) (n (n (n (n (n (quad 14118545 14327886 14539481 14751813) (quad 14964907 15180185 15396202 15612980)) (n (quad 15831876 16051509 16271906 16494351) (quad 16717535 16941482 17167411 17394077))) (n (n (quad 17621509 17850853 18080936 18311784) (quad 18544478 18777909 19012108 19248083)) (n (quad 19484797 19722278 19961469 20201397) (quad 20442095 20684433 20927510 21171356)))) (n (n (n (quad 21416776 21662933 21909862 22158295) (quad 22407467 22657410 22908791 23160909)) (n (quad 23413801 23668061 23923060 24178832) (quad 24435906 24693717 24952304 25212123))) (n (n (quad 25472681 25734014 25996513 26259749) (quad 26523763 26788873 27054722 27321348)) (n (quad 27589004 27857397 28126570 28396703) (quad 28667575 28939226 29211771 29485053))))) (n (n (n (n (quad 29759117 30034005 30309632 30586040) (quad 30863206 31141110 31419729 31699106)) (n (quad 31979155 32259919 32541376 32823505) (quad 33106285 33389695 33673715 33958325))) (n (n (quad 34243505 34529236 34815499 35102275) (quad 35389546 35677294 35965501 36254150)) (n (quad 36543224 36832706 37122580 37412830) (quad 37703440 37994395 38285680 38577280)))) (n (n (n (quad 38869181 39161369 39453830 39746551) (quad 40039519 40332721 40626145 40919779)) (n (quad 41213611 41507630 41801825 42096185) (quad 42390700 42685360 42980155 43275076))) (n (n (quad 43570114 43865260 44160506 44455844) (quad 44751266 45046765 45342334 45637966)) (n (quad 45933655 46229395 46525180 46821005) (quad 47116865 47412755 47708671 48004609))))))) (n (n (n (n (n (n (quad 48300565 48596536 48892519 49188511) (quad 49484510 49780514 50076521 50372530)) (n (quad 50668540 50964550 51260560 51556570) (quad 51852580 52148590 52444600 52740610))) (quadraticTree 4 53036620 296010 0)) (quadraticTree 5 57772780 296010 0)) (quadraticTree 6 67245100 296010 0)) (quadraticTree 7 86189740 296010 0))) (quadraticTree 9 124079020 296010 0))
private def tail132_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305370 323607) (quad 342646 362510 383220 404800)) (n (quad 427270 450655 474975 500254) (quad 526513 553776 582063 611399))) (n (n (quad 641804 673302 705914 739664) (quad 774572 810663 847957 886478)) (n (quad 926247 967288 1009621 1053271) (quad 1098258 1144606 1192336 1241472)))) (n (n (n (quad 1292034 1344047 1397531 1452510) (quad 1509005 1567040 1626635 1687815)) (n (quad 1750600 1815014 1881078 1948816) (quad 2018248 2089399 2162289 2236942))) (n (n (quad 2313379 2391624 2471697 2553623) (quad 2637422 2723118 2810732 2900288)) (n (quad 2991806 3085311 3180823 3278366) (quad 3377961 3479632 3583399 3689287)))))) (n (n (n (n (n (quad 3797316 3907510 4019890 4134480) (quad 4251300 4370375 4491725 4615374)) (n (quad 4741343 4869656 5000333 5133399) (quad 5268874 5406782 5547144 5689984))) (n (n (quad 5835322 5983183 6133587 6286558) (quad 6442117 6600288 6761091 6924551)) (n (quad 7090688 7259526 7431086 7605392) (quad 7782464 7962327 8145001 8330510)))) (n (n (n (quad 8518875 8710120 8904265 9101335) (quad 9301350 9504334 9710308 9919296)) (n (quad 10131318 10346399 10564559 10785822) (quad 11010209 11237744 11468447 11702343))) (n (n (quad 11939452 12179798 12423402 12670288) (quad 12920476 13173991 13430853 13691086)) (n (quad 13954711 14221752 14492229 14766167) (quad 15043586 15324510 15608960 15896960))))) (n (n (n (n (quad 16188530 16483695 16782475 17084894) (quad 17390973 17700735 18014201 18331394)) (n (quad 18652335 18977046 19305549 19637865) (quad 19974015 20314020 20657900 21005675))) (n (n (quad 21357365 21712989 22072566 22436115) (quad 22803654 23175201 23550774 23930390)) (n (quad 24314066 24701819 25093665 25489620) (quad 25889700 26293920 26702295 27114840)))) (n (n (n (quad 27531569 27952496 28377635 28806999) (quad 29240601 29678454 30120570 30566961)) (n (quad 31017639 31472615 31931900 32395505) (quad 32863440 33335715 33812340 34293324))) (n (n (quad 34778676 35268405 35762519 36261026) (quad 36763934 37271250 37782981 38299134)) (n (quad 38819715 39344730 39874185 40408085) (quad 40946435 41489240 42036504 42588231))))))) (n (n (n (n (n (n (quad 43144425 43705089 44270226 44839839) (quad 45413930 45992501 46575554 47163090)) (n (quad 47755110 48351615 48952605 49558080) (quad 50168040 50782485 51401415 52024830))) (quadraticTree 4 52652730 632385 4485)) (quadraticTree 5 63309090 704145 4485)) (quadraticTree 6 88066290 847665 4485)) (quadraticTree 7 151358610 1134705 4485))) (quadraticTree 9 333054930 1708785 4485))
private theorem ranks132_64 : buildWUTables 132 64 = (base132_64, tail132_64) := by decide +kernel
private theorem start132_64 : tailBase 132 64 = (296010, 27478100, 22631050, 2759456050) := by decide +kernel
private theorem plate132_64 : tailPlate 132 64 = (4485, 393770) := by decide +kernel
def c361_132_64 : Capacity 361 132 64 :=
  ⟨(base132_64, tail132_64),(1327560, 281755175, 113198150, 69986085325),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c386_132_64 : Capacity 386 132 64 :=
  ⟨(base132_64, tail132_64),(1439685, 323689925, 123042400, 85675512325),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c389_132_64 : Capacity 389 132 64 :=
  ⟨(base132_64, tail132_64),(1453140, 328910465, 124223710, 87701090815),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c405_132_64 : Capacity 405 132 64 :=
  ⟨(base132_64, tail132_64),(1524900, 357435065, 130524030, 99041144215),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c406_132_64 : Capacity 406 132 64 :=
  ⟨(base132_64, tail132_64),(1529385, 359255975, 130917800, 99780433675),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c407_132_64 : Capacity 407 132 64 :=
  ⟨(base132_64, tail132_64),(1533870, 361081370, 131311570, 100523369440),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c408_132_64 : Capacity 408 132 64 :=
  ⟨(base132_64, tail132_64),(1538355, 362911250, 131705340, 101269960480),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c409_132_64 : Capacity 409 132 64 :=
  ⟨(base132_64, tail132_64),(1542840, 364745615, 132099110, 102020215765),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c410_132_64 : Capacity 410 132 64 :=
  ⟨(base132_64, tail132_64),(1547325, 366584465, 132492880, 102774144265),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c417_132_64 : Capacity 417 132 64 :=
  ⟨(base132_64, tail132_64),(1578720, 379581995, 135249270, 108155247265),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c422_132_64 : Capacity 422 132 64 :=
  ⟨(base132_64, tail132_64),(1601145, 389000495, 137218120, 112111062115),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c423_132_64 : Capacity 423 132 64 :=
  ⟨(base132_64, tail132_64),(1605630, 390897650, 137611890, 112913558680),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩
def c425_132_64 : Capacity 425 132 64 :=
  ⟨(base132_64, tail132_64),(1614600, 394705415, 138399430, 114529957165),ranks132_64,
    statsWU_of_cached (by decide) start132_64 plate132_64 (by decide +kernel),by decide⟩

private def base126_66 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4095 8252 12470) (quad 20779 29209 37758 50391)) (n (quad 63201 76185 93243 110531) (quad 128045 149620 171475 193605))) (n (n (quad 219780 246282 273105 303954) (quad 335174 366758 402346 438346)) (n (quad 474750 515133 555966 597240) (quad 642465 688175 734360 784465)))) (n (n (n (quad 835087 886215 941229 996789) (quad 1052883 1112826 1173341 1234415)) (n (quad 1299298 1364776 1430835 1500660) (quad 1571100 1642140 1716900 1792292))) (n (n (quad 1868300 1947979 2028304 2109258) (quad 2193831 2279061 2364930 2454363)) (n (quad 2544461 2635205 2729455 2824375) (quad 2919945 3018960 3118647 3218985))))) (n (n (n (n (quad 3322704 3427095 3532137 3640496) (quad 3749527 3859209 3972144 4085751)) (n (quad 4200009 4317456 4435575 4554345) (quad 4676240 4798807 4922025 5048304))) (n (n (quad 5175255 5302857 5433456 5564727) (quad 5696649 5831504 5967031 6103209)) (n (quad 6242256 6381975 6522345 6665520) (quad 6809367 6953865 7101104 7249015)))) (n (n (n (quad 7397577 7548816 7700727 7853289) (quad 8008464 8164311 8320809 8479856)) (n (quad 8639575 8799945 8962800 9126327) (quad 9290505 9457104 9624375 9792297))) (n (n (quad 9962576 10133527 10305129 10479024) (quad 10653591 10828809 11006256 11184375)) (n (quad 11363145 11544080 11725687 11907945) (quad 12092304 12277335 12463017 12650736)))))) (n (n (n (n (n (quad 12839127 13028169 13219184 13410871) (quad 13603209 13797456 13992375 14187945)) (n (quad 14385360 14583447 14782185 14982704) (quad 15183895 15385737 15589296 15793527))) (n (n (quad 15998409 16204944 16412151 16620009) (quad 16829456 17039575 17250345 17462640)) (n (quad 17675607 17889225 18104304 18320055) (quad 18536457 18754256 18972727 19191849)))) (n (n (n (quad 19412304 19633431 19855209 20078256) (quad 20301975 20526345 20751920 20978167)) (n (quad 21205065 21433104 21661815 21891177) (quad 22121616 22352727 22584489 22817264))) (n (n (quad 23050711 23284809 23519856 23755575) (quad 23991945 24229200 24467127 24705705)) (n (quad 24945104 25185175 25425897 25667376) (quad 25909527 26152329 26395824 26639991))))) (n (n (n (n (quad 26884809 27130257 27376315 27622963) (quad 27870181 28117950 28366251 28615065)) (n (quad 28864374 29114160 29364405 29615092) (quad 29866204 30117724 30369636 30621924))) (n (n (quad 30874572 31127565 31380888 31634526) (quad 31888465 32142691 32397190 32651949)) (n (quad 32906955 33162195 33417657 33673329) (quad 33929199 34185256 34441489 34697887)))) (n (n (n (quad 34954440 35211138 35467971 35724930) (quad 35982006 36239190 36496474 36753850)) (n (quad 37011310 37268847 37526454 37784124) (quad 38041851 38299629 38557452 38815315))) (n (n (quad 39073213 39331141 39589095 39847071) (quad 40105065 40363074 40621095 40879125)) (n (quad 41137162 41395204 41653249 41911296) (quad 42169344 42427392 42685440 42943488))))))) (quadraticTree 8 43201536 258048 0)) (quadraticTree 9 109261824 258048 0))
private def tail126_66 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287913 305367 323600) (quad 342633 362487 383184 404745)) (n (quad 427191 450544 474825 500055) (quad 526256 553449 581655 610896))) (n (n (quad 641193 672567 705040 738633) (quad 773367 809264 846345 884631)) (n (quad 924144 964905 1006935 1050256) (quad 1094889 1140855 1188176 1236873)))) (n (n (n (quad 1286967 1338480 1391433 1445847) (quad 1501744 1559145 1618071 1678544)) (n (quad 1740585 1804215 1869456 1936329) (quad 2004855 2075056 2146953 2220567))) (n (n (quad 2295920 2373033 2451927 2532624) (quad 2615145 2699511 2785744 2873865)) (n (quad 2963895 3055856 3149769 3245655) (quad 3343536 3443433 3545367 3649360)))))) (n (n (n (n (n (quad 3755433 3863607 3973904 4086345) (quad 4200951 4317744 4436745 4557975)) (n (quad 4681456 4807209 4935255 5065616) (quad 5198313 5333367 5470800 5610633))) (n (n (quad 5752887 5897584 6044745 6194391) (quad 6346544 6501225 6658455 6818256)) (n (quad 6980649 7145655 7313296 7483593) (quad 7656567 7832240 8010633 8191767)))) (n (n (n (quad 8375664 8562345 8751831 8944144) (quad 9139305 9337335 9538256 9742089)) (n (quad 9948855 10158576 10371273 10586967) (quad 10805680 11027433 11252247 11480144))) (n (n (quad 11711145 11945271 12182544 12422985) (quad 12666615 12913456 13163529 13416855)) (n (quad 13673456 13933353 14196567 14463120) (quad 14733033 15006327 15283024 15563145))))) (n (n (n (n (quad 15846711 16133743 16424261 16718285) (quad 17015835 17316930 17621589 17929831)) (n (quad 18241674 18557136 18876235 19198988) (quad 19525412 19855524 20189340 20526876))) (n (n (quad 20868148 21213171 21561960 21914530) (quad 22270895 22631069 22995066 23362899)) (n (quad 23734581 24110125 24489543 24872847) (quad 25260049 25651160 26046191 26445153)))) (n (n (n (quad 26848056 27254910 27665725 28080510) (quad 28499274 28922026 29348774 29779526)) (n (quad 30214290 30653073 31095882 31542724) (quad 31993605 32448531 32907508 33370541))) (n (n (quad 33837635 34308795 34784025 35263329) (quad 35746711 36234174 36725721 37221355)) (n (quad 37721078 38224892 38732799 39244800) (quad 39760896 40281088 40805376 41333760))))))) (quadraticTree 8 41866240 536576 4096)) (quadraticTree 9 312923136 1585152 4096))
private theorem ranks126_66 : buildWUTables 126 66 = (base126_66, tail126_66) := by decide +kernel
private theorem start126_66 : tailBase 126 66 = (258048, 22858752, 18838176, 2190720000) := by decide +kernel
private theorem plate126_66 : tailPlate 126 66 = (4096, 343392) := by decide +kernel
def c354_126_66 : Capacity 354 126 66 :=
  ⟨(base126_66, tail126_66),(1196032, 247974912, 97474944, 60317588480),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c364_126_66 : Capacity 364 126 66 :=
  ⟨(base126_66, tail126_66),(1236992, 262700032, 100908864, 65611607040),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c379_126_66 : Capacity 379 126 66 :=
  ⟨(base126_66, tail126_66),(1298432, 285555712, 106059744, 74115066880),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c386_126_66 : Capacity 386 126 66 :=
  ⟨(base126_66, tail126_66),(1327104, 296537088, 108463488, 78321048576),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c388_126_66 : Capacity 388 126 66 :=
  ⟨(base126_66, tail126_66),(1335296, 299711488, 109150272, 79551130624),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c390_126_66 : Capacity 390 126 66 :=
  ⟨(base126_66, tail126_66),(1343488, 302902272, 109837056, 80793943040),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c391_126_66 : Capacity 391 126 66 :=
  ⟨(base126_66, tail126_66),(1347584, 304503808, 110180448, 81420143616),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c392_126_66 : Capacity 392 126 66 :=
  ⟨(base126_66, tail126_66),(1351680, 306109440, 110523840, 82049551360),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c393_126_66 : Capacity 393 126 66 :=
  ⟨(base126_66, tail126_66),(1355776, 307719168, 110867232, 82682174464),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c394_126_66 : Capacity 394 126 66 :=
  ⟨(base126_66, tail126_66),(1359872, 309332992, 111210624, 83318021120),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c395_126_66 : Capacity 395 126 66 :=
  ⟨(base126_66, tail126_66),(1363968, 310950912, 111554016, 83957099520),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c396_126_66 : Capacity 396 126 66 :=
  ⟨(base126_66, tail126_66),(1368064, 312572928, 111897408, 84599417856),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c398_126_66 : Capacity 398 126 66 :=
  ⟨(base126_66, tail126_66),(1376256, 315829248, 112584192, 85893807104),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c399_126_66 : Capacity 399 126 66 :=
  ⟨(base126_66, tail126_66),(1380352, 317463552, 112927584, 86545894400),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c410_126_66 : Capacity 410 126 66 :=
  ⟨(base126_66, tail126_66),(1425408, 335711232, 116704896, 93936655360),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c411_126_66 : Capacity 411 126 66 :=
  ⟨(base126_66, tail126_66),(1429504, 337394688, 117048288, 94628555776),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c423_126_66 : Capacity 423 126 66 :=
  ⟨(base126_66, tail126_66),(1478656, 357915648, 121168992, 103196642304),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩
def c425_126_66 : Capacity 425 126 66 :=
  ⟨(base126_66, tail126_66),(1486848, 361393152, 121855776, 104672844800),ranks126_66,
    statsWU_of_cached (by decide) start126_66 plate126_66 (by decide +kernel),by decide⟩

private def base117_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3533 7121 10768) (quad 17940 25223 32618 43530)) (n (quad 54604 65842 80585 95539) (quad 110706 129363 148277 167450))) (n (n (quad 190095 213040 236287 262985) (quad 290023 317403 348210 379394)) (n (quad 410957 445920 481294 517081) (quad 556238 595837 635880 679260)))) (n (n (n (quad 723110 767432 815055 863173) (quad 911788 963665 1016059 1068972)) (n (quad 1125105 1181774 1238981 1299363) (quad 1360297 1421785 1486400 1551580))) (n (n (quad 1617327 1686150 1755548 1825523) (quad 1898520 1972099 2046262 2123390)) (n (quad 2201104 2279406 2360614 2442410) (quad 2524798 2610031 2695855 2782272))))) (n (n (n (n (quad 2871475 2961268 3051658 3144770) (quad 3238475 3332776 3429740 3527295)) (n (quad 3625450 3726204 3827552 3929499) (quad 4033986 4139065 4244747 4352905))) (n (n (quad 4461658 4571013 4682785 4795150) (quad 4908121 5023445 5139365 5255890)) (n (quad 5374709 5494122 5614144 5736396) (quad 5859245 5982702 6108330 6234553)))) (n (n (n (quad 6361388 6490330 6619870 6750021) (quad 6882220 7015015 7148425 7283819)) (n (quad 7419812 7556419 7694951 7834080) (quad 7973827 8115435 8257643 8400468))) (n (n (quad 8545095 8690320 8836166 8983750) (quad 9131935 9280740 9431224 9582307)) (n (quad 9734014 9887336 10041260 10195807) (quad 10351910 10508613 10665943 10824765)))))) (n (n (n (n (n (quad 10984190 11144241 11305725 11467810) (quad 11630525 11794609 11959297 12124614)) (n (quad 12291241 12458470 12626332 12795440) (quad 12965153 13135498 13307030 13479165))) (n (n (quad 13651936 13825830 14000330 14175465) (quad 14351664 14528467 14705909 14884351)) (n (quad 15063400 15243087 15423715 15604948) (quad 15786823 15969575 16152935 16336936)))) (n (n (n (quad 16521755 16707180 16893250 17080074) (quad 17267507 17455584 17644356 17833735)) (n (quad 18023762 18214420 18405688 18597603) (quad 18790090 18983186 19176871 19371127))) (n (n (quad 19565934 19761330 19957239 20153699) (quad 20350691 20548196 20746196 20944673)) (n (quad 21143609 21342987 21542790 21743001) (quad 21943604 22144583 22345922 22547606))))) (n (n (n (n (quad 22749620 22951949 23154579 23357496) (quad 23560686 23764136 23967833 24171764)) (n (quad 24375917 24580280 24784841 24989589) (quad 25194513 25399602 25604846 25810235))) (n (n (quad 26015759 26221409 26427176 26633051) (quad 26839026 27045093 27251244 27457472)) (n (quad 27663770 27870131 28076549 28283018) (quad 28489532 28696086 28902675 29109294)))) (n (n (n (quad 29315939 29522606 29729291 29935991) (quad 30142703 30349424 30556152 30762885)) (n (quad 30969621 31176359 31383098 31589837) (quad 31796576 32003315 32210054 32416793))) (quadraticTree 4 32623532 206739 0))))) (quadraticTree 8 35931356 206739 0)) (quadraticTree 9 88856540 206739 0))
private def tail117_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225440 239979 255205))))) (n (n (n (n (quad 271136 287794 305196 323365) (quad 342318 362077 382660 404089)) (n (quad 426381 449559 473640 498646) (quad 524595 551509 579405 608306))) (n (n (quad 638229 669196 701225 734338) (quad 768552 803890 840369 878011)) (n (quad 916834 956860 998106 1040595) (quad 1084344 1129375 1175706 1223359)))) (n (n (n (quad 1272351 1322705 1374438 1427572) (quad 1482125 1538119 1595571 1654504)) (n (quad 1714935 1776886 1840375 1905424) (quad 1972050 2040276 2110119 2181601))) (n (n (quad 2254740 2329558 2406072 2484305) (quad 2564274 2646001 2729504 2814805)) (n (quad 2901921 2990875 3081684 3174370) (quad 3268951 3365449 3463881 3564270)))))) (n (n (n (n (n (quad 3666633 3770992 3877365 3985774) (quad 4096236 4208774 4323405 4440151)) (n (quad 4559030 4680064 4803270 4928671) (quad 5056284 5186131 5318230 5452603))) (n (n (quad 5589267 5728245 5869554 6013216) (quad 6159249 6307675 6458511 6611780)) (n (quad 6767499 6925690 7086371 7249564) (quad 7415286 7583560 7754403 7927837)))) (n (n (n (quad 8103880 8282554 8463876 8647869) (quad 8834550 9023941 9216060 9410929)) (n (quad 9608565 9808991 10012224 10218286) (quad 10427195 10638972 10853635 11071205))) (n (n (quad 11291700 11515140 11741544 11970931) (quad 12203320 12438730 12677179 12918685)) (n (quad 13163266 13410939 13661721 13915629) (quad 14172679 14432887 14696269 14962840))))) (n (n (n (n (quad 15232615 15505609 15781836 16061310) (quad 16344045 16630054 16919350 17211946)) (n (quad 17507854 17807086 18109654 18415569) (quad 18724842 19037484 19353505 19672915))) (n (n (quad 19995724 20321941 20651575 20984635) (quad 21321129 21661065 22004451 22351294)) (n (quad 22701601 23055379 23412634 23773372) (quad 24137599 24505320 24876540 25251264)))) (n (n (n (quad 25629496 26011240 26396500 26785279) (quad 27177580 27573406 27972759 28375641)) (n (quad 28782054 29191999 29605477 30022489) (quad 30443035 30867115 31294729 31725877))) (quadraticTree 4 32160559 438216 3534))))) (quadraticTree 8 39596095 494760 3534)) (quadraticTree 9 281604415 1399464 3534))
private theorem ranks117_56 : buildWUTables 117 56 = (base117_56, tail117_56) := by decide +kernel
private theorem start117_56 : tailBase 117 56 = (206739, 16993828, 13989548, 1511634338) := by decide +kernel
private theorem plate117_56 : tailPlate 117 56 = (3534, 274835) := by decide +kernel
def c406_117_56 : Capacity 406 117 56 :=
  ⟨(base117_56, tail117_56),(1231599, 284994718, 93691698, 78776342168),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c407_117_56 : Capacity 407 117 56 :=
  ⟨(base117_56, tail117_56),(1235133, 286433056, 93966533, 79361745734),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c408_117_56 : Capacity 408 117 56 :=
  ⟨(base117_56, tail117_56),(1238667, 287874928, 94241368, 79950029510),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c409_117_56 : Capacity 409 117 56 :=
  ⟨(base117_56, tail117_56),(1242201, 289320334, 94516203, 80541200564),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c410_117_56 : Capacity 410 117 56 :=
  ⟨(base117_56, tail117_56),(1245735, 290769274, 94791038, 81135265964),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c411_117_56 : Capacity 411 117 56 :=
  ⟨(base117_56, tail117_56),(1249269, 292221748, 95065873, 81732232778),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c412_117_56 : Capacity 412 117 56 :=
  ⟨(base117_56, tail117_56),(1252803, 293677756, 95340708, 82332108074),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c413_117_56 : Capacity 413 117 56 :=
  ⟨(base117_56, tail117_56),(1256337, 295137298, 95615543, 82934898920),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c414_117_56 : Capacity 414 117 56 :=
  ⟨(base117_56, tail117_56),(1259871, 296600374, 95890378, 83540612384),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c415_117_56 : Capacity 415 117 56 :=
  ⟨(base117_56, tail117_56),(1263405, 298066984, 96165213, 84149255534),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c416_117_56 : Capacity 416 117 56 :=
  ⟨(base117_56, tail117_56),(1266939, 299537128, 96440048, 84760835438),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c420_117_56 : Capacity 420 117 56 :=
  ⟨(base117_56, tail117_56),(1281075, 305453044, 97539388, 87236663954),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c421_117_56 : Capacity 421 117 56 :=
  ⟨(base117_56, tail117_56),(1284609, 306940858, 97814223, 87863033648),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c427_117_56 : Capacity 427 117 56 :=
  ⟨(base117_56, tail117_56),(1305813, 315941956, 99463233, 91684061594),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c428_117_56 : Capacity 428 117 56 :=
  ⟨(base117_56, tail117_56),(1309347, 317454508, 99738068, 92331433850),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c435_117_56 : Capacity 435 117 56 :=
  ⟨(base117_56, tail117_56),(1334085, 328141324, 101661913, 96948237314),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c436_117_56 : Capacity 436 117 56 :=
  ⟨(base117_56, tail117_56),(1337619, 329682148, 101936748, 97620036578),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c437_117_56 : Capacity 437 117 56 :=
  ⟨(base117_56, tail117_56),(1341153, 331226506, 102211583, 98294921024),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c438_117_56 : Capacity 438 117 56 :=
  ⟨(base117_56, tail117_56),(1344687, 332774398, 102486418, 98972897720),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩
def c439_117_56 : Capacity 439 117 56 :=
  ⟨(base117_56, tail117_56),(1348221, 334325824, 102761253, 99653973734),ranks117_56,
    statsWU_of_cached (by decide) start117_56 plate117_56 (by decide +kernel),by decide⟩

private def base108_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3024 6101 9230) (quad 15379 21631 27984 37350)) (n (quad 46866 56529 69195 82055) (quad 95105 111145 127420 143925))) (n (n (quad 163404 183156 203175 226149) (quad 249431 273014 299530 326386)) (n (quad 353574 383670 414135 444960) (quad 478665 512765 547250 584584)))) (n (n (n (quad 622336 660495 701469 742881) (quad 784719 829335 874406 919919)) (n (quad 968170 1016890 1066065 1117935) (quad 1170285 1223100 1278564 1334516))) (n (n (quad 1390940 1449964 1509481 1569474) (quad 1632015 1695051 1758564 1824570)) (n (quad 1891071 1958049 2027465 2097376) (quad 2167764 2240535 2313801 2387544))))) (n (n (n (n (quad 2463615 2540181 2617224 2696540) (quad 2776351 2856639 2939145 3022146)) (n (quad 3105624 3191265 3277401 3364014) (quad 3452735 3541951 3631644 3723390))) (n (n (quad 3815631 3908349 4003065 4098276) (quad 4193964 4291595 4389721 4488324)) (n (quad 4588815 4689801 4791264 4894560) (quad 4998351 5102619 5208665 5315206)))) (n (n (n (quad 5422224 5530965 5640201 5749914) (quad 5861295 5973171 6085524 6199490)) (n (quad 6313951 6428889 6545385 6662376) (quad 6779844 6898815 7018281 7138224))) (n (n (quad 7259615 7381501 7503864 7627620) (quad 7751871 7876599 8002665 8129226)) (n (quad 8256264 8384585 8513401 8642694) (quad 8773215 8904231 9035724 9168390)))))) (n (n (n (n (n (quad 9301551 9435189 9569945 9705196) (quad 9840924 9977715 10115001 10252764)) (n (quad 10391535 10530801 10670544 10811240) (quad 10952431 11094099 11236665 11379726))) (n (n (quad 11523264 11667645 11812521 11957874) (quad 12104015 12250651 12397764 12545610)) (n (quad 12693951 12842769 12992265 13142256) (quad 13292724 13443815 13595401 13747464)))) (n (n (n (quad 13900095 14053221 14206824 14360940) (quad 14515551 14670639 14826186 14982175)) (n (quad 15138589 15295411 15452625 15610215) (quad 15768165 15926460 16085085 16244025))) (n (n (quad 16403266 16562794 16722595 16882656) (quad 17042964 17203506 17364270 17525244)) (n (quad 17686416 17847775 18009310 18171010) (quad 18332865 18494865 18657000 18819261))))) (n (n (n (n (quad 18981639 19144125 19306711 19469389) (quad 19632151 19794990 19957899 20120871)) (n (quad 20283900 20446980 20610105 20773270) (quad 20936470 21099700 21262956 21426234))) (n (n (quad 21589530 21752841 21916164 22079496) (quad 22242835 22406179 22569526 22732875)) (n (quad 22896225 23059575 23222925 23386275) (quad 23549625 23712975 23876325 24039675)))) (quadraticTree 5 24203025 163350 0)))) (quadraticTree 8 29430225 163350 0)) (quadraticTree 9 71247825 163350 0))
private def tail108_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162354 173751 185735 198324) (quad 211536 225390 239904 255096))))) (n (n (n (n (quad 270985 287589 304926 323015) (quad 341874 361521 381975 403254)) (n (quad 425376 448360 472224 496986) (quad 522665 549279 576846 605385))) (n (n (quad 634914 665451 697015 729624) (quad 763296 798050 833904 870876)) (n (quad 908985 948249 988686 1030315) (quad 1073154 1117221 1162535 1209114)))) (n (n (n (quad 1256976 1306140 1356624 1408446) (quad 1461625 1516179 1572126 1629485)) (n (quad 1688274 1748511 1810215 1873404) (quad 1938096 2004310 2072064 2141376))) (n (n (quad 2212265 2284749 2358846 2434575) (quad 2511954 2591001 2671735 2754174)) (n (quad 2838336 2924240 3011904 3101346) (quad 3192585 3285639 3380526 3477265)))))) (n (n (n (n (n (quad 3575874 3676371 3778775 3883104) (quad 3989376 4097610 4207824 4320036)) (n (quad 4434265 4550529 4668846 4789235) (quad 4911714 5036301 5163015 5291874))) (n (n (quad 5422896 5556100 5691504 5829126) (quad 5968985 6111099 6255486 6402165)) (n (quad 6551154 6702471 6856135 7012164) (quad 7170576 7331390 7494624 7660296)))) (n (n (n (quad 7828425 7999029 8172126 8347735) (quad 8525874 8706561 8889814 9075650)) (n (quad 9264086 9455139 9648825 9845160) (quad 10044160 10245840 10450215 10657300))) (n (n (quad 10867109 11079656 11294955 11513019) (quad 11733861 11957494 12183930 12413181)) (n (quad 12645259 12880175 13117940 13358565) (quad 13602060 13848435 14097700 14349864))))) (n (n (n (n (quad 14604936 14862925 15123839 15387686) (quad 15654474 15924210 16196901 16472554)) (n (quad 16751175 17032770 17317345 17604905) (quad 17895455 18189000 18485544 18785091))) (n (n (quad 19087645 19393209 19701786 20013379) (quad 20327990 20645621 20966274 21289950)) (n (quad 21616650 21946375 22279125 22614900) (quad 22953700 23295525 23640375 23988250)))) (quadraticTree 5 24339150 353925 3025)))) (quadraticTree 8 37165150 450725 3025)) (quadraticTree 9 251286750 1225125 3025))
private theorem ranks108_55 : buildWUTables 108 55 = (base108_55, tail108_55) := by decide +kernel
private theorem start108_55 : tailBase 108 55 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plate108_55 : tailPlate 108 55 = (3025, 217305) := by decide +kernel
def c328_108_55 : Capacity 328 108 55 :=
  ⟨(base108_55, tail108_55),(831875, 158125825, 58234275, 35508542025),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c329_108_55 : Capacity 329 108 55 :=
  ⟨(base108_55, tail108_55),(834900, 159121050, 58451580, 35835971050),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c330_108_55 : Capacity 330 108 55 :=
  ⟨(base108_55, tail108_55),(837925, 160119300, 58668885, 36165393550),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c331_108_55 : Capacity 331 108 55 :=
  ⟨(base108_55, tail108_55),(840950, 161120575, 58886190, 36496815575),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c341_108_55 : Capacity 341 108 55 :=
  ⟨(base108_55, tail108_55),(871200, 171299700, 61059240, 39922340700),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c347_108_55 : Capacity 347 108 55 :=
  ⟨(base108_55, tail108_55),(889350, 177552375, 62363070, 42076440175),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c352_108_55 : Capacity 352 108 55 :=
  ⟨(base108_55, tail108_55),(904475, 182846125, 63449595, 43929282925),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c353_108_55 : Capacity 353 108 55 :=
  ⟨(base108_55, tail108_55),(907500, 183913950, 63666900, 44306225150),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c354_108_55 : Capacity 354 108 55 :=
  ⟨(base108_55, tail108_55),(910525, 184984800, 63884205, 44685306050),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c355_108_55 : Capacity 355 108 55 :=
  ⟨(base108_55, tail108_55),(913550, 186058675, 64101510, 45066531675),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c357_108_55 : Capacity 357 108 55 :=
  ⟨(base108_55, tail108_55),(919600, 188215500, 64536120, 45835441300),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c358_108_55 : Capacity 358 108 55 :=
  ⟨(base108_55, tail108_55),(922625, 189298450, 64753425, 46223137400),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c360_108_55 : Capacity 360 108 55 :=
  ⟨(base108_55, tail108_55),(928675, 191473425, 65188035, 47005042425),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c363_108_55 : Capacity 363 108 55 :=
  ⟨(base108_55, tail108_55),(937750, 194758575, 65839950, 48194272775),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c364_108_55 : Capacity 364 108 55 :=
  ⟨(base108_55, tail108_55),(940775, 195859675, 66057255, 48595073175),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c422_108_55 : Capacity 422 108 55 :=
  ⟨(base108_55, tail108_55),(1116225, 264899250, 78660945, 75811315800),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c423_108_55 : Capacity 423 108 55 :=
  ⟨(base108_55, tail108_55),(1119250, 266178825, 78878250, 76352576025),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c436_108_55 : Capacity 436 108 55 :=
  ⟨(base108_55, tail108_55),(1158575, 283088575, 81703215, 83624319075),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩
def c439_108_55 : Capacity 439 108 55 :=
  ⟨(base108_55, tail108_55),(1167650, 287063425, 82355130, 85365309425),ranks108_55,
    statsWU_of_cached (by decide) start108_55 plate108_55 (by decide +kernel),by decide⟩

private def base104_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2808 5667 8576) (quad 14289 20101 26010 34716)) (n (quad 43566 52557 64335 76299) (quad 88445 103365 118510 133875))) (n (n (quad 151998 170382 189021 210399) (quad 232071 254030 278706 303706)) (n (quad 329022 357030 385389 414090) (quad 445455 477195 509300 544038)))) (n (n (n (quad 579172 614691 652809 691341) (quad 730275 771771 813696 856037)) (n (quad 900900 946204 991935 1040145) (quad 1088805 1137900 1189428 1241412))) (n (n (quad 1293836 1348644 1403911 1459620) (quad 1517661 1576161 1635103 1696324)) (n (quad 1758004 1820126 1884474 1949281) (quad 2014530 2081952 2149833 2218156))))) (n (n (n (n (quad 2288599 2359501 2430845 2504256) (quad 2578126 2652438 2728764 2805549)) (n (quad 2882776 2961964 3041611 3121700) (quad 3203697 3286153 3369051 3453804))) (n (n (quad 3539016 3624670 3712126 3800041) (quad 3888398 3978504 4069069 4160076)) (n (quad 4252779 4345941 4439545 4534792) (quad 4630498 4726646 4824384 4922581)))) (n (n (n (quad 5021220 5121396 5222031 5323108) (quad 5425669 5528689 5632151 5737044)) (n (quad 5842396 5948190 6055362 6162993) (quad 6271066 6380464 6490321 6600620))) (n (n (quad 6712191 6824221 6936693 7050384) (quad 7164534 7279126 7394884 7511101)) (n (quad 7627760 7745532 7863763 7982436) (quad 8102169 8222361 8342995 8464636)))))) (n (n (n (n (n (quad 8586736 8709278 8832774 8956729) (quad 9081126 9206424 9332181 9458380)) (n (quad 9585427 9712933 9840881 9969624) (quad 10098826 10228470 10358856 10489701))) (n (n (quad 10620988 10752964 10885399 11018276) (quad 11151789 11285761 11420175 11555172)) (n (quad 11690628 11826526 11962954 12099841) (quad 12237170 12374976 12513241 12651948)))) (n (n (n (quad 12791080 12930620 13070552 13210860) (quad 13351528 13492541 13633884 13775542)) (n (quad 13917501 14059747 14202266 14345045) (quad 14488071 14631331 14774813 14918505))) (n (n (quad 15062395 15206472 15350725 15495143) (quad 15639716 15784434 15929287 16074266)) (n (quad 16219362 16364566 16509870 16655266) (quad 16800746 16946303 17091930 17237620))))) (n (n (n (n (quad 17383367 17529165 17675008 17820891) (quad 17966809 18112757 18258731 18404727)) (n (quad 18550741 18696770 18842811 18988861) (quad 19134918 19280980 19427045 19573112))) (quadraticTree 4 19719180 146068 0)) (quadraticTree 5 22056268 146068 0)))) (quadraticTree 8 26730444 146068 0)) (quadraticTree 9 64123852 146068 0))
private def tail104_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151521)) (n (quad 162345 173734 185706 198279) (quad 211470 225297 239778 254930))))) (n (n (n (n (quad 270771 287319 304591 322605) (quad 341379 360930 381276 402435)) (n (quad 424424 447261 470964 495550) (quad 521037 547443 574785 603081))) (n (n (quad 632349 662606 693870 726159) (quad 759490 793881 829350 865914)) (n (quad 903591 942399 982355 1023477) (quad 1065783 1109290 1154016 1199979)))) (n (n (n (quad 1247196 1295685 1345464 1396550) (quad 1448961 1502715 1557829 1614321)) (n (quad 1672209 1731510 1792242 1854423) (quad 1918070 1983201 2049834 2117986))) (n (n (quad 2187675 2258919 2331735 2406141) (quad 2482155 2559794 2639076 2720019)) (n (quad 2802640 2886957 2972988 3060750) (quad 3150261 3241539 3334601 3429465)))))) (n (n (n (n (n (quad 3526149 3624670 3725046 3827295) (quad 3931434 4037481 4145454 4255370)) (n (quad 4367247 4481103 4596955 4714821) (quad 4834719 4956666 5080680 5206779))) (n (n (quad 5334980 5465301 5597760 5732374) (quad 5869161 6008139 6149325 6292737)) (n (quad 6438393 6586310 6736506 6888999) (quad 7043806 7200945 7360434 7522290)))) (n (n (n (quad 7686530 7853171 8022229 8193720) (quad 8367660 8544064 8722947 8904324)) (n (quad 9088209 9274616 9463559 9655051) (quad 9849105 10045734 10244950 10446765))) (n (n (quad 10651191 10858239 11067920 11280245) (quad 11495224 11712867 11933184 12156184)) (n (quad 12381876 12610269 12841371 13075190) (quad 13311734 13551010 13793025 14037786))))) (n (n (n (n (quad 14285299 14535570 14788605 15044409) (quad 15302987 15564344 15828484 16095411)) (n (quad 16365129 16637641 16912950 17191059) (quad 17471970 17755685 18042206 18331534))) (quadraticTree 4 18623670 294945 2809)) (quadraticTree 5 23679870 339889 2809)))) (quadraticTree 8 35949582 429777 2809)) (quadraticTree 9 237658254 1148881 2809))
private theorem ranks104_56 : buildWUTables 104 56 = (base104_56, tail104_56) := by decide +kernel
private theorem start104_56 : tailBase 104 56 = (146068, 10662964, 8788884, 842520224) := by decide +kernel
private theorem plate104_56 : tailPlate 104 56 = (2809, 194298) := by decide +kernel
def c311_104_56 : Capacity 311 104 56 :=
  ⟨(base104_56, tail104_56),(730340, 131899404, 49202868, 28105528152),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c312_104_56 : Capacity 312 104 56 :=
  ⟨(base104_56, tail104_56),(733149, 132775812, 49397166, 28378967448),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c361_104_56 : Capacity 361 104 56 :=
  ⟨(base104_56, tail104_56),(870790, 179160829, 58917768, 44038246377),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c362_104_56 : Capacity 362 104 56 :=
  ⟨(base104_56, tail104_56),(873599, 180177687, 59112066, 44406348973),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c363_104_56 : Capacity 363 104 56 :=
  ⟨(base104_56, tail104_56),(876408, 181197354, 59306364, 44776488094),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c368_104_56 : Capacity 368 104 56 :=
  ⟨(base104_56, tail104_56),(890453, 186337824, 60277854, 46657928204),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c370_104_56 : Capacity 370 104 56 :=
  ⟨(base104_56, tail104_56),(896071, 188413675, 60666450, 47424956553),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c372_104_56 : Capacity 372 104 56 :=
  ⟨(base104_56, tail104_56),(901689, 190500762, 61055046, 48200310778),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c373_104_56 : Capacity 373 104 56 :=
  ⟨(base104_56, tail104_56),(904498, 191548519, 61249344, 48591124139),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c374_104_56 : Capacity 374 104 56 :=
  ⟨(base104_56, tail104_56),(907307, 192599085, 61443642, 48984035823),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c409_104_56 : Capacity 409 104 56 :=
  ⟨(base104_56, tail104_56),(1005622, 231138565, 68244072, 64101540113),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c415_104_56 : Capacity 415 104 56 :=
  ⟨(base104_56, tail104_56),(1022476, 238090840, 69409860, 66969402708),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c416_104_56 : Capacity 416 104 56 :=
  ⟨(base104_56, tail104_56),(1025285, 239259384, 69604158, 67455517012),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c417_104_56 : Capacity 417 104 56 :=
  ⟨(base104_56, tail104_56),(1028094, 240430737, 69798456, 67943971213),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c418_104_56 : Capacity 418 104 56 :=
  ⟨(base104_56, tail104_56),(1030903, 241604899, 69992754, 68434770929),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c419_104_56 : Capacity 419 104 56 :=
  ⟨(base104_56, tail104_56),(1033712, 242781870, 70187052, 68927921778),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩
def c420_104_56 : Capacity 420 104 56 :=
  ⟨(base104_56, tail104_56),(1036521, 243961650, 70381350, 69423429378),ranks104_56,
    statsWU_of_cached (by decide) start104_56 plate104_56 (by decide +kernel),by decide⟩

private def base95_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2351 4748 7191) (quad 11981 16860 21828 29136)) (n (quad 36573 44139 54035 64097) (quad 74325 86870 99615 112560))) (n (n (quad 127806 143283 158991 176981) (quad 195230 213738 234506 255558)) (n (quad 276894 300465 324342 348525) (quad 374915 401630 428670 457886)))) (n (n (n (quad 487443 517341 549381 581775) (quad 614523 649376 684593 720174)) (n (quad 757820 795837 834225 874635) (quad 915420 956580 999716 1043228))) (n (n (quad 1087116 1132932 1179123 1225691) (quad 1274138 1322960 1372159 1423189)) (n (quad 1474593 1526375 1579939 1633877) (quad 1688193 1744243 1800666 1857468))))) (n (n (n (n (quad 1915955 1974815 2034054 2094930) (quad 2156178 2217806 2281022 2344610)) (n (quad 2408578 2474086 2539965 2606225) (quad 2673976 2742098 2810601 2880547))) (n (n (quad 2950863 3021561 3093653 3166115) (quad 3238959 3313149 3387708 3462650)) (n (quad 3538889 3615497 3692488 3770728) (quad 3849336 3928328 4008520 4089080)))) (n (n (n (quad 4170024 4252120 4334583 4417431) (quad 4501382 4585700 4670403 4756161)) (n (quad 4842285 4928795 5016311 5104193) (quad 5192461 5281687 5371278 5461256))) (n (n (quad 5552143 5643395 5735034 5827534) (quad 5920398 6013650 6107714 6202142)) (n (quad 6296958 6392538 6488481 6584813) (quad 6681860 6779270 6877069 6975535)))))) (n (n (n (n (n (quad 7074363 7173581 7273417 7373615) (quad 7474203 7575361 7676880 7778790)) (n (quad 7881221 7984013 8087196 8190852) (quad 8294868 8399276 8504108 8609300))) (n (n (quad 8714884 8820844 8927164 9033829) (quad 9140824 9248134 9355745 9463643)) (n (quad 9571814 9680245 9788923 9897835) (quad 10006969 10116313 10225855 10335584)))) (n (n (n (quad 10445489 10555559 10665784 10776154) (quad 10886659 10997290 11108038 11218894)) (n (quad 11329850 11440898 11552030 11663239) (quad 11774518 11885860 11997259 12108709))) (n (n (quad 12220204 12331739 12443309 12554909) (quad 12666535 12778183 12889849 13001530)) (n (quad 13113223 13224925 13336634 13448348) (quad 13560065 13671784 13783504 13895224))))) (quadraticTree 6 14006944 111720 0))) (quadraticTree 8 21157024 111720 0)) (quadraticTree 9 49757344 111720 0))
private def tail95_49 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105261 113518) (quad 122248 131467 141191 151436)) (n (quad 162219 173555 185461 197953) (quad 211047 224759 239106 254103))))) (n (n (n (n (quad 269767 286114 303160 320921) (quad 339414 358654 378658 399442)) (n (quad 421022 443414 466635 490700) (quad 515626 541429 568125 595730))) (n (n (quad 624261 653733 684163 715567) (quad 747961 781361 815784 851245)) (n (quad 887761 925348 964022 1003799) (quad 1044696 1086728 1129912 1174264)))) (n (n (n (quad 1219800 1266536 1314489 1363674) (quad 1414108 1465807 1518787 1573064)) (n (quad 1628655 1685575 1743841 1803469) (quad 1864475 1926875 1990686 2055923))) (n (n (quad 2122603 2190742 2260356 2331461) (quad 2404074 2478210 2553886 2631118)) (n (quad 2709922 2790314 2872311 2955928) (quad 3041182 3128089 3216665 3306926)))))) (n (n (n (n (n (quad 3398889 3492569 3587983 3685147) (quad 3784077 3884789 3987300 4091625)) (n (quad 4197781 4305784 4415650 4527395) (quad 4641036 4756588 4874068 4993492))) (n (n (quad 5114876 5238236 5363588 5490947) (quad 5620328 5751746 5885215 6020749)) (n (quad 6158362 6298067 6439877 6583805) (quad 6729863 6878063 7028417 7180936)))) (n (n (n (quad 7335631 7492513 7651592 7812878) (quad 7976381 8142110 8310074 8480282)) (n (quad 8652742 8827462 9004450 9183713) (quad 9365258 9549092 9735221 9923651))) (n (n (quad 10114388 10307437 10502803 10700491) (quad 10900505 11102849 11307527 11514542)) (n (quad 11723897 11935595 12149638 12366028) (quad 12584767 12805856 13029296 13255088))))) (quadraticTree 6 13483232 230496 2352))) (quadraticTree 8 32976608 381024 2352)) (quadraticTree 9 207288032 983136 2352))
private theorem ranks95_49 : buildWUTables 95 49 = (base95_49, tail95_49) := by decide +kernel
private theorem start95_49 : tailBase 95 49 = (111720, 7443296, 6135192, 536893784) := by decide +kernel
private theorem plate95_49 : tailPlate 95 49 = (2352, 148568) := by decide +kernel
def c313_95_49 : Capacity 313 95 49 :=
  ⟨(base95_49, tail95_49),(626808, 112521248, 38671584, 24031431032),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c314_95_49 : Capacity 314 95 49 :=
  ⟨(base95_49, tail95_49),(629160, 113259776, 38820152, 24263328824),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c315_95_49 : Capacity 315 95 49 :=
  ⟨(base95_49, tail95_49),(631512, 114000656, 38968720, 24496706024),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c316_95_49 : Capacity 316 95 49 :=
  ⟨(base95_49, tail95_49),(633864, 114743888, 39117288, 24731567336),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c317_95_49 : Capacity 317 95 49 :=
  ⟨(base95_49, tail95_49),(636216, 115489472, 39265856, 24967917464),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c320_95_49 : Capacity 320 95 49 :=
  ⟨(base95_49, tail95_49),(643272, 117740336, 39711560, 25685947784),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c341_95_49 : Capacity 341 95 49 :=
  ⟨(base95_49, tail95_49),(692664, 134089088, 42831488, 31099195736),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c351_95_49 : Capacity 351 95 49 :=
  ⟨(base95_49, tail95_49),(716184, 142238768, 44317168, 33923253896),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c352_95_49 : Capacity 352 95 49 :=
  ⟨(base95_49, tail95_49),(718536, 143066672, 44465736, 34214676104),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c353_95_49 : Capacity 353 95 49 :=
  ⟨(base95_49, tail95_49),(720888, 143896928, 44614304, 34507756472),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c354_95_49 : Capacity 354 95 49 :=
  ⟨(base95_49, tail95_49),(723240, 144729536, 44762872, 34802499704),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c355_95_49 : Capacity 355 95 49 :=
  ⟨(base95_49, tail95_49),(725592, 145564496, 44911440, 35098910504),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c357_95_49 : Capacity 357 95 49 :=
  ⟨(base95_49, tail95_49),(730296, 147241472, 45208576, 35696753624),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
def c360_95_49 : Capacity 360 95 49 :=
  ⟨(base95_49, tail95_49),(737352, 149774576, 45654280, 36606142664),ranks95_49,
    statsWU_of_cached (by decide) start95_49 plate95_49 (by decide +kernel),by decide⟩
private def base139_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4967 10001 15104) (quad 25168 35365 45696 60980)) (n (quad 76460 92136 112754 133628) (quad 154757 180814 207184 233865))) (n (n (quad 265457 297416 329739 366953) (quad 404585 442631 485545 528925)) (n (quad 572766 621449 670643 720342) (quad 774854 829919 885530 945922)))) (n (n (n (quad 1006906 1068474 1134788 1201730) (quad 1269291 1341560 1414490 1488071)) (n (quad 1566319 1645258 1724877 1809119) (quad 1894079 1979745 2069987 2160971))) (n (n (quad 2252684 2348923 2445925 2543676) (quad 2645900 2748905 2852676 2960864)) (n (quad 3069848 3179612 3293734 3408664) (quad 3524385 3644402 3765236 3886869))))) (n (n (n (n (quad 4012733 4139420 4266911 4398565) (quad 4531045 4664331 4801710 4939916)) (n (quad 5078930 5221965 5365829 5510500) (quad 5659122 5808572 5958831 6112968))) (n (n (quad 6267935 6423710 6583293 6743705) (quad 6904927 7069884 7235672 7402269)) (n (quad 7572531 7743623 7915526 8091021) (quad 8267348 8444485 8625144 8806634)))) (n (n (n (quad 8988936 9174687 9361271 9548666) (quad 9739440 9931046 10123465 10319190)) (n (quad 10515749 10713120 10913727 11115167) (quad 11317421 11522838 11729090 11936155))) (n (n (quad 12146313 12357305 12569112 12783939) (quad 12999602 13216079 13435506 13655768)) (n (quad 13876846 14100801 14325593 14551200) (quad 14779614 15008864 15238931 15471732)))))) (n (n (n (n (n (quad 15705371 15939826 16176945 16414901) (quad 16653675 16895040 17137244 17380265)) (n (quad 17625807 17872187 18119386 18369033) (quad 18619520 18870825 19124508 19379030))) (n (n (quad 19634372 19892019 20150507 20409814) (quad 20671356 20933738 21196941 21462306)) (n (quad 21728513 21995540 22264659 22534619) (quad 22805401 23078202 23351846 23626311)))) (n (n (n (quad 23902725 24179981 24458060 24738015) (quad 25018814 25300435 25583862 25868132)) (n (quad 26153226 26440053 26727725 27016220) (quad 27306378 27597380 27889207 28182624))) (n (n (quad 28476887 28771974 29068581 29366033) (quad 29664311 29964036 30264608 30566005)) (n (quad 30868779 31172399 31476846 31782597) (quad 32089196 32396621 32705280 33014786))))) (n (n (n (n (quad 33325120 33636615 33948959 34262130) (quad 34576392 34891502 35207441 35524398)) (n (quad 35842205 36160840 36480423 36800855) (quad 37122117 37444254 37767242 38091059))) (n (n (quad 38415681 38741154 39067386 39394423) (quad 39722242 40050820 40380135 40710165)) (n (quad 41040888 41372283 41704329 42037005) (quad 42370291 42704167 43038613 43373610)))) (n (n (n (quad 43709139 44045181 44381718 44718732) (quad 45056205 45394120 45732460 46071208)) (n (quad 46410348 46749864 47089740 47429961) (quad 47770512 48111378 48452545 48793999))) (n (n (quad 49135726 49477713 49819947 50162415) (quad 50505105 50848005 51191103 51534388)) (n (quad 51877849 52221475 52565256 52909182) (quad 53253243 53597430 53941734 54286146))))))) (n (n (n (n (n (n (quad 54630658 54975262 55319950 55664715) (quad 56009550 56354448 56699403 57044409)) (n (quad 57389460 57734551 58079677 58424833) (quad 58770015 59115219 59460441 59805678))) (n (n (quad 60150927 60496185 60841450 61186720) (quad 61531993 61877268 62222544 62567820)) (quadraticTree 3 62913096 345276 0))) (quadraticTree 5 65675304 345276 0)) (quadraticTree 6 76724136 345276 0)) (quadraticTree 7 98821800 345276 0))) (quadraticTree 9 143017128 345276 0))
private def tail139_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383249 404847)) (n (quad 427342 450759 475120 500450) (quad 526771 554108 582483 611921))) (n (n (quad 642444 674077 706842 740764) (quad 775865 812170 849701 888483)) (n (quad 928538 969891 1012564 1056582) (quad 1101967 1148744 1196935 1246565)))) (n (n (n (quad 1297656 1350233 1404318 1459936) (quad 1517109 1575862 1636217 1698199)) (n (quad 1761830 1827135 1894136 1962858) (quad 2033323 2105556 2179579 2255417))) (n (n (quad 2333092 2412629 2494050 2577380) (quad 2662641 2749858 2839053 2930251)) (n (quad 3023474 3118747 3216092 3315534) (quad 3417095 3520800 3626671 3734733)))))) (n (n (n (n (n (quad 3845008 3957521 4072294 4189352) (quad 4308717 4430414 4554465 4680895)) (n (quad 4809726 4940983 5074688 5210866) (quad 5349539 5490732 5634467 5780769))) (n (n (quad 5929660 6081165 6235306 6392108) (quad 6551593 6713786 6878709 7046387)) (n (quad 7216842 7390099 7566180 7745110) (quad 7926911 8111608 8299223 8489781)))) (n (n (n (quad 8683304 8879817 9079342 9281904) (quad 9487525 9696230 9908041 10122983)) (n (quad 10341078 10562351 10786824 11014522) (quad 11245467 11479684 11717195 11958025))) (n (n (quad 12202196 12449733 12700658 12954996) (quad 13212769 13474002 13738717 14006939)) (n (quad 14278690 14553995 14832876 15115358) (quad 15401463 15691216 15984639 16281757))))) (n (n (n (n (quad 16582592 16887169 17195510 17507640) (quad 17823581 18143358 18466993 18794511)) (n (quad 19125934 19461287 19800592 20143874) (quad 20491155 20842460 21197811 21557233))) (n (n (quad 21920748 22288380 22660152 23036087) (quad 23416208 23800538 24189099 24581913)) (n (quad 24979002 25380387 25786089 26196129) (quad 26610527 27029303 27452477 27880068)))) (n (n (n (quad 28312095 28748577 29189532 29634978) (quad 30084933 30539414 30998438 31462022)) (n (quad 31930182 32402934 32880294 33362277) (quad 33848898 34340172 34836113 35336735))) (n (n (quad 35842052 36352077 36866823 37386303) (quad 37910529 38439513 38973267 39511802)) (n (quad 40055129 40603259 41156202 41713968) (quad 42276567 42844008 43416300 43993452))))))) (n (n (n (n (n (n (quad 44575472 45162368 45754148 46350819) (quad 46952388 47558862 48170247 48786549)) (n (quad 49407774 50033927 50665013 51301037) (quad 51942003 52587915 53238777 53894592))) (n (n (quad 54555363 55221093 55891784 56567438) (quad 57248057 57933642 58624194 59319714)) (quadraticTree 3 60020202 705456 4968))) (quadraticTree 5 65802954 745200 4968)) (quadraticTree 6 92113482 904176 4968)) (quadraticTree 7 159996234 1222128 4968))) (quadraticTree 9 356808522 1858032 4968))
private theorem ranks139_68 : buildWUTables 139 68 = (base139_68, tail139_68) := by decide +kernel
private theorem start139_68 : tailBase 139 68 = (345276, 33764184, 27815234, 3571492716) := by decide +kernel
private theorem plate139_68 : tailPlate 139 68 = (4968, 459448) := by decide +kernel
def c402_139_68 : Capacity 402 139 68 :=
  ⟨(base139_68, tail139_68),(1656828, 388539000, 149109506, 107155465164),ranks139_68,
    statsWU_of_cached (by decide) start139_68 plate139_68 (by decide +kernel),by decide⟩

end
end Koala7049
