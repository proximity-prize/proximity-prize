import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAIT:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,11,12,1,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,4446844421,0,0⟩⟩
private theorem uBGm : Valid uAIT /\ Priced uAIT :=
  ub9 uAIT (by decide +kernel) (ub8 uAIT ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQn:Covers 10 8 11 12 1 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIT uBGm.1 uBGm.2
def uAIU:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,11,12,1,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGn : Valid uAIU /\ Priced uAIU :=
  ub9 uAIU (by decide +kernel) (ub8 uAIU ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQo:Covers 10 8 11 12 1 (1626339697/134217600) (783/64):=
  cover_leaf uAIU uBGn.1 uBGn.2
theorem uDQm:Covers 10 8 11 12 1 (12582898/1048575) (783/64):= (join uDQn uDQo)
def uAIV:Plan:=⟨(783/64),(12649/1024),2,10,10,8,11,12,1,97284699,12952564,909844792,10000000000,35244444486656,(1/1000),⟨14467593,0,4822531,0,26101948,31888985,0,482253⟩⟩
private theorem uBGo : Valid uAIV /\ Priced uAIV :=
  ub9 uAIV (by decide +kernel) (ub8 uAIV ⟨0,0,31888984,0,26101948⟩ ⟨4822531,0,27066453,0,26101948⟩ (by decide +kernel))
theorem uDQq:Covers 10 8 11 12 1 (783/64) (12649/1024):=
  cover_leaf uAIV uBGo.1 uBGo.2
def uAIW:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,11,12,1,97036891,13076468,909844792,10000000000,35244444486656,(1/1000),⟨14467593,0,4822531,0,26101948,31888985,0,482253⟩⟩
private theorem uBGp : Valid uAIW /\ Priced uAIW :=
  ub9 uAIW (by decide +kernel) (ub8 uAIW ⟨0,0,31888984,0,26101948⟩ ⟨4822531,0,27066453,0,26101948⟩ (by decide +kernel))
theorem uDQr:Covers 10 8 11 12 1 (12649/1024) (6385/512):=
  cover_leaf uAIW uBGp.1 uBGp.2
theorem uDQp:Covers 10 8 11 12 1 (783/64) (6385/512):= (join uDQq uDQr)
def uAIX:Plan:=⟨(6385/512),(25/2),2,10,10,8,11,12,1,96975451,13107188,909844792,10000000000,35244444486656,(1/1000),⟨14467593,0,4822531,0,26101948,31888985,0,482253⟩⟩
private theorem uBGq : Valid uAIX /\ Priced uAIX :=
  ub9 uAIX (by decide +kernel) (ub8 uAIX ⟨0,0,31888984,0,26101948⟩ ⟨4822531,0,27066453,0,26101948⟩ (by decide +kernel))
theorem uDQs:Covers 10 8 11 12 1 (6385/512) (25/2):=
  cover_leaf uAIX uBGq.1 uBGq.2
theorem uBiM:Covers 10 8 11 12 1 (12582898/1048575) (25/2):= (join uDQm (join uDQp uDQs))
def uAIY:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,10,11,12,1,97778269,12705779,913258847,10000000000,35240999995392,(1/1000),⟨3472222,0,3472222,0,26204427,4447712476,0,434028⟩⟩
private theorem uBGr : Valid uAIY /\ Priced uAIY :=
  ub9 uAIY (by decide +kernel) (ub8 uAIY ⟨0,0,31412763,0,26204427⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQu:Covers 10 10 11 12 1 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIY uBGr.1 uBGr.2
def uAIZ:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,10,11,12,1,97532507,12828660,913258847,10000000000,35240999995392,(1/1000),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem uBGs : Valid uAIZ /\ Priced uAIZ :=
  ub9 uAIZ (by decide +kernel) (ub8 uAIZ ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQv:Covers 10 10 11 12 1 (1626339697/134217600) (783/64):=
  cover_leaf uAIZ uBGs.1 uBGs.2
theorem uDQt:Covers 10 10 11 12 1 (12582898/1048575) (783/64):= (join uDQu uDQv)
def uAIa:Plan:=⟨(783/64),(12649/1024),2,10,10,10,11,12,1,97284699,12952564,909844792,10000000000,35240999995392,(1/1000),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem uBGt : Valid uAIa /\ Priced uAIa :=
  ub9 uAIa (by decide +kernel) (ub8 uAIa ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQx:Covers 10 10 11 12 1 (783/64) (12649/1024):=
  cover_leaf uAIa uBGt.1 uBGt.2
def uAIb:Plan:=⟨(12649/1024),(6385/512),2,10,10,10,11,12,1,97036891,13076468,909844792,10000000000,35240999995392,(1/1000),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem uBGu : Valid uAIb /\ Priced uAIb :=
  ub9 uAIb (by decide +kernel) (ub8 uAIb ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQy:Covers 10 10 11 12 1 (12649/1024) (6385/512):=
  cover_leaf uAIb uBGu.1 uBGu.2
theorem uDQw:Covers 10 10 11 12 1 (783/64) (6385/512):= (join uDQx uDQy)
def uAIc:Plan:=⟨(6385/512),(25/2),2,10,10,10,11,12,1,96975451,13107188,909844792,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBGv : Valid uAIc /\ Priced uAIc :=
  ub9 uAIc (by decide +kernel) (ub8 uAIc ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDQz:Covers 10 10 11 12 1 (6385/512) (25/2):=
  cover_leaf uAIc uBGv.1 uBGv.2
theorem uBiN:Covers 10 10 11 12 1 (12582898/1048575) (25/2):= (join uDQt (join uDQw uDQz))
def uAId:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,6,8,10,1,102023769,10583029,941522201,10000000000,35239374998848,(1/1000),⟨2995334201,426974826,429144965,0,25531046,3255208,27701185,542535⟩⟩
private theorem uBGw : Valid uAId /\ Priced uAId :=
  ub9 uAId (by decide +kernel) (ub8 uAId ⟨0,0,3255208,27701185,25531043⟩ ⟨429144965,0,3255208,25531049,25531046⟩ (by decide +kernel))
theorem uDQ1:Covers 8 6 8 10 1 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAId uBGw.1 uBGw.2
def uAIe:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,6,8,10,1,101829207,10680310,941522201,10000000000,35239374998848,(1/1000),⟨2995334201,426974826,429144965,0,25531046,3255208,27701185,542535⟩⟩
private theorem uBGx : Valid uAIe /\ Priced uAIe :=
  ub9 uAIe (by decide +kernel) (ub8 uAIe ⟨0,0,3255208,27701185,25531043⟩ ⟨429144965,0,3255208,25531049,25531046⟩ (by decide +kernel))
theorem uDQ2:Covers 8 6 8 10 1 (10837021601/1073740800) (5215/512):=
  cover_leaf uAIe uBGx.1 uBGx.2
theorem uDQ0:Covers 8 6 8 10 1 (10485748/1048575) (5215/512):= (join uDQ1 uDQ2)
def uAIf:Plan:=⟨(5215/512),(5263/512),2,10,8,6,8,10,1,101632599,10778614,937893981,10000000000,35239374998848,(1/1000),⟨2995334201,426974826,429144965,0,25531046,3255208,27701185,542535⟩⟩
private theorem uBGy : Valid uAIf /\ Priced uAIf :=
  ub9 uAIf (by decide +kernel) (ub8 uAIf ⟨0,0,3255208,27701185,25531043⟩ ⟨429144965,0,3255208,25531049,25531046⟩ (by decide +kernel))
theorem uDQ4:Covers 8 6 8 10 1 (5215/512) (5263/512):=
  cover_leaf uAIf uBGy.1 uBGy.2
def uAIg:Plan:=⟨(5263/512),(5311/512),2,10,8,6,8,10,1,101435991,10876918,937893981,10000000000,35238124999360,(1/1000),⟨2988823785,426974826,426974826,0,25531046,5425347,25531046,542535⟩⟩
private theorem uBGz : Valid uAIg /\ Priced uAIg :=
  ub9 uAIg (by decide +kernel) (ub8 uAIg ⟨0,0,5425347,25531046,25531043⟩ ⟨426974826,0,5425347,25531046,25531043⟩ (by decide +kernel))
theorem uDQ5:Covers 8 6 8 10 1 (5263/512) (5311/512):=
  cover_leaf uAIg uBGz.1 uBGz.2
theorem uDQ3:Covers 8 6 8 10 1 (5215/512) (5311/512):= (join uDQ4 uDQ5)
def uAIh:Plan:=⟨(5311/512),(21/2),2,10,8,6,8,10,1,101169751,11010038,937893981,10000000000,35205138885376,(1/1000),⟨2851683063,407383295,407383295,0,0,20495756,0,2049576⟩⟩
private theorem uBG0 : Valid uAIh /\ Priced uAIh :=
  ub9 uAIh (by decide +kernel) (ub8 uAIh ⟨0,0,20495756,0,0⟩ ⟨407383295,0,20495756,0,0⟩ (by decide +kernel))
theorem uDQ6:Covers 8 6 8 10 1 (5311/512) (21/2):=
  cover_leaf uAIh uBG0.1 uBG0.2
theorem uBiO:Covers 8 6 8 10 1 (10485748/1048575) (21/2):= (join uDQ0 (join uDQ3 uDQ6))
def uAIi:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,6,9,10,1,102023769,10583029,941522201,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,4363482692,0,542535⟩⟩
private theorem uBG1 : Valid uAIi /\ Priced uAIi :=
  ub9 uAIi (by decide +kernel) (ub8 uAIi ⟨0,0,30956396,0,25531046⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDQ8:Covers 8 6 9 10 1 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAIi uBG1.1 uBG1.2
def uAIj:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,6,9,10,1,101829207,10680310,941522201,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG2 : Valid uAIj /\ Priced uAIj :=
  ub9 uAIj (by decide +kernel) (ub8 uAIj ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDQ9:Covers 8 6 9 10 1 (10837021601/1073740800) (5215/512):=
  cover_leaf uAIj uBG2.1 uBG2.2
theorem uDQ7:Covers 8 6 9 10 1 (10485748/1048575) (5215/512):= (join uDQ8 uDQ9)
def uAIk:Plan:=⟨(5215/512),(5263/512),2,10,8,6,9,10,1,101632599,10778614,937893981,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG3 : Valid uAIk /\ Priced uAIk :=
  ub9 uAIk (by decide +kernel) (ub8 uAIk ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDRB:Covers 8 6 9 10 1 (5215/512) (5263/512):=
  cover_leaf uAIk uBG3.1 uBG3.2
def uAIl:Plan:=⟨(5263/512),(5311/512),2,10,8,6,9,10,1,101435991,10876918,937893981,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG4 : Valid uAIl /\ Priced uAIl :=
  ub9 uAIl (by decide +kernel) (ub8 uAIl ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDRC:Covers 8 6 9 10 1 (5263/512) (5311/512):=
  cover_leaf uAIl uBG4.1 uBG4.2
theorem uDRA:Covers 8 6 9 10 1 (5215/512) (5311/512):= (join uDRB uDRC)
def uAIm:Plan:=⟨(5311/512),(1051/100),2,10,8,6,9,10,1,101148779,11020524,934293618,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG5 : Valid uAIm /\ Priced uAIm :=
  ub9 uAIm (by decide +kernel) (ub8 uAIm ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDRD:Covers 8 6 9 10 1 (5311/512) (1051/100):=
  cover_leaf uAIm uBG5.1 uBG5.2
theorem uBiP:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):= (join uDQ7 (join uDRA uDRD))
def uAIn:Plan:=⟨(6291448/1048575),(6527378351/1073740800),2,5,4,4,5,6,0,80906241,6374393,1312040682,10000000000,19162000027136,(1/1000),⟨255208333,0,255208333,0,614390432,3461827344,0,42534722⟩⟩
private theorem uBG6 : Valid uAIn /\ Priced uAIn :=
  ub9 uAIn (by decide +kernel) (ub8 uAIn ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRF:Covers 4 4 5 6 0 (6291448/1048575) (6527378351/1073740800):=
  cover_leaf uAIn uBG6.1 uBG6.2
def uAIo:Plan:=⟨(6527378351/1073740800),(3153/512),2,5,4,4,5,6,0,80740351,6457338,1305005607,10000000000,19162000027136,(1/1000),⟨255208333,0,255208333,0,614390432,869598765,0,42534722⟩⟩
private theorem uBG7 : Valid uAIo /\ Priced uAIo :=
  ub9 uAIo (by decide +kernel) (ub8 uAIo ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRG:Covers 4 4 5 6 0 (6527378351/1073740800) (3153/512):=
  cover_leaf uAIo uBG7.1 uBG7.2
theorem uDRE:Covers 4 4 5 6 0 (6291448/1048575) (3153/512):= (join uDRF uDRG)
def uAIq:Plan:=⟨(3153/512),(3187/512),2,5,4,4,5,6,0,80601087,6526970,1305005607,10000000000,19162000027136,(1/1000),⟨255208333,0,255208333,0,614390432,869598765,0,42534722⟩⟩
private theorem uBG9 : Valid uAIq /\ Priced uAIq :=
  ub9 uAIq (by decide +kernel) (ub8 uAIq ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRJ:Covers 4 4 5 6 0 (3153/512) (3187/512):=
  cover_leaf uAIq uBG9.1 uBG9.2
def uAIr:Plan:=⟨(3187/512),(3221/512),2,5,4,4,5,6,0,80461823,6596602,1305005607,10000000000,19162000027136,(1/1000),⟨255208333,0,255208333,0,614390432,869598765,0,42534722⟩⟩
private theorem uBHA : Valid uAIr /\ Priced uAIr :=
  ub9 uAIr (by decide +kernel) (ub8 uAIr ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRK:Covers 4 4 5 6 0 (3187/512) (3221/512):=
  cover_leaf uAIr uBHA.1 uBHA.2
theorem uDRI:Covers 4 4 5 6 0 (3153/512) (3221/512):= (join uDRJ uDRK)
def uAIs:Plan:=⟨(3221/512),(6513/1024),2,10,4,4,5,6,0,109851215,6669306,999521564,10000000000,33562000000000,(1/1000),⟨515625000,0,515625000,0,0,515625000,0,85937500⟩⟩
private theorem uBHB : Valid uAIs /\ Priced uAIs :=
  ub9 uAIs (by decide +kernel) (ub8 uAIs ⟨0,0,515625000,0,0⟩ ⟨515625000,0,0,0,0⟩ (by decide +kernel))
theorem uDRM:Covers 4 4 5 6 0 (3221/512) (6513/1024):=
  cover_leaf uAIs uBHB.1 uBHB.2
def uAIt:Plan:=⟨(6513/1024),(823/128),2,10,4,4,5,6,0,109705807,6742010,999521564,10000000000,33562000000000,(1/1000),⟨515625000,0,515625000,0,0,515625000,0,85937500⟩⟩
private theorem uBHC : Valid uAIt /\ Priced uAIt :=
  ub9 uAIt (by decide +kernel) (ub8 uAIt ⟨0,0,515625000,0,0⟩ ⟨515625000,0,0,0,0⟩ (by decide +kernel))
theorem uDRN:Covers 4 4 5 6 0 (6513/1024) (823/128):=
  cover_leaf uAIt uBHC.1 uBHC.2
theorem uDRL:Covers 4 4 5 6 0 (3221/512) (823/128):= (join uDRM uDRN)
def uAIu:Plan:=⟨(823/128),(3331/512),2,10,4,4,5,6,0,109546063,6821882,999521564,10000000000,33562000000000,(1/1000),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHD : Valid uAIu /\ Priced uAIu :=
  ub9 uAIu (by decide +kernel) (ub8 uAIu ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRP:Covers 4 4 5 6 0 (823/128) (3331/512):=
  cover_leaf uAIu uBHD.1 uBHD.2
def uAIv:Plan:=⟨(3331/512),(1685/256),2,10,4,4,5,6,0,109386319,6901754,995433538,10000000000,33562000000000,(1/1000),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHE : Valid uAIv /\ Priced uAIv :=
  ub9 uAIv (by decide +kernel) (ub8 uAIv ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRQ:Covers 4 4 5 6 0 (3331/512) (1685/256):=
  cover_leaf uAIv uBHE.1 uBHE.2
theorem uDRO:Covers 4 4 5 6 0 (823/128) (1685/256):= (join uDRP uDRQ)
def uAIw:Plan:=⟨(1685/256),(6825/1024),2,10,4,4,5,6,0,109212239,6988794,995433538,10000000000,33562000000000,(1/1000),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHF : Valid uAIw /\ Priced uAIw :=
  ub9 uAIw (by decide +kernel) (ub8 uAIw ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRS:Covers 4 4 5 6 0 (1685/256) (6825/1024):=
  cover_leaf uAIw uBHF.1 uBHF.2
def uAIx:Plan:=⟨(6825/1024),(3455/512),2,10,4,4,5,6,0,109038159,7075834,995433538,10000000000,33562000000000,(1/1000),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHG : Valid uAIx /\ Priced uAIx :=
  ub9 uAIx (by decide +kernel) (ub8 uAIx ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRT:Covers 4 4 5 6 0 (6825/1024) (3455/512):=
  cover_leaf uAIx uBHG.1 uBHG.2
theorem uDRR:Covers 4 4 5 6 0 (1685/256) (3455/512):= (join uDRS uDRT)
def uAIy:Plan:=⟨(3455/512),(7019/1024),1,10,4,4,5,6,0,89849223,7187450,1161735215,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHH : Valid uAIy /\ Priced uAIy :=
  ub9 uAIy (by decide +kernel) (ub8 uAIy ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRV:Covers 4 4 5 6 0 (3455/512) (7019/1024):=
  cover_leaf uAIy uBHH.1 uBHH.2
def uAIz:Plan:=⟨(7019/1024),(891/128),1,10,4,4,5,6,0,89737607,7299066,1161735215,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHI : Valid uAIz /\ Priced uAIz :=
  ub9 uAIz (by decide +kernel) (ub8 uAIz ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRW:Covers 4 4 5 6 0 (7019/1024) (891/128):=
  cover_leaf uAIz uBHI.1 uBHI.2
theorem uDRU:Covers 4 4 5 6 0 (3455/512) (891/128):= (join uDRV uDRW)
def uAI0:Plan:=⟨(891/128),(1821/256),1,10,4,4,5,6,0,89577864,7458809,1156216279,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHJ : Valid uAI0 /\ Priced uAI0 :=
  ub9 uAI0 (by decide +kernel) (ub8 uAI0 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRY:Covers 4 4 5 6 0 (891/128) (1821/256):=
  cover_leaf uAI0 uBHJ.1 uBHJ.2
def uAI1:Plan:=⟨(1821/256),(465/64),1,10,4,4,5,6,0,89418120,7618553,1150749532,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHK : Valid uAI1 /\ Priced uAI1 :=
  ub9 uAI1 (by decide +kernel) (ub8 uAI1 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRZ:Covers 4 4 5 6 0 (1821/256) (465/64):=
  cover_leaf uAI1 uBHK.1 uBHK.2
theorem uDRX:Covers 4 4 5 6 0 (891/128) (465/64):= (join uDRY uDRZ)
def uAI2:Plan:=⟨(465/64),(7657/1024),1,10,4,4,5,6,0,89195912,7840761,1145334236,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHL : Valid uAI2 /\ Priced uAI2 :=
  ub9 uAI2 (by decide +kernel) (ub8 uAI2 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRb:Covers 4 4 5 6 0 (465/64) (7657/1024):=
  cover_leaf uAI2 uBHL.1 uBHL.2
def uAI3:Plan:=⟨(7657/1024),(3937/512),1,10,4,4,5,6,0,88973704,8062969,1134655122,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHM : Valid uAI3 /\ Priced uAI3 :=
  ub9 uAI3 (by decide +kernel) (ub8 uAI3 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRc:Covers 4 4 5 6 0 (7657/1024) (3937/512):=
  cover_leaf uAI3 uBHM.1 uBHM.2
theorem uDRa:Covers 4 4 5 6 0 (465/64) (3937/512):= (join uDRb uDRc)
def uAI4:Plan:=⟨(3937/512),(4085/512),1,10,4,4,5,6,0,88670600,8366073,1129389897,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHN : Valid uAI4 /\ Priced uAI4 :=
  ub9 uAI4 (by decide +kernel) (ub8 uAI4 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRe:Covers 4 4 5 6 0 (3937/512) (4085/512):=
  cover_leaf uAI4 uBHN.1 uBHN.2
def uAI5:Plan:=⟨(4085/512),(4233/512),1,10,4,4,5,6,0,88367497,8669176,1119004695,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHO : Valid uAI5 /\ Priced uAI5 :=
  ub9 uAI5 (by decide +kernel) (ub8 uAI5 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRf:Covers 4 4 5 6 0 (4085/512) (4233/512):=
  cover_leaf uAI5 uBHO.1 uBHO.2
theorem uDRd:Covers 4 4 5 6 0 (3937/512) (4233/512):= (join uDRe uDRf)
def uAI6:Plan:=⟨(4233/512),(4427/512),1,10,4,4,5,6,0,87970185,9066488,1108808746,10000000000,22774000000768,(1/1000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHP : Valid uAI6 /\ Priced uAI6 :=
  ub9 uAI6 (by decide +kernel) (ub8 uAI6 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRh:Covers 4 4 5 6 0 (4233/512) (4427/512):=
  cover_leaf uAI6 uBHP.1 uBHP.2
def uAI7:Plan:=⟨(4427/512),(4621/512),1,10,4,4,5,6,0,87572874,9463799,1093858505,10000000000,23194000002816,(1/1000),⟨0,0,0,0,0,901041667,0,150173611⟩⟩
private theorem uBHQ : Valid uAI7 /\ Priced uAI7 :=
  ub9 uAI7 (by decide +kernel) (ub8 uAI7 ⟨0,0,901041666,0,0⟩ ⟨0,0,901041666,0,0⟩ (by decide +kernel))
theorem uDRi:Covers 4 4 5 6 0 (4427/512) (4621/512):=
  cover_leaf uAI7 uBHQ.1 uBHQ.2
theorem uDRg:Covers 4 4 5 6 0 (4233/512) (4621/512):= (join uDRh uDRi)
def uAIp:Plan:=⟨(4621/512),(151/16),1,10,4,4,5,6,0,87140746,9895927,1084113656,10000000000,23194000002816,(1/1000),⟨0,0,0,0,0,901041667,0,150173611⟩⟩
private theorem uBG8 : Valid uAIp /\ Priced uAIp :=
  ub9 uAIp (by decide +kernel) (ub8 uAIp ⟨0,0,901041666,0,0⟩ ⟨0,0,901041666,0,0⟩ (by decide +kernel))
theorem uDRH:Covers 4 4 5 6 0 (4621/512) (151/16):=
  cover_leaf uAIp uBG8.1 uBG8.2
theorem uBiQ:Covers 4 4 5 6 0 (6291448/1048575) (151/16):= (join (join (join uDRE uDRI) (join uDRL (join uDRO uDRR))) (join (join uDRU (join uDRX uDRa)) (join uDRd (join uDRg uDRH))))
def uAI8:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,4,10,12,0,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHR : Valid uAI8 /\ Priced uAI8 :=
  ub9 uAI8 (by decide +kernel) (ub8 uAI8 ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRk:Covers 10 4 10 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAI8 uBHR.1 uBHR.2
def uAI9:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,4,10,12,0,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHS : Valid uAI9 /\ Priced uAI9 :=
  ub9 uAI9 (by decide +kernel) (ub8 uAI9 ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRl:Covers 10 4 10 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAI9 uBHS.1 uBHS.2
theorem uDRj:Covers 10 4 10 12 0 (12582898/1048575) (783/64):= (join uDRk uDRl)
def uAJA:Plan:=⟨(783/64),(12649/1024),2,10,10,4,10,12,0,97284699,12952564,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHT : Valid uAJA /\ Priced uAJA :=
  ub9 uAJA (by decide +kernel) (ub8 uAJA ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRn:Covers 10 4 10 12 0 (783/64) (12649/1024):=
  cover_leaf uAJA uBHT.1 uBHT.2
def uAJB:Plan:=⟨(12649/1024),(6385/512),2,10,10,4,10,12,0,97036891,13076468,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHU : Valid uAJB /\ Priced uAJB :=
  ub9 uAJB (by decide +kernel) (ub8 uAJB ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRo:Covers 10 4 10 12 0 (12649/1024) (6385/512):=
  cover_leaf uAJB uBHU.1 uBHU.2
theorem uDRm:Covers 10 4 10 12 0 (783/64) (6385/512):= (join uDRn uDRo)
def uAJC:Plan:=⟨(6385/512),(25/2),2,10,10,4,10,12,0,96975451,13107188,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHV : Valid uAJC /\ Priced uAJC :=
  ub9 uAJC (by decide +kernel) (ub8 uAJC ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRp:Covers 10 4 10 12 0 (6385/512) (25/2):=
  cover_leaf uAJC uBHV.1 uBHV.2
theorem uBiR:Covers 10 4 10 12 0 (12582898/1048575) (25/2):= (join uDRj (join uDRm uDRp))
def uAJD:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,4,11,12,0,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,4446844421,0,0⟩⟩
private theorem uBHW : Valid uAJD /\ Priced uAJD :=
  ub9 uAJD (by decide +kernel) (ub8 uAJD ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRr:Covers 10 4 11 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAJD uBHW.1 uBHW.2
def uAJE:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,4,11,12,0,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHX : Valid uAJE /\ Priced uAJE :=
  ub9 uAJE (by decide +kernel) (ub8 uAJE ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRs:Covers 10 4 11 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAJE uBHX.1 uBHX.2
theorem uDRq:Covers 10 4 11 12 0 (12582898/1048575) (783/64):= (join uDRr uDRs)
def uAJF:Plan:=⟨(783/64),(12649/1024),2,10,10,4,11,12,0,97284699,12952564,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHY : Valid uAJF /\ Priced uAJF :=
  ub9 uAJF (by decide +kernel) (ub8 uAJF ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRu:Covers 10 4 11 12 0 (783/64) (12649/1024):=
  cover_leaf uAJF uBHY.1 uBHY.2
def uAJG:Plan:=⟨(12649/1024),(6385/512),2,10,10,4,11,12,0,97036891,13076468,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHZ : Valid uAJG /\ Priced uAJG :=
  ub9 uAJG (by decide +kernel) (ub8 uAJG ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRv:Covers 10 4 11 12 0 (12649/1024) (6385/512):=
  cover_leaf uAJG uBHZ.1 uBHZ.2
theorem uDRt:Covers 10 4 11 12 0 (783/64) (6385/512):= (join uDRu uDRv)
def uAJH:Plan:=⟨(6385/512),(25/2),2,10,10,4,11,12,0,96975451,13107188,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHa : Valid uAJH /\ Priced uAJH :=
  ub9 uAJH (by decide +kernel) (ub8 uAJH ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRw:Covers 10 4 11 12 0 (6385/512) (25/2):=
  cover_leaf uAJH uBHa.1 uBHa.2
theorem uBiS:Covers 10 4 11 12 0 (12582898/1048575) (25/2):= (join uDRq (join uDRt uDRw))
def uAJI:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,4,9,12,0,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHb : Valid uAJI /\ Priced uAJI :=
  ub9 uAJI (by decide +kernel) (ub8 uAJI ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRy:Covers 10 4 9 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAJI uBHb.1 uBHb.2
def uAJJ:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,4,9,12,0,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHc : Valid uAJJ /\ Priced uAJJ :=
  ub9 uAJJ (by decide +kernel) (ub8 uAJJ ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRz:Covers 10 4 9 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAJJ uBHc.1 uBHc.2
theorem uDRx:Covers 10 4 9 12 0 (12582898/1048575) (783/64):= (join uDRy uDRz)
def uAJK:Plan:=⟨(783/64),(12649/1024),2,10,10,4,9,12,0,97284699,12952564,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHd : Valid uAJK /\ Priced uAJK :=
  ub9 uAJK (by decide +kernel) (ub8 uAJK ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDR1:Covers 10 4 9 12 0 (783/64) (12649/1024):=
  cover_leaf uAJK uBHd.1 uBHd.2
def uAJL:Plan:=⟨(12649/1024),(6385/512),2,10,10,4,9,12,0,97036891,13076468,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHe : Valid uAJL /\ Priced uAJL :=
  ub9 uAJL (by decide +kernel) (ub8 uAJL ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDR2:Covers 10 4 9 12 0 (12649/1024) (6385/512):=
  cover_leaf uAJL uBHe.1 uBHe.2
theorem uDR0:Covers 10 4 9 12 0 (783/64) (6385/512):= (join uDR1 uDR2)
def uAJM:Plan:=⟨(6385/512),(25/2),2,10,10,4,9,12,0,96975451,13107188,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHf : Valid uAJM /\ Priced uAJM :=
  ub9 uAJM (by decide +kernel) (ub8 uAJM ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDR3:Covers 10 4 9 12 0 (6385/512) (25/2):=
  cover_leaf uAJM uBHf.1 uBHf.2
theorem uBiT:Covers 10 4 9 12 0 (12582898/1048575) (25/2):= (join uDRx (join uDR0 uDR3))
def uAJS:Plan:=⟨(7340023/1048575),(71/10),2,10,4,4,6,7,0,108300061,7444883,987356992,10000000000,33670000000000,(1/1000),⟨0,0,0,0,0,4444928419,546875000,78125000⟩⟩
private theorem uBHl : Valid uAJS /\ Priced uAJS :=
  ub9 uAJS (by decide +kernel) (ub8 uAJS ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide +kernel))
theorem uDSB:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf uAJS uBHl.1 uBHl.2
theorem uBiW:Covers 4 4 6 7 0 (7340023/1048575) (71/10):= uDSB
def uAJT:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,6,10,11,0,99920475,11634676,927175184,10000000000,35245588234560,(1/1000),⟨22467320,0,5616830,0,26304714,4619145821,0,510621⟩⟩
private theorem uBHm : Valid uAJT /\ Priced uAJT :=
  ub9 uAJT (by decide +kernel) (ub8 uAJT ⟨0,0,31921545,0,26304714⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSD:Covers 8 6 10 11 0 (11534323/1048575) (5956954063/536870400):=
  cover_leaf uAJT uBHm.1 uBHm.2
def uAJU:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,6,10,11,0,99719769,11735029,927175184,10000000000,35245588234560,(1/1000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHn : Valid uAJU /\ Priced uAJU :=
  ub9 uAJU (by decide +kernel) (ub8 uAJU ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSE:Covers 8 6 10 11 0 (5956954063/536870400) (2865/256):=
  cover_leaf uAJU uBHn.1 uBHn.2
theorem uDSC:Covers 8 6 10 11 0 (11534323/1048575) (2865/256):= (join uDSD uDSE)
def uAJV:Plan:=⟨(2865/256),(2891/256),2,10,8,6,10,11,0,99506777,11841525,923656490,10000000000,35245588234560,(1/1000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHo : Valid uAJV /\ Priced uAJV :=
  ub9 uAJV (by decide +kernel) (ub8 uAJV ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSG:Covers 8 6 10 11 0 (2865/256) (2891/256):=
  cover_leaf uAJV uBHo.1 uBHo.2
def uAJW:Plan:=⟨(2891/256),(2917/256),2,10,8,6,10,11,0,99293785,11948021,923656490,10000000000,35245588234560,(1/1000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHp : Valid uAJW /\ Priced uAJW :=
  ub9 uAJW (by decide +kernel) (ub8 uAJW ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSH:Covers 8 6 10 11 0 (2891/256) (2917/256):=
  cover_leaf uAJW uBHp.1 uBHp.2
theorem uDSF:Covers 8 6 10 11 0 (2865/256) (2917/256):= (join uDSG uDSH)
def uAJX:Plan:=⟨(2917/256),(577/50),2,10,8,6,10,11,0,98988715,12100556,920164402,10000000000,35245588234560,(1/1000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHq : Valid uAJX /\ Priced uAJX :=
  ub9 uAJX (by decide +kernel) (ub8 uAJX ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSI:Covers 8 6 10 11 0 (2917/256) (577/50):=
  cover_leaf uAJX uBHq.1 uBHq.2
theorem uBiX:Covers 8 6 10 11 0 (11534323/1048575) (577/50):= (join uDSC (join uDSF uDSI))
def uAJY:Plan:=⟨(13631473/1048575),(66/5),2,10,10,8,12,13,0,95507447,13841190,899754083,10000000000,35260000007744,(1/1000),⟨78125000,8680556,8680556,0,37522401,4265892015,0,0⟩⟩
private theorem uBHr : Valid uAJY /\ Priced uAJY :=
  ub9 uAJY (by decide +kernel) (ub8 uAJY ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDSJ:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf uAJY uBHr.1 uBHr.2
theorem uBiY:Covers 10 8 12 13 0 (13631473/1048575) (66/5):= uDSJ
def uAJZ:Plan:=⟨(25/2),(1261/100),2,10,10,10,11,12,1,96744765,13222531,906456168,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBHs : Valid uAJZ /\ Priced uAJZ :=
  ub9 uAJZ (by decide +kernel) (ub8 uAJZ ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDSK:Covers 10 10 11 12 1 (25/2) (1261/100):=
  cover_leaf uAJZ uBHs.1 uBHs.2
theorem uBiZ:Covers 10 10 11 12 1 (25/2) (1261/100):= uDSK
def uAJa:Plan:=⟨(12582898/1048575),(601/50),2,10,10,6,9,12,0,97982083,12603872,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHt : Valid uAJa /\ Priced uAJa :=
  ub9 uAJa (by decide +kernel) (ub8 uAJa ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDSL:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  cover_leaf uAJa uBHt.1 uBHt.2
theorem uBia:Covers 10 6 9 12 0 (12582898/1048575) (601/50):= uDSL
def uAJb:Plan:=⟨(8388598/1048575),(202/25),2,10,6,2,7,8,0,106244855,8472486,971590799,10000000000,34750000004032,(1/10000),⟨3537326389,316840278,750868056,0,0,4278478820,0,54253472⟩⟩
private theorem uBHu : Valid uAJb /\ Priced uAJb :=
  ub9 uAJb (by decide +kernel) (ub8 uAJb ⟨0,0,434027776,0,0⟩ ⟨750868054,0,0,0,0⟩ (by decide +kernel))
theorem uDSM:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  cover_leaf uAJb uBHu.1 uBHu.2
theorem uBib:Covers 6 2 7 8 0 (8388598/1048575) (202/25):= uDSM
def uAJc:Plan:=⟨(1051/100),(263/25),2,10,8,6,9,10,1,101127809,11031009,934293618,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBHv : Valid uAJc /\ Priced uAJc :=
  ub9 uAJc (by decide +kernel) (ub8 uAJc ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDSN:Covers 8 6 9 10 1 (1051/100) (263/25):=
  cover_leaf uAJc uBHv.1 uBHv.2
theorem uBic:Covers 8 6 9 10 1 (10510/1000) (263/25):= by rw[show (10510:ℚ)/1000=1051/100 by norm_num]; exact uDSN
def uAJd:Plan:=⟨(66/5),(1321/100),2,10,10,8,12,13,0,95486475,13851676,899754083,10000000000,35260000007744,(1/1000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBHw : Valid uAJd /\ Priced uAJd :=
  ub9 uAJd (by decide +kernel) (ub8 uAJd ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDSO:Covers 10 8 12 13 0 (66/5) (1321/100):=
  cover_leaf uAJd uBHw.1 uBHw.2
theorem uBid:Covers 10 8 12 13 0 (13200/1000) (1321/100):= by rw[show (13200:ℚ)/1000=66/5 by norm_num]; exact uDSO
def uAJe:Plan:=⟨(8388598/1048575),(403/50),2,10,6,2,6,8,0,106286797,8451515,971590799,10000000000,34750000004032,(1/1000),⟨3537326389,316840278,750868056,0,0,0,434027778,54253472⟩⟩
private theorem uBHx : Valid uAJe /\ Priced uAJe :=
  ub9 uAJe (by decide +kernel) (ub8 uAJe ⟨0,0,0,434027776,0⟩ ⟨750868054,0,0,0,0⟩ (by decide +kernel))
theorem uDSP:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  cover_leaf uAJe uBHx.1 uBHx.2
theorem uBie:Covers 6 2 6 8 0 (8388598/1048575) (403/50):= uDSP
def uAJf:Plan:=⟨(202/25),(809/100),2,10,6,2,7,8,0,106223883,8482972,971590799,10000000000,34750000004608,(1/1000),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem uBHy : Valid uAJf /\ Priced uAJf :=
  ub9 uAJf (by decide +kernel) (ub8 uAJf ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDSQ:Covers 6 2 7 8 0 (202/25) (809/100):=
  cover_leaf uAJf uBHy.1 uBHy.2
theorem uBif:Covers 6 2 7 8 0 (202/25) (809/100):= uDSQ
def uAKB:Plan:=⟨(14680048/1048575),(701/50),2,10,12,12,13,14,0,93787783,14701022,886642901,10000000000,35260000002560,(1/1000),⟨0,0,0,0,38773148,4130692308,0,0⟩⟩
private theorem uBIU : Valid uAKB /\ Priced uAKB :=
  ub9 uAKB (by decide +kernel) (ub8 uAKB ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide +kernel))
theorem uDTB:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  cover_leaf uAKB uBIU.1 uBIU.2
theorem uBig:Covers 12 12 13 14 0 (14680048/1048575) (701/50):= uDTB
def uAKC:Plan:=⟨(263/25),(527/50),2,10,8,6,9,10,1,101085865,11051981,934293618,10000000000,35241249998080,(1/1000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBIV : Valid uAKC /\ Priced uAKC :=
  ub9 uAKC (by decide +kernel) (ub8 uAKC ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDTC:Covers 8 6 9 10 1 (263/25) (527/50):=
  cover_leaf uAKC uBIV.1 uBIV.2
theorem uBih:Covers 8 6 9 10 1 (263/25) (527/50):= uDTC
def uAKD:Plan:=⟨(809/100),(81/10),2,10,6,2,7,8,0,106202911,8493458,971590799,10000000000,34750000004608,(1/1000),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem uBIW : Valid uAKD /\ Priced uAKD :=
  ub9 uAKD (by decide +kernel) (ub8 uAKD ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDTD:Covers 6 2 7 8 0 (809/100) (81/10):=
  cover_leaf uAKD uBIW.1 uBIW.2
theorem uBii:Covers 6 2 7 8 0 (809/100) (81/10):= uDTD
def uAKE:Plan:=⟨(601/50),(1203/100),2,10,10,6,9,12,0,97961111,12614358,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBIX : Valid uAKE /\ Priced uAKE :=
  ub9 uAKE (by decide +kernel) (ub8 uAKE ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDTE:Covers 10 6 9 12 0 (601/50) (1203/100):=
  cover_leaf uAKE uBIX.1 uBIX.2
theorem uBij:Covers 10 6 9 12 0 (601/50) (1203/100):= uDTE
def uAKF:Plan:=⟨(1321/100),(661/50),2,10,10,8,12,13,0,95465503,13862162,899754083,10000000000,35260000007744,(1/1000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBIY : Valid uAKF /\ Priced uAKF :=
  ub9 uAKF (by decide +kernel) (ub8 uAKF ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDTF:Covers 10 8 12 13 0 (1321/100) (661/50):=
  cover_leaf uAKF uBIY.1 uBIY.2
theorem uBik:Covers 10 8 12 13 0 (1321/100) (661/50):= uDTF
def uAKG:Plan:=⟨(1261/100),(631/50),2,10,10,10,11,12,1,96723793,13233017,906456168,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBIZ : Valid uAKG /\ Priced uAKG :=
  ub9 uAKG (by decide +kernel) (ub8 uAKG ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDTG:Covers 10 10 11 12 1 (1261/100) (631/50):=
  cover_leaf uAKG uBIZ.1 uBIZ.2
theorem uBil:Covers 10 10 11 12 1 (1261/100) (631/50):= uDTG
structure T2Profile {E:Type*} [Fintype E] (k:E->ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A<=S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))<=(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))<=(c-2)*wY+1
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAKH:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106202911,8493458,971590799,10000000000,34750000004608,(1/1000),⟨1953125000,0,434027778,0,0,0,434027778,54253472⟩⟩
private theorem uBIa : Valid uAKH /\ Priced uAKH :=
  ub9 uAKH (by decide +kernel) (ub8 uAKH ⟨0,0,0,434027776,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDTH:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf uAKH uBIa.1 uBIa.2
def extra76:Plan:=⟨(81/10),(811/100),2,10,6,2,6,8,0,106181939,8503944,971590799,10000000000,34750000004608,(1/1000),⟨1953125000,0,434027778,0,0,0,434027778,54253472⟩⟩
private theorem extra76_ok68 : Valid extra76 /\ Priced extra76 :=
  ub9 extra76 (by decide +kernel) (ub8 extra76 ⟨0,0,0,434027776,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem extra76_cover:Covers 6 2 6 8 0 (81/10) (811/100):=
  cover_leaf extra76 extra76_ok68.1 extra76_ok68.2
theorem uBim:Covers 6 2 6 8 0 (403/50) (811/100):=join uDTH extra76_cover
def uAKI:Plan:=⟨(81/10),(41771/5120),2,8,6,2,7,8,0,94266521,8554693,1065135723,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIb : Valid uAKI /\ Priced uAKI :=
  ub9 uAKI (by decide +kernel) (ub8 uAKI ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTJ:Covers 6 2 7 8 0 (81/10) (41771/5120):=
  cover_leaf uAKI uBIb.1 uBIb.2
def uAKJ:Plan:=⟨(41771/5120),(4207/512),2,8,6,2,7,8,0,94144051,8615928,1065135723,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIc : Valid uAKJ /\ Priced uAKJ :=
  ub9 uAKJ (by decide +kernel) (ub8 uAKJ ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTK:Covers 6 2 7 8 0 (41771/5120) (4207/512):=
  cover_leaf uAKJ uBIc.1 uBIc.2
theorem uDTI:Covers 6 2 7 8 0 (81/10) (4207/512):= (join uDTJ uDTK)
def uAKe:Plan:=⟨(4207/512),(4237/512),2,8,6,2,7,8,0,94021171,8677368,1065135723,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIx : Valid uAKe /\ Priced uAKe :=
  ub9 uAKe (by decide +kernel) (ub8 uAKe ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTq:Covers 6 2 7 8 0 (4207/512) (4237/512):=
  cover_leaf uAKe uBIx.1 uBIx.2
def uAKf:Plan:=⟨(4237/512),(4267/512),2,8,6,2,7,8,0,93898291,8738808,1065135723,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIy : Valid uAKf /\ Priced uAKf :=
  ub9 uAKf (by decide +kernel) (ub8 uAKf ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTr:Covers 6 2 7 8 0 (4237/512) (4267/512):=
  cover_leaf uAKf uBIy.1 uBIy.2
theorem uDTp:Covers 6 2 7 8 0 (4207/512) (4267/512):= (join uDTq uDTr)
def uAK0:Plan:=⟨(4267/512),(4297/512),2,8,6,2,7,8,0,93775411,8800248,1060494605,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJJ : Valid uAK0 /\ Priced uAK0 :=
  ub9 uAK0 (by decide +kernel) (ub8 uAK0 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUN:Covers 6 2 7 8 0 (4267/512) (4297/512):=
  cover_leaf uAK0 uBJJ.1 uBJJ.2
def uAK1:Plan:=⟨(4297/512),(4327/512),2,8,6,2,7,8,0,93652531,8861688,1060494605,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJK : Valid uAK1 /\ Priced uAK1 :=
  ub9 uAK1 (by decide +kernel) (ub8 uAK1 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUO:Covers 6 2 7 8 0 (4297/512) (4327/512):=
  cover_leaf uAK1 uBJK.1 uBJK.2
theorem uDUM:Covers 6 2 7 8 0 (4267/512) (4327/512):= (join uDUN uDUO)
def uAK3:Plan:=⟨(4327/512),(1089/128),2,8,6,2,7,8,0,93533747,8921080,1060494605,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJM : Valid uAK3 /\ Priced uAK3 :=
  ub9 uAK3 (by decide +kernel) (ub8 uAK3 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUR:Covers 6 2 7 8 0 (4327/512) (1089/128):=
  cover_leaf uAK3 uBJM.1 uBJM.2
def uAK4:Plan:=⟨(1089/128),(4385/512),2,8,6,2,7,8,0,93414963,8980472,1060494605,10000000000,28270000049664,(1/1000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJN : Valid uAK4 /\ Priced uAK4 :=
  ub9 uAK4 (by decide +kernel) (ub8 uAK4 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUS:Covers 6 2 7 8 0 (1089/128) (4385/512):=
  cover_leaf uAK4 uBJN.1 uBJN.2
theorem uDUQ:Covers 6 2 7 8 0 (4327/512) (4385/512):= (join uDUR uDUS)
def uAK5:Plan:=⟨(4385/512),(8827/1024),2,8,6,2,7,8,0,93298227,9038840,1060494605,10000000000,28330000000192,(1/1000),⟨1041666667,0,208333333,0,147569444,355902778,0,26041667⟩⟩
private theorem uBJO : Valid uAK5 /\ Priced uAK5 :=
  ub9 uAK5 (by decide +kernel) (ub8 uAK5 ⟨0,0,355902778,0,147569442⟩ ⟨208333333,0,147569447,0,147569444⟩ (by decide +kernel))
theorem uDUU:Covers 6 2 7 8 0 (4385/512) (8827/1024):=
  cover_leaf uAK5 uBJO.1 uBJO.2
def uAK6:Plan:=⟨(8827/1024),(2221/256),2,8,6,2,7,8,0,93181491,9097208,1055893757,10000000000,28330000000192,(1/1000),⟨1041666667,0,208333333,0,147569444,355902778,0,26041667⟩⟩
private theorem uBJP : Valid uAK6 /\ Priced uAK6 :=
  ub9 uAK6 (by decide +kernel) (ub8 uAK6 ⟨0,0,355902778,0,147569442⟩ ⟨208333333,0,147569447,0,147569444⟩ (by decide +kernel))
theorem uDUV:Covers 6 2 7 8 0 (8827/1024) (2221/256):=
  cover_leaf uAK6 uBJP.1 uBJP.2
theorem uDUT:Covers 6 2 7 8 0 (4385/512) (2221/256):= (join uDUU uDUV)
def uAK7:Plan:=⟨(2221/256),(4471/512),2,10,6,2,7,8,0,104876627,9156600,963895025,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJQ : Valid uAK7 /\ Priced uAK7 :=
  ub9 uAK7 (by decide +kernel) (ub8 uAK7 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUX:Covers 6 2 7 8 0 (2221/256) (4471/512):=
  cover_leaf uAK7 uBJQ.1 uBJQ.2
def uAK8:Plan:=⟨(4471/512),(1125/128),2,10,6,2,7,8,0,104757843,9215992,960092674,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJR : Valid uAK8 /\ Priced uAK8 :=
  ub9 uAK8 (by decide +kernel) (ub8 uAK8 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUY:Covers 6 2 7 8 0 (4471/512) (1125/128):=
  cover_leaf uAK8 uBJR.1 uBJR.2
theorem uDUW:Covers 6 2 7 8 0 (2221/256) (1125/128):= (join uDUX uDUY)
def uAK9:Plan:=⟨(1125/128),(1133/128),2,10,6,2,7,8,0,104626771,9281528,960092674,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJS : Valid uAK9 /\ Priced uAK9 :=
  ub9 uAK9 (by decide +kernel) (ub8 uAK9 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUa:Covers 6 2 7 8 0 (1125/128) (1133/128):=
  cover_leaf uAK9 uBJS.1 uBJS.2
def uALA:Plan:=⟨(1133/128),(1141/128),2,10,6,2,7,8,0,104495699,9347064,960092674,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJT : Valid uALA /\ Priced uALA :=
  ub9 uALA (by decide +kernel) (ub8 uALA ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUb:Covers 6 2 7 8 0 (1133/128) (1141/128):=
  cover_leaf uALA uBJT.1 uBJT.2
theorem uDUZ:Covers 6 2 7 8 0 (1125/128) (1141/128):= (join uDUa uDUb)
def uALB:Plan:=⟨(1141/128),(2299/256),2,10,6,2,7,8,0,104356435,9416696,960092674,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJU : Valid uALB /\ Priced uALB :=
  ub9 uALB (by decide +kernel) (ub8 uALB ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUd:Covers 6 2 7 8 0 (1141/128) (2299/256):=
  cover_leaf uALB uBJU.1 uBJU.2
def uALC:Plan:=⟨(2299/256),(579/64),2,10,6,2,7,8,0,104217173,9486327,956320205,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJV : Valid uALC /\ Priced uALC :=
  ub9 uALC (by decide +kernel) (ub8 uALC ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUe:Covers 6 2 7 8 0 (2299/256) (579/64):=
  cover_leaf uALC uBJV.1 uBJV.2
theorem uDUc:Covers 6 2 7 8 0 (1141/128) (579/64):= (join uDUd uDUe)
def uALD:Plan:=⟨(579/64),(1167/128),2,10,6,2,7,8,0,104069717,9560055,956320205,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJW : Valid uALD /\ Priced uALD :=
  ub9 uALD (by decide +kernel) (ub8 uALD ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUg:Covers 6 2 7 8 0 (579/64) (1167/128):=
  cover_leaf uALD uBJW.1 uBJW.2
def uALE:Plan:=⟨(1167/128),(147/16),2,10,6,2,7,8,0,103922261,9633783,956320205,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJX : Valid uALE /\ Priced uALE :=
  ub9 uALE (by decide +kernel) (ub8 uALE ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUh:Covers 6 2 7 8 0 (1167/128) (147/16):=
  cover_leaf uALE uBJX.1 uBJX.2
theorem uDUf:Covers 6 2 7 8 0 (579/64) (147/16):= (join uDUg uDUh)
def uALF:Plan:=⟨(147/16),(9485/1024),2,10,6,2,7,8,0,103764565,9712631,952577265,10000000000,35219777777664,(1/1000),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJY : Valid uALF /\ Priced uALF :=
  ub9 uALF (by decide +kernel) (ub8 uALF ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUj:Covers 6 2 7 8 0 (147/16) (9485/1024):=
  cover_leaf uALF uBJY.1 uBJY.2
def uALG:Plan:=⟨(9485/1024),(4781/512),2,10,6,2,7,8,0,103606869,9791479,952577265,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBJZ : Valid uALG /\ Priced uALG :=
  ub9 uALG (by decide +kernel) (ub8 uALG ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDUk:Covers 6 2 7 8 0 (9485/1024) (4781/512):=
  cover_leaf uALG uBJZ.1 uBJZ.2
theorem uDUi:Covers 6 2 7 8 0 (147/16) (4781/512):= (join uDUj uDUk)
def uAKK:Plan:=⟨(4781/512),(9643/1024),2,10,6,2,7,8,0,103440981,9874423,952577265,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBId : Valid uAKK /\ Priced uAKK :=
  ub9 uAKK (by decide +kernel) (ub8 uAKK ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTM:Covers 6 2 7 8 0 (4781/512) (9643/1024):=
  cover_leaf uAKK uBId.1 uBId.2
def uAKL:Plan:=⟨(9643/1024),(2431/256),2,10,6,2,7,8,0,103275093,9957367,952577265,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIe : Valid uAKL /\ Priced uAKL :=
  ub9 uAKL (by decide +kernel) (ub8 uAKL ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTN:Covers 6 2 7 8 0 (9643/1024) (2431/256):=
  cover_leaf uAKL uBIe.1 uBIe.2
theorem uDTL:Covers 6 2 7 8 0 (4781/512) (2431/256):= (join uDTM uDTN)
def uAKM:Plan:=⟨(2431/256),(613/64),2,10,6,2,7,8,0,103103061,10043383,948863511,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIf : Valid uAKM /\ Priced uAKM :=
  ub9 uAKM (by decide +kernel) (ub8 uAKM ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTP:Covers 6 2 7 8 0 (2431/256) (613/64):=
  cover_leaf uAKM uBIf.1 uBIf.2
def uAKN:Plan:=⟨(613/64),(2473/256),2,10,6,2,7,8,0,102931029,10129399,948863511,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIg : Valid uAKN /\ Priced uAKN :=
  ub9 uAKN (by decide +kernel) (ub8 uAKN ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTQ:Covers 6 2 7 8 0 (613/64) (2473/256):=
  cover_leaf uAKN uBIg.1 uBIg.2
theorem uDTO:Covers 6 2 7 8 0 (2431/256) (2473/256):= (join uDTP uDTQ)
def uAKO:Plan:=⟨(2473/256),(9979/1024),2,10,6,2,7,8,0,102752853,10218487,948863511,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIh : Valid uAKO /\ Priced uAKO :=
  ub9 uAKO (by decide +kernel) (ub8 uAKO ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTS:Covers 6 2 7 8 0 (2473/256) (9979/1024):=
  cover_leaf uAKO uBIh.1 uBIh.2
def uAKP:Plan:=⟨(9979/1024),(5033/512),2,10,6,2,7,8,0,102574677,10307575,945178601,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIi : Valid uAKP /\ Priced uAKP :=
  ub9 uAKP (by decide +kernel) (ub8 uAKP ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTT:Covers 6 2 7 8 0 (9979/1024) (5033/512):=
  cover_leaf uAKP uBIi.1 uBIi.2
theorem uDTR:Covers 6 2 7 8 0 (2473/256) (5033/512):= (join uDTS uDTT)
def uAKQ:Plan:=⟨(5033/512),(2539/256),2,10,6,2,7,8,0,102390357,10399735,945178601,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIj : Valid uAKQ /\ Priced uAKQ :=
  ub9 uAKQ (by decide +kernel) (ub8 uAKQ ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTV:Covers 6 2 7 8 0 (5033/512) (2539/256):=
  cover_leaf uAKQ uBIj.1 uBIj.2
def uAKR:Plan:=⟨(2539/256),(5123/512),2,10,6,2,7,8,0,102206039,10491894,945178601,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIk : Valid uAKR /\ Priced uAKR :=
  ub9 uAKR (by decide +kernel) (ub8 uAKR ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTW:Covers 6 2 7 8 0 (2539/256) (5123/512):=
  cover_leaf uAKR uBIk.1 uBIk.2
theorem uDTU:Covers 6 2 7 8 0 (5033/512) (5123/512):= (join uDTV uDTW)
def uAKS:Plan:=⟨(5123/512),(10337/1024),2,10,6,2,7,8,0,102019671,10585078,941522201,10000000000,35219777777664,(1/1000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIl : Valid uAKS /\ Priced uAKS :=
  ub9 uAKS (by decide +kernel) (ub8 uAKS ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTY:Covers 6 2 7 8 0 (5123/512) (10337/1024):=
  cover_leaf uAKS uBIl.1 uBIl.2
def uAKT:Plan:=⟨(10337/1024),(2607/256),2,10,6,2,7,8,0,101833303,10678262,941522201,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIm : Valid uAKT /\ Priced uAKT :=
  ub9 uAKT (by decide +kernel) (ub8 uAKT ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTZ:Covers 6 2 7 8 0 (10337/1024) (2607/256):=
  cover_leaf uAKT uBIm.1 uBIm.2
theorem uDTX:Covers 6 2 7 8 0 (5123/512) (2607/256):= (join uDTY uDTZ)
def uAKU:Plan:=⟨(2607/256),(1315/128),2,10,6,2,7,8,0,101644887,10772470,937893981,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIn : Valid uAKU /\ Priced uAKU :=
  ub9 uAKU (by decide +kernel) (ub8 uAKU ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTb:Covers 6 2 7 8 0 (2607/256) (1315/128):=
  cover_leaf uAKU uBIn.1 uBIn.2
def uAKV:Plan:=⟨(1315/128),(2653/256),2,10,6,2,7,8,0,101456471,10866678,937893981,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIo : Valid uAKV /\ Priced uAKV :=
  ub9 uAKV (by decide +kernel) (ub8 uAKV ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTc:Covers 6 2 7 8 0 (1315/128) (2653/256):=
  cover_leaf uAKV uBIo.1 uBIo.2
theorem uDTa:Covers 6 2 7 8 0 (2607/256) (2653/256):= (join uDTb uDTc)
def uAKW:Plan:=⟨(2653/256),(10705/1024),2,10,6,2,7,8,0,101266007,10961910,937893981,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIp : Valid uAKW /\ Priced uAKW :=
  ub9 uAKW (by decide +kernel) (ub8 uAKW ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTe:Covers 6 2 7 8 0 (2653/256) (10705/1024):=
  cover_leaf uAKW uBIp.1 uBIp.2
def uAKX:Plan:=⟨(10705/1024),(5399/512),2,10,6,2,7,8,0,101075543,11057142,934293618,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIq : Valid uAKX /\ Priced uAKX :=
  ub9 uAKX (by decide +kernel) (ub8 uAKX ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTf:Covers 6 2 7 8 0 (10705/1024) (5399/512):=
  cover_leaf uAKX uBIq.1 uBIq.2
theorem uDTd:Covers 6 2 7 8 0 (2653/256) (5399/512):= (join uDTe uDTf)
def uAKY:Plan:=⟨(5399/512),(5445/512),2,10,6,2,7,8,0,100887127,11151350,934293618,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIr : Valid uAKY /\ Priced uAKY :=
  ub9 uAKY (by decide +kernel) (ub8 uAKY ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTh:Covers 6 2 7 8 0 (5399/512) (5445/512):=
  cover_leaf uAKY uBIr.1 uBIr.2
def uAKZ:Plan:=⟨(5445/512),(5491/512),2,10,6,2,7,8,0,100698711,11245558,934293618,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIs : Valid uAKZ /\ Priced uAKZ :=
  ub9 uAKZ (by decide +kernel) (ub8 uAKZ ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTi:Covers 6 2 7 8 0 (5445/512) (5491/512):=
  cover_leaf uAKZ uBIs.1 uBIs.2
theorem uDTg:Covers 6 2 7 8 0 (5399/512) (5491/512):= (join uDTh uDTi)
def uAKa:Plan:=⟨(5491/512),(11073/1024),2,10,6,2,7,8,0,100512343,11338742,930720790,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIt : Valid uAKa /\ Priced uAKa :=
  ub9 uAKa (by decide +kernel) (ub8 uAKa ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTk:Covers 6 2 7 8 0 (5491/512) (11073/1024):=
  cover_leaf uAKa uBIt.1 uBIt.2
def uAKb:Plan:=⟨(11073/1024),(2791/256),2,10,6,2,7,8,0,100325975,11431926,930720790,10000000000,35219777777664,(1/1000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIu : Valid uAKb /\ Priced uAKb :=
  ub9 uAKb (by decide +kernel) (ub8 uAKb ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTl:Covers 6 2 7 8 0 (11073/1024) (2791/256):=
  cover_leaf uAKb uBIu.1 uBIu.2
theorem uDTj:Covers 6 2 7 8 0 (5491/512) (2791/256):= (join uDTk uDTl)
def uAKc:Plan:=⟨(2791/256),(11255/1024),2,10,6,2,7,8,0,100139607,11525110,930720790,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIv : Valid uAKc /\ Priced uAKc :=
  ub9 uAKc (by decide +kernel) (ub8 uAKc ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTn:Covers 6 2 7 8 0 (2791/256) (11255/1024):=
  cover_leaf uAKc uBIv.1 uBIv.2
def uAKd:Plan:=⟨(11255/1024),(5673/512),2,10,6,2,7,8,0,99953241,11618293,927175184,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIw : Valid uAKd /\ Priced uAKd :=
  ub9 uAKd (by decide +kernel) (ub8 uAKd ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTo:Covers 6 2 7 8 0 (11255/1024) (5673/512):=
  cover_leaf uAKd uBIw.1 uBIw.2
theorem uDTm:Covers 6 2 7 8 0 (2791/256) (5673/512):= (join uDTn uDTo)
def uAKg:Plan:=⟨(5673/512),(5721/512),2,10,6,2,7,8,0,99756633,11716597,927175184,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIz : Valid uAKg /\ Priced uAKg :=
  ub9 uAKg (by decide +kernel) (ub8 uAKg ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTt:Covers 6 2 7 8 0 (5673/512) (5721/512):=
  cover_leaf uAKg uBIz.1 uBIz.2
def uAKh:Plan:=⟨(5721/512),(5769/512),2,10,6,2,7,8,0,99560025,11814901,923656490,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI0 : Valid uAKh /\ Priced uAKh :=
  ub9 uAKh (by decide +kernel) (ub8 uAKh ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTu:Covers 6 2 7 8 0 (5721/512) (5769/512):=
  cover_leaf uAKh uBI0.1 uBI0.2
theorem uDTs:Covers 6 2 7 8 0 (5673/512) (5769/512):= (join uDTt uDTu)
def uAKi:Plan:=⟨(5769/512),(1455/128),2,10,6,2,7,8,0,99351129,11919349,923656490,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI1 : Valid uAKi /\ Priced uAKi :=
  ub9 uAKi (by decide +kernel) (ub8 uAKi ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTw:Covers 6 2 7 8 0 (5769/512) (1455/128):=
  cover_leaf uAKi uBI1.1 uBI1.2
def uAKj:Plan:=⟨(1455/128),(5871/512),2,10,6,2,7,8,0,99142233,12023797,923656490,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI2 : Valid uAKj /\ Priced uAKj :=
  ub9 uAKj (by decide +kernel) (ub8 uAKj ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTx:Covers 6 2 7 8 0 (1455/128) (5871/512):=
  cover_leaf uAKj uBI2.1 uBI2.2
theorem uDTv:Covers 6 2 7 8 0 (5769/512) (5871/512):= (join uDTw uDTx)
def uAKk:Plan:=⟨(5871/512),(1481/128),2,10,6,2,7,8,0,98925145,12132341,920164402,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI3 : Valid uAKk /\ Priced uAKk :=
  ub9 uAKk (by decide +kernel) (ub8 uAKk ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTz:Covers 6 2 7 8 0 (5871/512) (1481/128):=
  cover_leaf uAKk uBI3.1 uBI3.2
def uAKl:Plan:=⟨(1481/128),(5977/512),2,10,6,2,7,8,0,98708057,12240885,920164402,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI4 : Valid uAKl /\ Priced uAKl :=
  ub9 uAKl (by decide +kernel) (ub8 uAKl ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT0:Covers 6 2 7 8 0 (1481/128) (5977/512):=
  cover_leaf uAKl uBI4.1 uBI4.2
theorem uDTy:Covers 6 2 7 8 0 (5871/512) (5977/512):= (join uDTz uDT0)
def uAKm:Plan:=⟨(5977/512),(377/32),2,10,6,2,7,8,0,98482777,12353525,916698619,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI5 : Valid uAKm /\ Priced uAKm :=
  ub9 uAKm (by decide +kernel) (ub8 uAKm ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT2:Covers 6 2 7 8 0 (5977/512) (377/32):=
  cover_leaf uAKm uBI5.1 uBI5.2
def uAKn:Plan:=⟨(377/32),(6087/512),2,10,6,2,7,8,0,98257497,12466165,916698619,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI6 : Valid uAKn /\ Priced uAKn :=
  ub9 uAKn (by decide +kernel) (ub8 uAKn ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT3:Covers 6 2 7 8 0 (377/32) (6087/512):=
  cover_leaf uAKn uBI6.1 uBI6.2
theorem uDT1:Covers 6 2 7 8 0 (5977/512) (6087/512):= (join uDT2 uDT3)
def uAKo:Plan:=⟨(6087/512),(12287/1024),2,10,6,2,7,8,0,98026073,12581877,916698619,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI7 : Valid uAKo /\ Priced uAKo :=
  ub9 uAKo (by decide +kernel) (ub8 uAKo ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT5:Covers 6 2 7 8 0 (6087/512) (12287/1024):=
  cover_leaf uAKo uBI7.1 uBI7.2
def uAKp:Plan:=⟨(12287/1024),(775/64),2,10,6,2,7,8,0,97794651,12697588,913258847,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI8 : Valid uAKp /\ Priced uAKp :=
  ub9 uAKp (by decide +kernel) (ub8 uAKp ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT6:Covers 6 2 7 8 0 (12287/1024) (775/64):=
  cover_leaf uAKp uBI8.1 uBI8.2
theorem uDT4:Covers 6 2 7 8 0 (6087/512) (775/64):= (join uDT5 uDT6)
def uAKq:Plan:=⟨(775/64),(6257/512),2,10,6,2,7,8,0,97561179,12814324,913258847,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI9 : Valid uAKq /\ Priced uAKq :=
  ub9 uAKq (by decide +kernel) (ub8 uAKq ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT8:Covers 6 2 7 8 0 (775/64) (6257/512):=
  cover_leaf uAKq uBI9.1 uBI9.2
def uAKr:Plan:=⟨(6257/512),(3157/256),2,10,6,2,7,8,0,97327707,12931060,909844792,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJA : Valid uAKr /\ Priced uAKr :=
  ub9 uAKr (by decide +kernel) (ub8 uAKr ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT9:Covers 6 2 7 8 0 (6257/512) (3157/256):=
  cover_leaf uAKr uBJA.1 uBJA.2
theorem uDT7:Covers 6 2 7 8 0 (775/64) (3157/256):= (join uDT8 uDT9)
def uAKs:Plan:=⟨(3157/256),(6371/512),2,10,6,2,7,8,0,97094235,13047796,909844792,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJB : Valid uAKs /\ Priced uAKs :=
  ub9 uAKs (by decide +kernel) (ub8 uAKs ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUB:Covers 6 2 7 8 0 (3157/256) (6371/512):=
  cover_leaf uAKs uBJB.1 uBJB.2
def uAKt:Plan:=⟨(6371/512),(1607/128),2,10,6,2,7,8,0,96860763,13164532,906456168,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJC : Valid uAKt /\ Priced uAKt :=
  ub9 uAKt (by decide +kernel) (ub8 uAKt ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUC:Covers 6 2 7 8 0 (6371/512) (1607/128):=
  cover_leaf uAKt uBJC.1 uBJC.2
theorem uDUA:Covers 6 2 7 8 0 (3157/256) (1607/128):= (join uDUB uDUC)
def uAKu:Plan:=⟨(1607/128),(1621/128),2,10,6,2,7,8,0,96631387,13279220,906456168,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJD : Valid uAKu /\ Priced uAKu :=
  ub9 uAKu (by decide +kernel) (ub8 uAKu ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUE:Covers 6 2 7 8 0 (1607/128) (1621/128):=
  cover_leaf uAKu uBJD.1 uBJD.2
def uAKv:Plan:=⟨(1621/128),(1635/128),2,10,6,2,7,8,0,96402011,13393908,903092691,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJE : Valid uAKv /\ Priced uAKv :=
  ub9 uAKv (by decide +kernel) (ub8 uAKv ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUF:Covers 6 2 7 8 0 (1621/128) (1635/128):=
  cover_leaf uAKv uBJE.1 uBJE.2
theorem uDUD:Covers 6 2 7 8 0 (1607/128) (1635/128):= (join uDUE uDUF)
def uAKw:Plan:=⟨(1635/128),(13191/1024),2,10,6,2,7,8,0,96174683,13507572,903092691,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJF : Valid uAKw /\ Priced uAKw :=
  ub9 uAKw (by decide +kernel) (ub8 uAKw ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUH:Covers 6 2 7 8 0 (1635/128) (13191/1024):=
  cover_leaf uAKw uBJF.1 uBJF.2
def uAKx:Plan:=⟨(13191/1024),(6651/512),2,10,6,2,7,8,0,95947355,13621236,903092691,10000000000,35219777777664,(1/1000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJG : Valid uAKx /\ Priced uAKx :=
  ub9 uAKx (by decide +kernel) (ub8 uAKx ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUI:Covers 6 2 7 8 0 (13191/1024) (6651/512):=
  cover_leaf uAKx uBJG.1 uBJG.2
theorem uDUG:Covers 6 2 7 8 0 (1635/128) (6651/512):= (join uDUH uDUI)
def uAKy:Plan:=⟨(6651/512),(13429/1024),1,8,6,2,7,8,0,77378430,13751283,1033475614,10000000000,23177500000960,(1/1000),⟨683593750,75954861,75954861,0,0,772569444,0,96571181⟩⟩
private theorem uBJH : Valid uAKy /\ Priced uAKy :=
  ub9 uAKy (by decide +kernel) (ub8 uAKy ⟨0,0,772569444,0,0⟩ ⟨75954861,0,772569444,0,0⟩ (by decide +kernel))
theorem uDUK:Covers 6 2 7 8 0 (6651/512) (13429/1024):=
  cover_leaf uAKy uBJH.1 uBJH.2
def uAKz:Plan:=⟨(13429/1024),(3389/256),1,8,6,2,7,8,0,77248382,13881331,1029105735,10000000000,23177500000960,(1/1000),⟨683593750,75954861,75954861,0,0,772569444,0,96571181⟩⟩
private theorem uBJI : Valid uAKz /\ Priced uAKz :=
  ub9 uAKz (by decide +kernel) (ub8 uAKz ⟨0,0,772569444,0,0⟩ ⟨75954861,0,772569444,0,0⟩ (by decide +kernel))
theorem uDUL:Covers 6 2 7 8 0 (13429/1024) (3389/256):=
  cover_leaf uAKz uBJI.1 uBJI.2
theorem uDUJ:Covers 6 2 7 8 0 (6651/512) (3389/256):= (join uDUK uDUL)
def uAK2:Plan:=⟨(3389/256),(1979/100),0,6,6,2,7,8,0,70883519,20751300,880229565,10000000000,18072000001408,(1/1000),⟨1015625000,112847222,112847222,0,0,1569444444,0,196180556⟩⟩
private theorem uBJL : Valid uAK2 /\ Priced uAK2 :=
  ub9 uAK2 (by decide +kernel) (ub8 uAK2 ⟨0,0,1569444444,0,0⟩ ⟨112847222,0,1569444444,0,0⟩ (by decide +kernel))
theorem uDUP:Covers 6 2 7 8 0 (3389/256) (1979/100):=
  cover_leaf uAK2 uBJL.1 uBJL.2
theorem uBin:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join uDTI (join uDTp uDUM)) (join (join uDUQ uDUT) (join uDUW uDUZ))) (join (join (join uDUc uDUf) (join uDUi uDTL)) (join (join uDTO uDTR) (join uDTU uDTX)))) (join (join (join (join uDTa uDTd) (join uDTg uDTj)) (join (join uDTm uDTs) (join uDTv uDTy))) (join (join (join uDT1 uDT4) (join uDT7 uDUA)) (join (join uDUD uDUG) (join uDUJ uDUP)))))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAO0:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,9,10,0,102023769,10583029,941522201,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,4363482692,0,620040⟩⟩
private theorem uBNJ : Valid uAO0 /\ Priced uAO0 :=
  ub9 uAO0 (by decide +kernel) (ub8 uAO0 ⟨0,0,31731446,0,25531046⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ5:Covers 8 4 9 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAO0 uBNJ.1 uBNJ.2
def uAO1:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,9,10,0,101829207,10680310,941522201,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNK : Valid uAO1 /\ Priced uAO1 :=
  ub9 uAO1 (by decide +kernel) (ub8 uAO1 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ6:Covers 8 4 9 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAO1 uBNK.1 uBNK.2
theorem uDZ4:Covers 8 4 9 10 0 (10485748/1048575) (5215/512):= (join uDZ5 uDZ6)
def uAO2:Plan:=⟨(5215/512),(5263/512),2,10,8,4,9,10,0,101632599,10778614,937893981,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNL : Valid uAO2 /\ Priced uAO2 :=
  ub9 uAO2 (by decide +kernel) (ub8 uAO2 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ8:Covers 8 4 9 10 0 (5215/512) (5263/512):=
  cover_leaf uAO2 uBNL.1 uBNL.2
def uAO3:Plan:=⟨(5263/512),(5311/512),2,10,8,4,9,10,0,101435991,10876918,937893981,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNM : Valid uAO3 /\ Priced uAO3 :=
  ub9 uAO3 (by decide +kernel) (ub8 uAO3 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ9:Covers 8 4 9 10 0 (5263/512) (5311/512):=
  cover_leaf uAO3 uBNM.1 uBNM.2
theorem uDZ7:Covers 8 4 9 10 0 (5215/512) (5311/512):= (join uDZ8 uDZ9)
def uAO4:Plan:=⟨(5311/512),(10717/1024),2,10,8,4,9,10,0,101241431,10974198,937893981,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNN : Valid uAO4 /\ Priced uAO4 :=
  ub9 uAO4 (by decide +kernel) (ub8 uAO4 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDaB:Covers 8 4 9 10 0 (5311/512) (10717/1024):=
  cover_leaf uAO4 uBNN.1 uBNN.2
def uAO5:Plan:=⟨(10717/1024),(2703/256),2,10,8,4,9,10,0,101046871,11071478,934293618,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNO : Valid uAO5 /\ Priced uAO5 :=
  ub9 uAO5 (by decide +kernel) (ub8 uAO5 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDaC:Covers 8 4 9 10 0 (10717/1024) (2703/256):=
  cover_leaf uAO5 uBNO.1 uBNO.2
theorem uDaA:Covers 8 4 9 10 0 (5311/512) (2703/256):= (join uDaB uDaC)
def uAO6:Plan:=⟨(2703/256),(107/10),2,10,8,4,9,10,0,100750321,11219753,934293618,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNP : Valid uAO6 /\ Priced uAO6 :=
  ub9 uAO6 (by decide +kernel) (ub8 uAO6 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDaD:Covers 8 4 9 10 0 (2703/256) (107/10):=
  cover_leaf uAO6 uBNP.1 uBNP.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join uDZ4 uDZ7) (join uDaA uDaD))
def uAO7:Plan:=⟨(9437173/1048575),(9742309301/1073740800),2,10,6,4,8,9,0,104161879,9513974,956320205,10000000000,34807692312384,(1/1000),⟨1201923077,0,300480769,0,0,4535508586,0,33386752⟩⟩
private theorem uBNQ : Valid uAO7 /\ Priced uAO7 :=
  ub9 uAO7 (by decide +kernel) (ub8 uAO7 ⟨0,0,300480768,0,0⟩ ⟨300480768,0,0,0,0⟩ (by decide +kernel))
theorem uDaH:Covers 6 4 8 9 0 (9437173/1048575) (9742309301/1073740800):=
  cover_leaf uAO7 uBNQ.1 uBNQ.2
def uAO8:Plan:=⟨(9742309301/1073740800),(4683/512),2,10,6,4,8,9,0,104008277,9590775,956320205,10000000000,35216581195968,(1/1000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNR : Valid uAO8 /\ Priced uAO8 :=
  ub9 uAO8 (by decide +kernel) (ub8 uAO8 ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaI:Covers 6 4 8 9 0 (9742309301/1073740800) (4683/512):=
  cover_leaf uAO8 uBNR.1 uBNR.2
theorem uDaG:Covers 6 4 8 9 0 (9437173/1048575) (4683/512):= (join uDaH uDaI)
def uAO9:Plan:=⟨(4683/512),(9443/1024),2,10,6,4,8,9,0,103850581,9669623,956320205,10000000000,35216581195968,(1/1000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNS : Valid uAO9 /\ Priced uAO9 :=
  ub9 uAO9 (by decide +kernel) (ub8 uAO9 ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaK:Covers 6 4 8 9 0 (4683/512) (9443/1024):=
  cover_leaf uAO9 uBNS.1 uBNS.2
def uAPA:Plan:=⟨(9443/1024),(595/64),2,10,6,4,8,9,0,103692885,9748471,952577265,10000000000,35216581195968,(1/1000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNT : Valid uAPA /\ Priced uAPA :=
  ub9 uAPA (by decide +kernel) (ub8 uAPA ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaL:Covers 6 4 8 9 0 (9443/1024) (595/64):=
  cover_leaf uAPA uBNT.1 uBNT.2
theorem uDaJ:Covers 6 4 8 9 0 (4683/512) (595/64):= (join uDaK uDaL)
def uAPB:Plan:=⟨(595/64),(4801/512),2,10,6,4,8,9,0,103524949,9832439,952577265,10000000000,35216581195968,(1/1000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNU : Valid uAPB /\ Priced uAPB :=
  ub9 uAPB (by decide +kernel) (ub8 uAPB ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaN:Covers 6 4 8 9 0 (595/64) (4801/512):=
  cover_leaf uAPB uBNU.1 uBNU.2
def uAPC:Plan:=⟨(4801/512),(2421/256),2,10,6,4,8,9,0,103357013,9916407,952577265,10000000000,35216581195968,(1/1000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNV : Valid uAPC /\ Priced uAPC :=
  ub9 uAPC (by decide +kernel) (ub8 uAPC ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaO:Covers 6 4 8 9 0 (4801/512) (2421/256):=
  cover_leaf uAPC uBNV.1 uBNV.2
theorem uDaM:Covers 6 4 8 9 0 (595/64) (2421/256):= (join uDaN uDaO)
def uAPD:Plan:=⟨(2421/256),(2377/250),2,10,6,4,8,9,0,103250123,9969852,952577265,10000000000,35216581195968,(1/1000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNW : Valid uAPD /\ Priced uAPD :=
  ub9 uAPD (by decide +kernel) (ub8 uAPD ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaP:Covers 6 4 8 9 0 (2421/256) (2377/250):=
  cover_leaf uAPD uBNW.1 uBNW.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join uDaG uDaJ) (join uDaM uDaP))
def uAPE:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,6,8,0,106291797,8449015,971590799,10000000000,34583333343040,(1/1000),⟨2994791667,425347222,714699074,0,0,0,289351852,36168981⟩⟩
private theorem uBNX : Valid uAPE /\ Priced uAPE :=
  ub9 uAPE (by decide +kernel) (ub8 uAPE ⟨0,0,0,289351848,0⟩ ⟨714699070,0,0,0,0⟩ (by decide +kernel))
theorem uDaR:Covers 6 4 6 8 0 (8388598/1048575) (8651791301/1073740800):=
  cover_leaf uAPE uBNX.1 uBNX.2
def uAPF:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,6,8,0,106170963,8509432,971590799,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,0,289351852,36168981⟩⟩
private theorem uBNY : Valid uAPF /\ Priced uAPF :=
  ub9 uAPF (by decide +kernel) (ub8 uAPF ⟨0,0,0,289351848,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaS:Covers 6 4 6 8 0 (8651791301/1073740800) (4155/512):=
  cover_leaf uAPF uBNY.1 uBNY.2
theorem uDaQ:Covers 6 4 6 8 0 (8388598/1048575) (4155/512):= (join uDaR uDaS)
def uAPG:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,6,8,0,106050131,8569848,971590799,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,0,289351852,36168981⟩⟩
private theorem uBNZ : Valid uAPG /\ Priced uAPG :=
  ub9 uAPG (by decide +kernel) (ub8 uAPG ⟨0,0,0,289351848,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaU:Covers 6 4 6 8 0 (4155/512) (8369/1024):=
  cover_leaf uAPG uBNZ.1 uBNZ.2
def uAPH:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,6,8,0,105929299,8630264,971590799,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,0,289351852,36168981⟩⟩
private theorem uBNa : Valid uAPH /\ Priced uAPH :=
  ub9 uAPH (by decide +kernel) (ub8 uAPH ⟨0,0,0,289351848,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaV:Covers 6 4 6 8 0 (8369/1024) (2107/256):=
  cover_leaf uAPH uBNa.1 uBNa.2
theorem uDaT:Covers 6 4 6 8 0 (4155/512) (2107/256):= (join uDaU uDaV)
def uAPI:Plan:=⟨(2107/256),(4245/512),2,10,6,4,6,8,0,105802323,8693752,967727612,10000000000,34416666677760,(1/1000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNb : Valid uAPI /\ Priced uAPI :=
  ub9 uAPI (by decide +kernel) (ub8 uAPI ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDaX:Covers 6 4 6 8 0 (2107/256) (4245/512):=
  cover_leaf uAPI uBNb.1 uBNb.2
def uAPJ:Plan:=⟨(4245/512),(1069/128),2,10,6,4,6,8,0,105675347,8757240,967727612,10000000000,34416666677760,(1/1000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNc : Valid uAPJ /\ Priced uAPJ :=
  ub9 uAPJ (by decide +kernel) (ub8 uAPJ ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDaY:Covers 6 4 6 8 0 (4245/512) (1069/128):=
  cover_leaf uAPJ uBNc.1 uBNc.2
theorem uDaW:Covers 6 4 6 8 0 (2107/256) (1069/128):= (join uDaX uDaY)
def uAPK:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,6,8,0,105542227,8823800,967727612,10000000000,34416666677760,(1/1000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNd : Valid uAPK /\ Priced uAPK :=
  ub9 uAPK (by decide +kernel) (ub8 uAPK ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDaa:Covers 6 4 6 8 0 (1069/128) (8617/1024):=
  cover_leaf uAPK uBNd.1 uBNd.2
def uAPL:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,6,8,0,105409107,8890360,967727612,10000000000,34416666677760,(1/1000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNe : Valid uAPL /\ Priced uAPL :=
  ub9 uAPL (by decide +kernel) (ub8 uAPL ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDab:Covers 6 4 6 8 0 (8617/1024) (4341/512):=
  cover_leaf uAPL uBNe.1 uBNe.2
theorem uDaZ:Covers 6 4 6 8 0 (1069/128) (4341/512):= (join uDaa uDab)
def uAPM:Plan:=⟨(4341/512),(17/2),2,10,6,4,6,8,0,105364051,8912888,967727612,10000000000,34416666677760,(1/1000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNf : Valid uAPM /\ Priced uAPM :=
  ub9 uAPM (by decide +kernel) (ub8 uAPM ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDac:Covers 6 4 6 8 0 (4341/512) (17/2):=
  cover_leaf uAPM uBNf.1 uBNf.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join uDaQ uDaT) (join uDaW (join uDaZ uDac)))
def uAPN:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,7,8,0,106291797,8449015,971590799,10000000000,34583333343040,(1/1000),⟨2994791667,425347222,714699074,0,0,4281636246,0,36168981⟩⟩
private theorem uBNg : Valid uAPN /\ Priced uAPN :=
  ub9 uAPN (by decide +kernel) (ub8 uAPN ⟨0,0,289351848,0,0⟩ ⟨714699070,0,0,0,0⟩ (by decide +kernel))
theorem uDae:Covers 6 4 7 8 0 (8388598/1048575) (8651791301/1073740800):=
  cover_leaf uAPN uBNg.1 uBNg.2
def uAPO:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,7,8,0,106170963,8509432,971590799,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNh : Valid uAPO /\ Priced uAPO :=
  ub9 uAPO (by decide +kernel) (ub8 uAPO ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaf:Covers 6 4 7 8 0 (8651791301/1073740800) (4155/512):=
  cover_leaf uAPO uBNh.1 uBNh.2
theorem uDad:Covers 6 4 7 8 0 (8388598/1048575) (4155/512):= (join uDae uDaf)
def uAPP:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,7,8,0,106050131,8569848,971590799,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNi : Valid uAPP /\ Priced uAPP :=
  ub9 uAPP (by decide +kernel) (ub8 uAPP ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDah:Covers 6 4 7 8 0 (4155/512) (8369/1024):=
  cover_leaf uAPP uBNi.1 uBNi.2
def uAPQ:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,7,8,0,105929299,8630264,971590799,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNj : Valid uAPQ /\ Priced uAPQ :=
  ub9 uAPQ (by decide +kernel) (ub8 uAPQ ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDai:Covers 6 4 7 8 0 (8369/1024) (2107/256):=
  cover_leaf uAPQ uBNj.1 uBNj.2
theorem uDag:Covers 6 4 7 8 0 (4155/512) (2107/256):= (join uDah uDai)
def uAPR:Plan:=⟨(2107/256),(4245/512),2,10,6,4,7,8,0,105802323,8693752,967727612,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNk : Valid uAPR /\ Priced uAPR :=
  ub9 uAPR (by decide +kernel) (ub8 uAPR ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDak:Covers 6 4 7 8 0 (2107/256) (4245/512):=
  cover_leaf uAPR uBNk.1 uBNk.2
def uAPS:Plan:=⟨(4245/512),(1069/128),2,10,6,4,7,8,0,105675347,8757240,967727612,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNl : Valid uAPS /\ Priced uAPS :=
  ub9 uAPS (by decide +kernel) (ub8 uAPS ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDal:Covers 6 4 7 8 0 (4245/512) (1069/128):=
  cover_leaf uAPS uBNl.1 uBNl.2
theorem uDaj:Covers 6 4 7 8 0 (2107/256) (1069/128):= (join uDak uDal)
def uAPT:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,7,8,0,105542227,8823800,967727612,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNm : Valid uAPT /\ Priced uAPT :=
  ub9 uAPT (by decide +kernel) (ub8 uAPT ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDan:Covers 6 4 7 8 0 (1069/128) (8617/1024):=
  cover_leaf uAPT uBNm.1 uBNm.2
def uAPU:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,7,8,0,105409107,8890360,967727612,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNn : Valid uAPU /\ Priced uAPU :=
  ub9 uAPU (by decide +kernel) (ub8 uAPU ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDao:Covers 6 4 7 8 0 (8617/1024) (4341/512):=
  cover_leaf uAPU uBNn.1 uBNn.2
theorem uDam:Covers 6 4 7 8 0 (1069/128) (4341/512):= (join uDan uDao)
def uAPV:Plan:=⟨(4341/512),(17/2),2,10,6,4,7,8,0,105364051,8912888,967727612,10000000000,34583333349120,(1/1000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNo : Valid uAPV /\ Priced uAPV :=
  ub9 uAPV (by decide +kernel) (ub8 uAPV ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDap:Covers 6 4 7 8 0 (4341/512) (17/2):=
  cover_leaf uAPV uBNo.1 uBNo.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join uDad uDag) (join uDaj (join uDam uDap)))
def uAPW:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,10,12,0,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNp : Valid uAPW /\ Priced uAPW :=
  ub9 uAPW (by decide +kernel) (ub8 uAPW ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDar:Covers 10 6 10 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAPW uBNp.1 uBNp.2
def uAPX:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,10,12,0,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNq : Valid uAPX /\ Priced uAPX :=
  ub9 uAPX (by decide +kernel) (ub8 uAPX ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDas:Covers 10 6 10 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAPX uBNq.1 uBNq.2
theorem uDaq:Covers 10 6 10 12 0 (12582898/1048575) (783/64):= (join uDar uDas)
def uAPY:Plan:=⟨(783/64),(12649/1024),2,10,10,6,10,12,0,97284699,12952564,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNr : Valid uAPY /\ Priced uAPY :=
  ub9 uAPY (by decide +kernel) (ub8 uAPY ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDau:Covers 10 6 10 12 0 (783/64) (12649/1024):=
  cover_leaf uAPY uBNr.1 uBNr.2
def uAPZ:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,10,12,0,97036891,13076468,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNs : Valid uAPZ /\ Priced uAPZ :=
  ub9 uAPZ (by decide +kernel) (ub8 uAPZ ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDav:Covers 10 6 10 12 0 (12649/1024) (6385/512):=
  cover_leaf uAPZ uBNs.1 uBNs.2
theorem uDat:Covers 10 6 10 12 0 (783/64) (6385/512):= (join uDau uDav)
def uAPa:Plan:=⟨(6385/512),(25/2),2,10,10,6,10,12,0,96975451,13107188,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNt : Valid uAPa /\ Priced uAPa :=
  ub9 uAPa (by decide +kernel) (ub8 uAPa ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDaw:Covers 10 6 10 12 0 (6385/512) (25/2):=
  cover_leaf uAPa uBNt.1 uBNt.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join uDaq (join uDat uDaw))
def uAIJ:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,11,12,0,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,4446844421,0,0⟩⟩
private theorem uBGc : Valid uAIJ /\ Priced uAIJ :=
  ub9 uAIJ (by decide +kernel) (ub8 uAIJ ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQZ:Covers 10 6 11 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIJ uBGc.1 uBGc.2
def uAIK:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,11,12,0,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGd : Valid uAIK /\ Priced uAIK :=
  ub9 uAIK (by decide +kernel) (ub8 uAIK ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQa:Covers 10 6 11 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAIK uBGd.1 uBGd.2
theorem uDQY:Covers 10 6 11 12 0 (12582898/1048575) (783/64):= (join uDQZ uDQa)
def uAIL:Plan:=⟨(783/64),(12649/1024),2,10,10,6,11,12,0,97284699,12952564,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGe : Valid uAIL /\ Priced uAIL :=
  ub9 uAIL (by decide +kernel) (ub8 uAIL ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQc:Covers 10 6 11 12 0 (783/64) (12649/1024):=
  cover_leaf uAIL uBGe.1 uBGe.2
def uAIM:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,11,12,0,97036891,13076468,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGf : Valid uAIM /\ Priced uAIM :=
  ub9 uAIM (by decide +kernel) (ub8 uAIM ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQd:Covers 10 6 11 12 0 (12649/1024) (6385/512):=
  cover_leaf uAIM uBGf.1 uBGf.2
theorem uDQb:Covers 10 6 11 12 0 (783/64) (6385/512):= (join uDQc uDQd)
def uAIN:Plan:=⟨(6385/512),(25/2),2,10,10,6,11,12,0,96975451,13107188,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGg : Valid uAIN /\ Priced uAIN :=
  ub9 uAIN (by decide +kernel) (ub8 uAIN ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQe:Covers 10 6 11 12 0 (6385/512) (25/2):=
  cover_leaf uAIN uBGg.1 uBGg.2
theorem uBiK:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join uDQY (join uDQb uDQe))
def uAIO:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,10,12,1,97778269,12705779,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBGh : Valid uAIO /\ Priced uAIO :=
  ub9 uAIO (by decide +kernel) (ub8 uAIO ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDQg:Covers 10 8 10 12 1 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIO uBGh.1 uBGh.2
def uAIP:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,10,12,1,97532507,12828660,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBGi : Valid uAIP /\ Priced uAIP :=
  ub9 uAIP (by decide +kernel) (ub8 uAIP ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDQh:Covers 10 8 10 12 1 (1626339697/134217600) (783/64):=
  cover_leaf uAIP uBGi.1 uBGi.2
theorem uDQf:Covers 10 8 10 12 1 (12582898/1048575) (783/64):= (join uDQg uDQh)
def uAIQ:Plan:=⟨(783/64),(12649/1024),2,10,10,8,10,12,1,97284699,12952564,909844792,10000000000,35242105415168,(1/1000),⟨0,0,0,0,26641310,5482456,26641310,456871⟩⟩
private theorem uBGj : Valid uAIQ /\ Priced uAIQ :=
  ub9 uAIQ (by decide +kernel) (ub8 uAIQ ⟨0,0,5482456,26641306,26641310⟩ ⟨0,0,5482456,26641306,26641310⟩ (by decide +kernel))
theorem uDQj:Covers 10 8 10 12 1 (783/64) (12649/1024):=
  cover_leaf uAIQ uBGj.1 uBGj.2
def uAIR:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,10,12,1,97036891,13076468,909844792,10000000000,35242105415168,(1/1000),⟨0,0,0,0,26641310,5482456,26641310,456871⟩⟩
private theorem uBGk : Valid uAIR /\ Priced uAIR :=
  ub9 uAIR (by decide +kernel) (ub8 uAIR ⟨0,0,5482456,26641306,26641310⟩ ⟨0,0,5482456,26641306,26641310⟩ (by decide +kernel))
theorem uDQk:Covers 10 8 10 12 1 (12649/1024) (6385/512):=
  cover_leaf uAIR uBGk.1 uBGk.2
theorem uDQi:Covers 10 8 10 12 1 (783/64) (6385/512):= (join uDQj uDQk)
def uAIS:Plan:=⟨(6385/512),(25/2),2,10,10,8,10,12,1,96975451,13107188,909844792,10000000000,35242105415168,(1/1000),⟨0,0,0,0,26641310,5482456,26641310,456871⟩⟩
private theorem uBGl : Valid uAIS /\ Priced uAIS :=
  ub9 uAIS (by decide +kernel) (ub8 uAIS ⟨0,0,5482456,26641306,26641310⟩ ⟨0,0,5482456,26641306,26641310⟩ (by decide +kernel))
theorem uDQl:Covers 10 8 10 12 1 (6385/512) (25/2):=
  cover_leaf uAIS uBGl.1 uBGl.2
theorem uBiL:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join uDQf (join uDQi uDQl))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAOFa:Plan:=⟨(21/2),(2711/256),2,10,8,4,8,10,0,100981335,11104246,934293618,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uAOFa_ok68 : Valid uAOFa /\ Priced uAOFa :=
  ub9 uAOFa (by decide +kernel) (ub8 uAOFa ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uAOFa_cover:Covers 8 4 8 10 0 (21/2) (2711/256):=
  cover_leaf uAOFa uAOFa_ok68.1 uAOFa_ok68.2
def uAOFb:Plan:=⟨(2711/256),(1367/128),2,10,8,4,8,10,0,100792919,11198454,934293618,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uAOFb_ok68 : Valid uAOFb /\ Priced uAOFb :=
  ub9 uAOFb (by decide +kernel) (ub8 uAOFb ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uAOFb_cover:Covers 8 4 8 10 0 (2711/256) (1367/128):=
  cover_leaf uAOFb uAOFb_ok68.1 uAOFb_ok68.2
theorem uDY7:Covers 8 4 8 10 0 (21/2) (1367/128):=join uAOFa_cover uAOFb_cover
def uAOM:Plan:=⟨(1367/128),(2757/256),2,10,8,4,8,10,0,100604503,11292662,930720790,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMf : Valid uAOM /\ Priced uAOM :=
  ub9 uAOM (by decide +kernel) (ub8 uAOM ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZH:Covers 8 4 8 10 0 (1367/128) (2757/256):=
  cover_leaf uAOM uBMf.1 uBMf.2
def uAON:Plan:=⟨(2757/256),(695/64),2,10,8,4,8,10,0,100416087,11386870,930720790,10000000000,35245714285504,(1/1000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMg : Valid uAON /\ Priced uAON :=
  ub9 uAON (by decide +kernel) (ub8 uAON ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZI:Covers 8 4 8 10 0 (2757/256) (695/64):=
  cover_leaf uAON uBMg.1 uBMg.2
theorem uDZG:Covers 8 4 8 10 0 (1367/128) (695/64):= (join uDZH uDZI)
def uAOOa:Plan:=⟨(695/64),(1401/128),2,10,8,4,8,10,0,100235863,11476982,930720790,10000000000,35245714283520,(1/1000),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem uAOOa_ok68 : Valid uAOOa /\ Priced uAOOa :=
  ub9 uAOOa (by decide +kernel) (ub8 uAOOa ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uAOOa_cover:Covers 8 4 8 10 0 (695/64) (1401/128):=
  cover_leaf uAOOa uAOOa_ok68.1 uAOOa_ok68.2
def uAOOb:Plan:=⟨(1401/128),(353/32),2,10,8,4,8,10,0,100055641,11567093,927175184,10000000000,35245714283520,(1/1000),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem uAOOb_ok68 : Valid uAOOb /\ Priced uAOOb :=
  ub9 uAOOb (by decide +kernel) (ub8 uAOOb ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uAOOb_cover:Covers 8 4 8 10 0 (1401/128) (353/32):=
  cover_leaf uAOOb uAOOb_ok68.1 uAOOb_ok68.2
theorem uDZJ:Covers 8 4 8 10 0 (695/64) (353/32):=join uAOOa_cover uAOOb_cover
def uAOP:Plan:=⟨(353/32),(89/8),2,10,8,4,8,10,0,99859033,11665397,927175184,10000000000,35245714283520,(1/1000),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem uBMi : Valid uAOP /\ Priced uAOP :=
  ub9 uAOP (by decide +kernel) (ub8 uAOP ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZL:Covers 8 4 8 10 0 (353/32) (89/8):=
  cover_leaf uAOP uBMi.1 uBMi.2
def uAOQ:Plan:=⟨(89/8),(359/32),2,10,8,4,8,10,0,99662425,11763701,927175184,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMj : Valid uAOQ /\ Priced uAOQ :=
  ub9 uAOQ (by decide +kernel) (ub8 uAOQ ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZM:Covers 8 4 8 10 0 (89/8) (359/32):=
  cover_leaf uAOQ uBMj.1 uBMj.2
theorem uDZK:Covers 8 4 8 10 0 (353/32) (359/32):= (join uDZL uDZM)
def uAORa:Plan:=⟨(359/32),(2897/256),2,10,8,4,8,10,0,99457625,11866101,923656490,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAORa_ok68 : Valid uAORa /\ Priced uAORa :=
  ub9 uAORa (by decide +kernel) (ub8 uAORa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAORa_cover:Covers 8 4 8 10 0 (359/32) (2897/256):=
  cover_leaf uAORa uAORa_ok68.1 uAORa_ok68.2
def uAORb:Plan:=⟨(2897/256),(1461/128),2,10,8,4,8,10,0,99252825,11968501,923656490,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAORb_ok68 : Valid uAORb /\ Priced uAORb :=
  ub9 uAORb (by decide +kernel) (ub8 uAORb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAORb_cover:Covers 8 4 8 10 0 (2897/256) (1461/128):=
  cover_leaf uAORb uAORb_ok68.1 uAORb_ok68.2
theorem uDZN:Covers 8 4 8 10 0 (359/32) (1461/128):=join uAORa_cover uAORb_cover
def uAOSa:Plan:=⟨(1461/128),(737/64),2,10,8,4,8,10,0,99039833,12074997,920164402,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOSa_ok68 : Valid uAOSa /\ Priced uAOSa :=
  ub9 uAOSa (by decide +kernel) (ub8 uAOSa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOSa_cover:Covers 8 4 8 10 0 (1461/128) (737/64):=
  cover_leaf uAOSa uAOSa_ok68.1 uAOSa_ok68.2
def uAOSb:Plan:=⟨(737/64),(1487/128),2,10,8,4,8,10,0,98826841,12181493,920164402,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOSb_ok68 : Valid uAOSb /\ Priced uAOSb :=
  ub9 uAOSb (by decide +kernel) (ub8 uAOSb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOSb_cover:Covers 8 4 8 10 0 (737/64) (1487/128):=
  cover_leaf uAOSb uAOSb_ok68.1 uAOSb_ok68.2
theorem uDZO:Covers 8 4 8 10 0 (1461/128) (1487/128):=join uAOSa_cover uAOSb_cover
def uAOTa:Plan:=⟨(1487/128),(3001/256),2,10,8,4,8,10,0,98605657,12292085,920164402,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOTa_ok68 : Valid uAOTa /\ Priced uAOTa :=
  ub9 uAOTa (by decide +kernel) (ub8 uAOTa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOTa_cover:Covers 8 4 8 10 0 (1487/128) (3001/256):=
  cover_leaf uAOTa uAOTa_ok68.1 uAOTa_ok68.2
def uAOTb:Plan:=⟨(3001/256),(757/64),2,10,8,4,8,10,0,98384473,12402677,916698619,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOTb_ok68 : Valid uAOTb /\ Priced uAOTb :=
  ub9 uAOTb (by decide +kernel) (ub8 uAOTb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOTb_cover:Covers 8 4 8 10 0 (3001/256) (757/64):=
  cover_leaf uAOTb uAOTb_ok68.1 uAOTb_ok68.2
theorem uDZP:Covers 8 4 8 10 0 (1487/128) (757/64):=join uAOTa_cover uAOTb_cover
def uAOU:Plan:=⟨(757/64),(191/16),2,10,8,4,8,10,0,98155097,12517365,916698619,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMn : Valid uAOU /\ Priced uAOU :=
  ub9 uAOU (by decide +kernel) (ub8 uAOU ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZR:Covers 8 4 8 10 0 (757/64) (191/16):=
  cover_leaf uAOU uBMn.1 uBMn.2
def uAOV:Plan:=⟨(191/16),(771/64),2,10,8,4,8,10,0,97925723,12632052,913258847,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMo : Valid uAOV /\ Priced uAOV :=
  ub9 uAOV (by decide +kernel) (ub8 uAOV ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZS:Covers 8 4 8 10 0 (191/16) (771/64):=
  cover_leaf uAOV uBMo.1 uBMo.2
theorem uDZQ:Covers 8 4 8 10 0 (757/64) (771/64):= (join uDZR uDZS)
def uAOWa:Plan:=⟨(771/64),(389/32),2,10,8,4,8,10,0,97696347,12746740,913258847,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOWa_ok68 : Valid uAOWa /\ Priced uAOWa :=
  ub9 uAOWa (by decide +kernel) (ub8 uAOWa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOWa_cover:Covers 8 4 8 10 0 (771/64) (389/32):=
  cover_leaf uAOWa uAOWa_ok68.1 uAOWa_ok68.2
def uAOWb:Plan:=⟨(389/32),(785/64),2,10,8,4,8,10,0,97466971,12861428,909844792,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOWb_ok68 : Valid uAOWb /\ Priced uAOWb :=
  ub9 uAOWb (by decide +kernel) (ub8 uAOWb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOWb_cover:Covers 8 4 8 10 0 (389/32) (785/64):=
  cover_leaf uAOWb uAOWb_ok68.1 uAOWb_ok68.2
theorem uDZT:Covers 8 4 8 10 0 (771/64) (785/64):=join uAOWa_cover uAOWb_cover
def uAOXa:Plan:=⟨(785/64),(99/8),2,10,8,4,8,10,0,97237595,12976116,909844792,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOXa_ok68 : Valid uAOXa /\ Priced uAOXa :=
  ub9 uAOXa (by decide +kernel) (ub8 uAOXa ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOXa_cover:Covers 8 4 8 10 0 (785/64) (99/8):=
  cover_leaf uAOXa uAOXa_ok68.1 uAOXa_ok68.2
def uAOXb:Plan:=⟨(99/8),(799/64),2,10,8,4,8,10,0,97008219,13090804,909844792,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uAOXb_ok68 : Valid uAOXb /\ Priced uAOXb :=
  ub9 uAOXb (by decide +kernel) (ub8 uAOXb ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uAOXb_cover:Covers 8 4 8 10 0 (99/8) (799/64):=
  cover_leaf uAOXb uAOXb_ok68.1 uAOXb_ok68.2
theorem uDZU:Covers 8 4 8 10 0 (785/64) (799/64):=join uAOXa_cover uAOXb_cover
def uAOGa:Plan:=⟨(799/64),(403/32),2,11,8,4,8,10,0,102685803,13205492,870781654,10000000000,38940000000576,(1/1000),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem uAOGa_ok68 : Valid uAOGa /\ Priced uAOGa :=
  ub9 uAOGa (by decide +kernel) (ub8 uAOGa ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem uAOGa_cover:Covers 8 4 8 10 0 (799/64) (403/32):=
  cover_leaf uAOGa uAOGa_ok68.1 uAOGa_ok68.2
def uAOGb:Plan:=⟨(403/32),(813/64),2,11,8,4,8,10,0,102456427,13320180,867677261,10000000000,38940000000576,(1/1000),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem uAOGb_ok68 : Valid uAOGb /\ Priced uAOGb :=
  ub9 uAOGb (by decide +kernel) (ub8 uAOGb ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem uAOGb_cover:Covers 8 4 8 10 0 (403/32) (813/64):=
  cover_leaf uAOGb uAOGb_ok68.1 uAOGb_ok68.2
theorem uDY8:Covers 8 4 8 10 0 (799/64) (813/64):=join uAOGa_cover uAOGb_cover
def uAOH:Plan:=⟨(813/64),(205/16),2,10,8,4,8,10,0,96320091,13434868,903092691,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMa : Valid uAOH /\ Priced uAOH :=
  ub9 uAOH (by decide +kernel) (ub8 uAOH ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZA:Covers 8 4 8 10 0 (813/64) (205/16):=
  cover_leaf uAOH uBMa.1 uBMa.2
def uAOI:Plan:=⟨(205/16),(827/64),2,10,8,4,8,10,0,96090715,13549556,903092691,10000000000,35242142854848,(1/1000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMb : Valid uAOI /\ Priced uAOI :=
  ub9 uAOI (by decide +kernel) (ub8 uAOI ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZB:Covers 8 4 8 10 0 (205/16) (827/64):=
  cover_leaf uAOI uBMb.1 uBMb.2
theorem uDY9:Covers 8 4 8 10 0 (813/64) (827/64):= (join uDZA uDZB)
def uAOJ:Plan:=⟨(827/64),(417/32),1,8,8,4,8,10,0,77465470,13664243,1033475614,10000000000,23193392857216,(1/1000),⟨683593750,75954861,75954861,0,0,689794147,0,68979415⟩⟩
private theorem uBMc : Valid uAOJ /\ Priced uAOJ :=
  ub9 uAOJ (by decide +kernel) (ub8 uAOJ ⟨0,0,689794147,0,0⟩ ⟨75954861,0,689794147,0,0⟩ (by decide +kernel))
theorem uDZD:Covers 8 4 8 10 0 (827/64) (417/32):=
  cover_leaf uAOJ uBMc.1 uBMc.2
def uAOK:Plan:=⟨(417/32),(841/64),1,8,8,4,8,10,0,77350782,13778931,1033475614,10000000000,23193392857216,(1/1000),⟨683593750,75954861,75954861,0,0,689794147,0,68979415⟩⟩
private theorem uBMd : Valid uAOK /\ Priced uAOK :=
  ub9 uAOK (by decide +kernel) (ub8 uAOK ⟨0,0,689794147,0,0⟩ ⟨75954861,0,689794147,0,0⟩ (by decide +kernel))
theorem uDZE:Covers 8 4 8 10 0 (417/32) (841/64):=
  cover_leaf uAOK uBMd.1 uBMd.2
theorem uDZC:Covers 8 4 8 10 0 (827/64) (841/64):= (join uDZD uDZE)
def uAOL:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70883519,20751300,880229565,10000000000,18104285725696,(1/10000),⟨1015625000,112847222,112847222,0,0,1401289683,0,140128968⟩⟩
private theorem uBMe : Valid uAOL /\ Priced uAOL :=
  ub9 uAOL (by decide +kernel) (ub8 uAOL ⟨0,0,1401289680,0,0⟩ ⟨112847222,0,1401289680,0,0⟩ (by decide +kernel))
theorem uDZF:Covers 8 4 8 10 0 (841/64) (1979/100):=
  cover_leaf uAOL uBMe.1 uBMe.2
theorem uBiy:Covers 8 4 8 10 0 (21/2) (1979/100):= (join (join (join uDY7 (join uDZG uDZJ)) (join (join uDZK uDZN) (join uDZO uDZP))) (join (join uDZQ (join uDZT uDZU)) (join (join uDY8 uDY9) (join uDZC uDZF))))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uAOYa:Plan:=⟨(1203/100),(77721/6400),2,10,10,6,9,12,0,97722233,12733797,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uAOYa_ok68 : Valid uAOYa /\ Priced uAOYa :=
  ub9 uAOYa (by decide +kernel) (ub8 uAOYa ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uAOYa_cover:Covers 10 6 9 12 0 (1203/100) (77721/6400):=
  cover_leaf uAOYa uAOYa_ok68.1 uAOYa_ok68.2
def uAOYb:Plan:=⟨(77721/6400),(1569/128),2,10,10,6,9,12,0,97483355,12853236,913258847,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uAOYb_ok68 : Valid uAOYb /\ Priced uAOYb :=
  ub9 uAOYb (by decide +kernel) (ub8 uAOYb ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uAOYb_cover:Covers 10 6 9 12 0 (77721/6400) (1569/128):=
  cover_leaf uAOYb uAOYb_ok68.1 uAOYb_ok68.2
theorem uDZV:Covers 10 6 9 12 0 (1203/100) (1569/128):=join uAOYa_cover uAOYb_cover
def uAOZ:Plan:=⟨(1569/128),(99/8),2,10,10,6,9,12,0,97237595,12976116,909844792,10000000000,35260000007168,(1/1000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBMs : Valid uAOZ /\ Priced uAOZ :=
  ub9 uAOZ (by decide +kernel) (ub8 uAOZ ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDZX:Covers 10 6 9 12 0 (1569/128) (99/8):=
  cover_leaf uAOZ uBMs.1 uBMs.2
def uAOa:Plan:=⟨(99/8),(1599/128),2,10,10,6,9,12,0,96991835,13098996,909844792,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMt : Valid uAOa /\ Priced uAOa :=
  ub9 uAOa (by decide +kernel) (ub8 uAOa ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZY:Covers 10 6 9 12 0 (99/8) (1599/128):=
  cover_leaf uAOa uBMt.1 uBMt.2
theorem uDZW:Covers 10 6 9 12 0 (1569/128) (1599/128):= (join uDZX uDZY)
def uAOba:Plan:=⟨(1599/128),(3227/256),2,10,10,6,9,12,0,96754267,13217780,906456168,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOba_ok68 : Valid uAOba /\ Priced uAOba :=
  ub9 uAOba (by decide +kernel) (ub8 uAOba ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOba_cover:Covers 10 6 9 12 0 (1599/128) (3227/256):=
  cover_leaf uAOba uAOba_ok68.1 uAOba_ok68.2
def uAObb:Plan:=⟨(3227/256),(407/32),2,10,10,6,9,12,0,96516699,13336564,906456168,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAObb_ok68 : Valid uAObb /\ Priced uAObb :=
  ub9 uAObb (by decide +kernel) (ub8 uAObb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAObb_cover:Covers 10 6 9 12 0 (3227/256) (407/32):=
  cover_leaf uAObb uAObb_ok68.1 uAObb_ok68.2
theorem uDZZ:Covers 10 6 9 12 0 (1599/128) (407/32):=join uAOba_cover uAObb_cover
def uAOca:Plan:=⟨(407/32),(3285/256),2,10,10,6,9,12,0,96279131,13455348,903092691,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOca_ok68 : Valid uAOca /\ Priced uAOca :=
  ub9 uAOca (by decide +kernel) (ub8 uAOca ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOca_cover:Covers 10 6 9 12 0 (407/32) (3285/256):=
  cover_leaf uAOca uAOca_ok68.1 uAOca_ok68.2
def uAOcb:Plan:=⟨(3285/256),(1657/128),2,10,10,6,9,12,0,96041563,13574132,903092691,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOcb_ok68 : Valid uAOcb /\ Priced uAOcb :=
  ub9 uAOcb (by decide +kernel) (ub8 uAOcb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOcb_cover:Covers 10 6 9 12 0 (3285/256) (1657/128):=
  cover_leaf uAOcb uAOcb_ok68.1 uAOcb_ok68.2
theorem uDZa:Covers 10 6 9 12 0 (407/32) (1657/128):=join uAOca_cover uAOcb_cover
def uAOda:Plan:=⟨(1657/128),(1671/128),2,10,10,6,9,12,0,95812189,13688819,899754083,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOda_ok68 : Valid uAOda /\ Priced uAOda :=
  ub9 uAOda (by decide +kernel) (ub8 uAOda ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOda_cover:Covers 10 6 9 12 0 (1657/128) (1671/128):=
  cover_leaf uAOda uAOda_ok68.1 uAOda_ok68.2
def uAOdb:Plan:=⟨(1671/128),(1685/128),2,10,10,6,9,12,0,95582813,13803507,899754083,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOdb_ok68 : Valid uAOdb /\ Priced uAOdb :=
  ub9 uAOdb (by decide +kernel) (ub8 uAOdb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOdb_cover:Covers 10 6 9 12 0 (1671/128) (1685/128):=
  cover_leaf uAOdb uAOdb_ok68.1 uAOdb_ok68.2
theorem uDZb:Covers 10 6 9 12 0 (1657/128) (1685/128):=join uAOda_cover uAOdb_cover
def uAOea:Plan:=⟨(1685/128),(3397/256),2,10,10,6,9,12,0,95361629,13914099,896440069,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOea_ok68 : Valid uAOea /\ Priced uAOea :=
  ub9 uAOea (by decide +kernel) (ub8 uAOea ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOea_cover:Covers 10 6 9 12 0 (1685/128) (3397/256):=
  cover_leaf uAOea uAOea_ok68.1 uAOea_ok68.2
def uAOeb:Plan:=⟨(3397/256),(107/8),2,10,10,6,9,12,0,95140445,14024691,896440069,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uAOeb_ok68 : Valid uAOeb /\ Priced uAOeb :=
  ub9 uAOeb (by decide +kernel) (ub8 uAOeb ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uAOeb_cover:Covers 10 6 9 12 0 (3397/256) (107/8):=
  cover_leaf uAOeb uAOeb_ok68.1 uAOeb_ok68.2
theorem uDZc:Covers 10 6 9 12 0 (1685/128) (107/8):=join uAOea_cover uAOeb_cover
def uAOf:Plan:=⟨(107/8),(1725/128),2,10,10,6,9,12,0,94927453,14131187,896440069,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMy : Valid uAOf /\ Priced uAOf :=
  ub9 uAOf (by decide +kernel) (ub8 uAOf ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZe:Covers 10 6 9 12 0 (107/8) (1725/128):=
  cover_leaf uAOf uBMy.1 uBMy.2
def uAOg:Plan:=⟨(1725/128),(869/64),2,10,10,6,9,12,0,94714461,14237683,893150378,10000000000,35243333367680,(1/1000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMz : Valid uAOg /\ Priced uAOg :=
  ub9 uAOg (by decide +kernel) (ub8 uAOg ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZf:Covers 10 6 9 12 0 (1725/128) (869/64):=
  cover_leaf uAOg uBMz.1 uBMz.2
theorem uDZd:Covers 10 6 9 12 0 (107/8) (869/64):= (join uDZe uDZf)
def uAOh:Plan:=⟨(869/64),(3505/256),1,10,10,6,9,12,0,82680206,14356467,971590799,10000000000,26663333335104,(1/1000),⟨2734375000,303819444,303819444,0,0,596064815,0,49672068⟩⟩
private theorem uBM0 : Valid uAOh /\ Priced uAOh :=
  ub9 uAOh (by decide +kernel) (ub8 uAOh ⟨0,0,596064815,0,0⟩ ⟨303819444,0,596064815,0,0⟩ (by decide +kernel))
theorem uDZh:Covers 10 6 9 12 0 (869/64) (3505/256):=
  cover_leaf uAOh uBM0.1 uBM0.2
def uAOi:Plan:=⟨(3505/256),(1767/128),1,10,10,6,9,12,0,82561422,14475251,971590799,10000000000,26663333332800,(1/1000),⟨0,0,0,0,0,596064815,0,49672068⟩⟩
private theorem uBM1 : Valid uAOi /\ Priced uAOi :=
  ub9 uAOi (by decide +kernel) (ub8 uAOi ⟨0,0,596064815,0,0⟩ ⟨0,0,596064815,0,0⟩ (by decide +kernel))
theorem uDZi:Covers 10 6 9 12 0 (3505/256) (1767/128):=
  cover_leaf uAOi uBM1.1 uBM1.2
theorem uDZg:Covers 10 6 9 12 0 (869/64) (1767/128):= (join uDZh uDZi)
def uAOj:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70883519,20751300,880229565,10000000000,18373333335040,(1/1000),⟨0,0,0,0,0,1307870370,0,108989198⟩⟩
private theorem uBM2 : Valid uAOj /\ Priced uAOj :=
  ub9 uAOj (by decide +kernel) (ub8 uAOj ⟨0,0,1307870370,0,0⟩ ⟨0,0,1307870370,0,0⟩ (by decide +kernel))
theorem uDZj:Covers 10 6 9 12 0 (1767/128) (1979/100):=
  cover_leaf uAOj uBM2.1 uBM2.2
theorem uBiz:Covers 10 6 9 12 0 (1203/100) (1979/100):= (join (join (join uDZV uDZW) (join uDZZ uDZa)) (join (join uDZb uDZc) (join uDZd (join uDZg uDZj))))
end ProximityPrize.SubmissionBinaryLower.uje
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def uANV:Plan:=⟨(631/50),(81509/6400),2,10,10,10,11,12,1,96480983,13354422,906456168,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLo : Valid uANV /\ Priced uANV :=
  ub9 uANV (by decide +kernel) (ub8 uANV ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX3:Covers 10 10 11 12 1 (631/50) (81509/6400):=
  cover_leaf uANV uBLo.1 uBLo.2
def uANW:Plan:=⟨(81509/6400),(1645/128),2,10,10,10,11,12,1,96238171,13475828,903092691,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLp : Valid uANW /\ Priced uANW :=
  ub9 uANW (by decide +kernel) (ub8 uANW ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX4:Covers 10 10 11 12 1 (81509/6400) (1645/128):=
  cover_leaf uANW uBLp.1 uBLp.2
theorem uDX2:Covers 10 10 11 12 1 (631/50) (1645/128):= (join uDX3 uDX4)
def uANX:Plan:=⟨(1645/128),(13277/1024),2,10,10,10,11,12,1,95998555,13595636,903092691,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLq : Valid uANX /\ Priced uANX :=
  ub9 uANX (by decide +kernel) (ub8 uANX ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX6:Covers 10 10 11 12 1 (1645/128) (13277/1024):=
  cover_leaf uANX uBLq.1 uBLq.2
def uANY:Plan:=⟨(13277/1024),(6697/512),2,10,10,10,11,12,1,95758941,13715443,899754083,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLr : Valid uANY /\ Priced uANY :=
  ub9 uANY (by decide +kernel) (ub8 uANY ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX7:Covers 10 10 11 12 1 (13277/1024) (6697/512):=
  cover_leaf uANY uBLr.1 uBLr.2
theorem uDX5:Covers 10 10 11 12 1 (1645/128) (6697/512):= (join uDX6 uDX7)
def uANZ:Plan:=⟨(6697/512),(6753/512),2,10,10,10,11,12,1,95529565,13830131,899754083,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLs : Valid uANZ /\ Priced uANZ :=
  ub9 uANZ (by decide +kernel) (ub8 uANZ ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX9:Covers 10 10 11 12 1 (6697/512) (6753/512):=
  cover_leaf uANZ uBLs.1 uBLs.2
def uANa:Plan:=⟨(6753/512),(133/10),2,10,10,10,11,12,1,95297731,13946048,896440069,10000000000,35240999995392,(1/1000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLt : Valid uANa /\ Priced uANa :=
  ub9 uANa (by decide +kernel) (ub8 uANa ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDYA:Covers 10 10 11 12 1 (6753/512) (133/10):=
  cover_leaf uANa uBLt.1 uBLt.2
theorem uDX8:Covers 10 10 11 12 1 (6697/512) (133/10):= (join uDX9 uDYA)
def uANb:Plan:=⟨(133/10),(229637897/16777200),0,6,10,10,11,12,1,70883519,14352369,1069817641,10000000000,18236363633920,(1/100000),⟨2620738636,291193182,291193182,0,0,1070075758,0,89172980⟩⟩
private theorem uBLu : Valid uANb /\ Priced uANb :=
  ub9 uANb (by decide +kernel) (ub8 uANb ⟨0,0,1070075758,0,0⟩ ⟨291193182,0,1070075758,0,0⟩ (by decide +kernel))
theorem uDYB:Covers 10 10 11 12 1 (133/10) (229637897/16777200):=
  cover_leaf uANb uBLu.1 uBLu.2
theorem uBiv:Covers 10 10 11 12 1 (631/50) (229637897/16777200):= (join (join uDX2 uDX5) (join uDX8 uDYB))
end ProximityPrize.SubmissionBinaryLower.uje
