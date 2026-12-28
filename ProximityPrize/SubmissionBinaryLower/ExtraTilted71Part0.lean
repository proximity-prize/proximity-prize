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
def uAKH:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106216031,8493458,971953871,10000000000,34750000004608,(8766736396703/1174080962577825792),⟨1953125000,0,434027778,0,0,0,434027778,54253472⟩⟩
private theorem uBIa : Valid uAKH ∧ Priced uAKH :=
  ub9 uAKH (by decide +kernel) (ub8 uAKH ⟨0,0,0,434027776,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDTH:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf uAKH uBIa.1 uBIa.2
theorem uBim:Covers 6 2 6 8 0 (403/50) (81/10):= uDTH
def uAKI:Plan:=⟨(81/10),(41771/5120),2,8,6,2,7,8,0,94278361,8554693,1065533751,10000000000,28270000049664,(6718053113351/1287121672498839552),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIb : Valid uAKI ∧ Priced uAKI :=
  ub9 uAKI (by decide +kernel) (ub8 uAKI ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTJ:Covers 6 2 7 8 0 (81/10) (41771/5120):=
  cover_leaf uAKI uBIb.1 uBIb.2
def uAKJ:Plan:=⟨(41771/5120),(4207/512),2,8,6,2,7,8,0,94155891,8615928,1065533751,10000000000,28270000049664,(839257290707/160890209062354944),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIc : Valid uAKJ ∧ Priced uAKJ :=
  ub9 uAKJ (by decide +kernel) (ub8 uAKJ ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTK:Covers 6 2 7 8 0 (41771/5120) (4207/512):=
  cover_leaf uAKJ uBIc.1 uBIc.2
theorem uDTI:Covers 6 2 7 8 0 (81/10) (4207/512):= (join uDTJ uDTK)
def uAKe:Plan:=⟨(4207/512),(4237/512),2,8,6,2,7,8,0,94033011,8677368,1065533751,10000000000,28270000049664,(838756270547/160890209062354944),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIx : Valid uAKe ∧ Priced uAKe :=
  ub9 uAKe (by decide +kernel) (ub8 uAKe ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTq:Covers 6 2 7 8 0 (4207/512) (4237/512):=
  cover_leaf uAKe uBIx.1 uBIx.2
def uAKf:Plan:=⟨(4237/512),(4267/512),2,8,6,2,7,8,0,93910131,8738808,1065533751,10000000000,28270000049664,(838255250387/160890209062354944),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIy : Valid uAKf ∧ Priced uAKf :=
  ub9 uAKf (by decide +kernel) (ub8 uAKf ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTr:Covers 6 2 7 8 0 (4237/512) (4267/512):=
  cover_leaf uAKf uBIy.1 uBIy.2
theorem uDTp:Covers 6 2 7 8 0 (4207/512) (4267/512):= (join uDTq uDTr)
def uAK0:Plan:=⟨(4267/512),(4297/512),2,8,6,2,7,8,0,93787251,8800248,1060890899,10000000000,28270000049664,(837754230227/160189161884614656),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJJ : Valid uAK0 ∧ Priced uAK0 :=
  ub9 uAK0 (by decide +kernel) (ub8 uAK0 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUN:Covers 6 2 7 8 0 (4267/512) (4297/512):=
  cover_leaf uAK0 uBJJ.1 uBJJ.2
def uAK1:Plan:=⟨(4297/512),(4327/512),2,8,6,2,7,8,0,93664371,8861688,1060890899,10000000000,28270000049664,(837253210067/160189161884614656),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJK : Valid uAK1 ∧ Priced uAK1 :=
  ub9 uAK1 (by decide +kernel) (ub8 uAK1 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUO:Covers 6 2 7 8 0 (4297/512) (4327/512):=
  cover_leaf uAK1 uBJK.1 uBJK.2
theorem uDUM:Covers 6 2 7 8 0 (4267/512) (4327/512):= (join uDUN uDUO)
def uAK3:Plan:=⟨(4327/512),(1089/128),2,8,6,2,7,8,0,93545587,8921080,1060890899,10000000000,28270000049664,(836768890579/160189161884614656),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJM : Valid uAK3 ∧ Priced uAK3 :=
  ub9 uAK3 (by decide +kernel) (ub8 uAK3 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUR:Covers 6 2 7 8 0 (4327/512) (1089/128):=
  cover_leaf uAK3 uBJM.1 uBJM.2
def uAK4:Plan:=⟨(1089/128),(4385/512),2,8,6,2,7,8,0,93426803,8980472,1060890899,10000000000,28270000049664,(92920507899/17798795764957184),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJN : Valid uAK4 ∧ Priced uAK4 :=
  ub9 uAK4 (by decide +kernel) (ub8 uAK4 ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUS:Covers 6 2 7 8 0 (1089/128) (4385/512):=
  cover_leaf uAK4 uBJN.1 uBJN.2
theorem uDUQ:Covers 6 2 7 8 0 (4327/512) (4385/512):= (join uDUR uDUS)
def uAK5:Plan:=⟨(4385/512),(8827/1024),2,8,6,2,7,8,0,93310067,9038840,1060890899,10000000000,28330000000192,(69479957245/13349096823717888),⟨1041666667,0,208333333,0,147569444,355902778,0,26041667⟩⟩
private theorem uBJO : Valid uAK5 ∧ Priced uAK5 :=
  ub9 uAK5 (by decide +kernel) (ub8 uAK5 ⟨0,0,355902778,0,147569442⟩ ⟨208333333,0,147569447,0,147569444⟩ (by decide +kernel))
theorem uDUU:Covers 6 2 7 8 0 (4385/512) (8827/1024):=
  cover_leaf uAK5 uBJO.1 uBJO.2
def uAK6:Plan:=⟨(8827/1024),(2221/256),2,8,6,2,7,8,0,93193331,9097208,1056288332,10000000000,28330000000192,(23147055615/4430394376060928),⟨1041666667,0,208333333,0,147569444,355902778,0,26041667⟩⟩
private theorem uBJP : Valid uAK6 ∧ Priced uAK6 :=
  ub9 uAK6 (by decide +kernel) (ub8 uAK6 ⟨0,0,355902778,0,147569442⟩ ⟨208333333,0,147569447,0,147569444⟩ (by decide +kernel))
theorem uDUV:Covers 6 2 7 8 0 (8827/1024) (2221/256):=
  cover_leaf uAK6 uBJP.1 uBJP.2
theorem uDUT:Covers 6 2 7 8 0 (4385/512) (2221/256):= (join uDUU uDUV)
def uAK7:Plan:=⟨(2221/256),(4471/512),2,10,6,2,7,8,0,104889747,9156600,964255220,10000000000,35219777777664,(724194291223/97065108630405120),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJQ : Valid uAK7 ∧ Priced uAK7 :=
  ub9 uAK7 (by decide +kernel) (ub8 uAK7 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUX:Covers 6 2 7 8 0 (2221/256) (4471/512):=
  cover_leaf uAK7 uBJQ.1 uBJQ.2
def uAK8:Plan:=⟨(4471/512),(1125/128),2,10,6,2,7,8,0,104770963,9215992,960451449,10000000000,35219777777664,(8664618027319/1160186502051790848),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJR : Valid uAK8 ∧ Priced uAK8 :=
  ub9 uAK8 (by decide +kernel) (ub8 uAK8 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUY:Covers 6 2 7 8 0 (4471/512) (1125/128):=
  cover_leaf uAK8 uBJR.1 uBJR.2
theorem uDUW:Covers 6 2 7 8 0 (2221/256) (1125/128):= (join uDUX uDUY)
def uAK9:Plan:=⟨(1125/128),(1133/128),2,10,6,2,7,8,0,104639891,9281528,960451449,10000000000,35219777777664,(8659310790967/1160186502051790848),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJS : Valid uAK9 ∧ Priced uAK9 :=
  ub9 uAK9 (by decide +kernel) (ub8 uAK9 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUa:Covers 6 2 7 8 0 (1125/128) (1133/128):=
  cover_leaf uAK9 uBJS.1 uBJS.2
def uALA:Plan:=⟨(1133/128),(1141/128),2,10,6,2,7,8,0,104508819,9347064,960451449,10000000000,35219777777664,(8654003554615/1160186502051790848),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJT : Valid uALA ∧ Priced uALA :=
  ub9 uALA (by decide +kernel) (ub8 uALA ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUb:Covers 6 2 7 8 0 (1133/128) (1141/128):=
  cover_leaf uALA uBJT.1 uBJT.2
theorem uDUZ:Covers 6 2 7 8 0 (1125/128) (1141/128):= (join uDUa uDUb)
def uALB:Plan:=⟨(1141/128),(2299/256),2,10,6,2,7,8,0,104369555,9416696,960451449,10000000000,35219777777664,(8648364615991/1160186502051790848),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJU : Valid uALB ∧ Priced uALB :=
  ub9 uALB (by decide +kernel) (ub8 uALB ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUd:Covers 6 2 7 8 0 (1141/128) (2299/256):=
  cover_leaf uALB uBJU.1 uBJU.2
def uALC:Plan:=⟨(2299/256),(579/64),2,10,6,2,7,8,0,104230293,9486327,956677570,10000000000,35219777777664,(8642725758349/1155627808865648640),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJV : Valid uALC ∧ Priced uALC :=
  ub9 uALC (by decide +kernel) (ub8 uALC ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUe:Covers 6 2 7 8 0 (2299/256) (579/64):=
  cover_leaf uALC uBJV.1 uBJV.2
theorem uDUc:Covers 6 2 7 8 0 (1141/128) (579/64):= (join uDUd uDUe)
def uALD:Plan:=⟨(579/64),(1167/128),2,10,6,2,7,8,0,104082837,9560055,956677570,10000000000,35219777777664,(8636755117453/1155627808865648640),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJW : Valid uALD ∧ Priced uALD :=
  ub9 uALD (by decide +kernel) (ub8 uALD ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUg:Covers 6 2 7 8 0 (579/64) (1167/128):=
  cover_leaf uALD uBJW.1 uBJW.2
def uALE:Plan:=⟨(1167/128),(147/16),2,10,6,2,7,8,0,103935381,9633783,956677570,10000000000,35219777777664,(8630784476557/1155627808865648640),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJX : Valid uALE ∧ Priced uALE :=
  ub9 uALE (by decide +kernel) (ub8 uALE ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUh:Covers 6 2 7 8 0 (1167/128) (147/16):=
  cover_leaf uALE uBJX.1 uBJX.2
theorem uDUf:Covers 6 2 7 8 0 (579/64) (147/16):= (join uDUg uDUh)
def uALF:Plan:=⟨(147/16),(9485/1024),2,10,6,2,7,8,0,103777685,9712631,952933232,10000000000,35219777777664,(477998723027/63950266667368448),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJY : Valid uALF ∧ Priced uALF :=
  ub9 uALF (by decide +kernel) (ub8 uALF ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUj:Covers 6 2 7 8 0 (147/16) (9485/1024):=
  cover_leaf uALF uBJY.1 uBJY.2
def uALG:Plan:=⟨(9485/1024),(4781/512),2,10,6,2,7,8,0,103619989,9791479,952933232,10000000000,35219777777664,(477651003347/63950266667368448),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBJZ : Valid uALG ∧ Priced uALG :=
  ub9 uALG (by decide +kernel) (ub8 uALG ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDUk:Covers 6 2 7 8 0 (9485/1024) (4781/512):=
  cover_leaf uALG uBJZ.1 uBJZ.2
theorem uDUi:Covers 6 2 7 8 0 (147/16) (4781/512):= (join uDUj uDUk)
def uAKK:Plan:=⟨(4781/512),(9643/1024),2,10,6,2,7,8,0,103454101,9874423,952933232,10000000000,35219777777664,(477285220307/63950266667368448),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBId : Valid uAKK ∧ Priced uAKK :=
  ub9 uAKK (by decide +kernel) (ub8 uAKK ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTM:Covers 6 2 7 8 0 (4781/512) (9643/1024):=
  cover_leaf uAKK uBId.1 uBId.2
def uAKL:Plan:=⟨(9643/1024),(2431/256),2,10,6,2,7,8,0,103288213,9957367,952933232,10000000000,35219777777664,(476919437267/63950266667368448),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIe : Valid uAKL ∧ Priced uAKL :=
  ub9 uAKL (by decide +kernel) (ub8 uAKL ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTN:Covers 6 2 7 8 0 (9643/1024) (2431/256):=
  cover_leaf uAKL uBIe.1 uBIe.2
theorem uDTL:Covers 6 2 7 8 0 (4781/512) (2431/256):= (join uDTM uDTN)
def uAKM:Plan:=⟨(2431/256),(613/64),2,10,6,2,7,8,0,103116181,10043383,949218090,10000000000,35219777777664,(476540106707/63700947708149760),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIf : Valid uAKM ∧ Priced uAKM :=
  ub9 uAKM (by decide +kernel) (ub8 uAKM ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTP:Covers 6 2 7 8 0 (2431/256) (613/64):=
  cover_leaf uAKM uBIf.1 uBIf.2
def uAKN:Plan:=⟨(613/64),(2473/256),2,10,6,2,7,8,0,102944149,10129399,949218090,10000000000,35219777777664,(476160776147/63700947708149760),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIg : Valid uAKN ∧ Priced uAKN :=
  ub9 uAKN (by decide +kernel) (ub8 uAKN ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTQ:Covers 6 2 7 8 0 (613/64) (2473/256):=
  cover_leaf uAKN uBIg.1 uBIg.2
theorem uDTO:Covers 6 2 7 8 0 (2431/256) (2473/256):= (join uDTP uDTQ)
def uAKO:Plan:=⟨(2473/256),(9979/1024),2,10,6,2,7,8,0,102765973,10218487,949218090,10000000000,35219777777664,(475767898067/63700947708149760),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIh : Valid uAKO ∧ Priced uAKO :=
  ub9 uAKO (by decide +kernel) (ub8 uAKO ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTS:Covers 6 2 7 8 0 (2473/256) (9979/1024):=
  cover_leaf uAKO uBIh.1 uBIh.2
def uAKP:Plan:=⟨(9979/1024),(5033/512),2,10,6,2,7,8,0,102587797,10307575,945531803,10000000000,35219777777664,(2845624339673/380721391051210752),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIi : Valid uAKP ∧ Priced uAKP :=
  ub9 uAKP (by decide +kernel) (ub8 uAKP ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTT:Covers 6 2 7 8 0 (9979/1024) (5033/512):=
  cover_leaf uAKP uBIi.1 uBIi.2
theorem uDTR:Covers 6 2 7 8 0 (2473/256) (5033/512):= (join uDTS uDTT)
def uAKQ:Plan:=⟨(5033/512),(2539/256),2,10,6,2,7,8,0,102403477,10399735,945531803,10000000000,35219777777664,(2843237487833/380721391051210752),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIj : Valid uAKQ ∧ Priced uAKQ :=
  ub9 uAKQ (by decide +kernel) (ub8 uAKQ ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTV:Covers 6 2 7 8 0 (5033/512) (2539/256):=
  cover_leaf uAKQ uBIj.1 uBIj.2
def uAKR:Plan:=⟨(2539/256),(5123/512),2,10,6,2,7,8,0,102219159,10491894,941874037,10000000000,35219777777664,(710212665473/94812144981245952),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIk : Valid uAKR ∧ Priced uAKR :=
  ub9 uAKR (by decide +kernel) (ub8 uAKR ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTW:Covers 6 2 7 8 0 (2539/256) (5123/512):=
  cover_leaf uAKR uBIk.1 uBIk.2
theorem uDTU:Covers 6 2 7 8 0 (5033/512) (5123/512):= (join uDTV uDTW)
def uAKS:Plan:=⟨(5123/512),(10337/1024),2,10,6,2,7,8,0,102032791,10585078,941874037,10000000000,35219777777664,(709609322369/94812144981245952),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIl : Valid uAKS ∧ Priced uAKS :=
  ub9 uAKS (by decide +kernel) (ub8 uAKS ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTY:Covers 6 2 7 8 0 (5123/512) (10337/1024):=
  cover_leaf uAKS uBIl.1 uBIl.2
def uAKT:Plan:=⟨(10337/1024),(2607/256),2,10,6,2,7,8,0,101846423,10678262,941874037,10000000000,35219777777664,(709005979265/94812144981245952),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIm : Valid uAKT ∧ Priced uAKT :=
  ub9 uAKT (by decide +kernel) (ub8 uAKT ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTZ:Covers 6 2 7 8 0 (10337/1024) (2607/256):=
  cover_leaf uAKT uBIm.1 uBIm.2
theorem uDTX:Covers 6 2 7 8 0 (5123/512) (2607/256):= (join uDTY uDTZ)
def uAKU:Plan:=⟨(2607/256),(1315/128),2,10,6,2,7,8,0,101658007,10772470,938244461,10000000000,35219777777664,(33129654937/4427192807718912),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIn : Valid uAKU ∧ Priced uAKU :=
  ub9 uAKU (by decide +kernel) (ub8 uAKU ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTb:Covers 6 2 7 8 0 (2607/256) (1315/128):=
  cover_leaf uAKU uBIn.1 uBIn.2
def uAKV:Plan:=⟨(1315/128),(2653/256),2,10,6,2,7,8,0,101469591,10866678,938244461,10000000000,35219777777664,(33101639833/4427192807718912),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIo : Valid uAKV ∧ Priced uAKV :=
  ub9 uAKV (by decide +kernel) (ub8 uAKV ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTc:Covers 6 2 7 8 0 (1315/128) (2653/256):=
  cover_leaf uAKV uBIo.1 uBIo.2
theorem uDTa:Covers 6 2 7 8 0 (2607/256) (2653/256):= (join uDTb uDTc)
def uAKW:Plan:=⟨(2653/256),(10705/1024),2,10,6,2,7,8,0,101279127,10961910,938244461,10000000000,35219777777664,(4724760031/632456115388416),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIp : Valid uAKW ∧ Priced uAKW :=
  ub9 uAKW (by decide +kernel) (ub8 uAKW ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTe:Covers 6 2 7 8 0 (2653/256) (10705/1024):=
  cover_leaf uAKW uBIp.1 uBIp.2
def uAKX:Plan:=⟨(10705/1024),(5399/512),2,10,6,2,7,8,0,101088663,11057142,934642752,10000000000,35219777777664,(33045000601/4410197812445184),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIq : Valid uAKX ∧ Priced uAKX :=
  ub9 uAKX (by decide +kernel) (ub8 uAKX ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTf:Covers 6 2 7 8 0 (10705/1024) (5399/512):=
  cover_leaf uAKX uBIq.1 uBIq.2
theorem uDTd:Covers 6 2 7 8 0 (2653/256) (5399/512):= (join uDTe uDTf)
def uAKY:Plan:=⟨(5399/512),(5445/512),2,10,6,2,7,8,0,100900247,11151350,934642752,10000000000,35219777777664,(33016985497/4410197812445184),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIr : Valid uAKY ∧ Priced uAKY :=
  ub9 uAKY (by decide +kernel) (ub8 uAKY ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTh:Covers 6 2 7 8 0 (5399/512) (5445/512):=
  cover_leaf uAKY uBIr.1 uBIr.2
def uAKZ:Plan:=⟨(5445/512),(5491/512),2,10,6,2,7,8,0,100711831,11245558,934642752,10000000000,35219777777664,(32988970393/4410197812445184),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIs : Valid uAKZ ∧ Priced uAKZ :=
  ub9 uAKZ (by decide +kernel) (ub8 uAKZ ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTi:Covers 6 2 7 8 0 (5445/512) (5491/512):=
  cover_leaf uAKZ uBIs.1 uBIs.2
theorem uDTg:Covers 6 2 7 8 0 (5399/512) (5491/512):= (join uDTh uDTi)
def uAKa:Plan:=⟨(5491/512),(11073/1024),2,10,6,2,7,8,0,100525463,11338742,931068589,10000000000,35219777777664,(1052376146827/140586649456214016),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIt : Valid uAKa ∧ Priced uAKa :=
  ub9 uAKa (by decide +kernel) (ub8 uAKa ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTk:Covers 6 2 7 8 0 (5491/512) (11073/1024):=
  cover_leaf uAKa uBIt.1 uBIt.2
def uAKb:Plan:=⟨(11073/1024),(2791/256),2,10,6,2,7,8,0,100339095,11431926,931068589,10000000000,35219777777664,(350502867929/46862216485404672),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIu : Valid uAKb ∧ Priced uAKb :=
  ub9 uAKb (by decide +kernel) (ub8 uAKb ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTl:Covers 6 2 7 8 0 (11073/1024) (2791/256):=
  cover_leaf uAKb uBIu.1 uBIu.2
theorem uDTj:Covers 6 2 7 8 0 (5491/512) (2791/256):= (join uDTk uDTl)
def uAKc:Plan:=⟨(2791/256),(11255/1024),2,10,6,2,7,8,0,100152727,11525110,931068589,10000000000,35219777777664,(1050641060747/140586649456214016),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIv : Valid uAKc ∧ Priced uAKc :=
  ub9 uAKc (by decide +kernel) (ub8 uAKc ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTn:Covers 6 2 7 8 0 (2791/256) (11255/1024):=
  cover_leaf uAKc uBIv.1 uBIv.2
def uAKd:Plan:=⟨(11255/1024),(5673/512),2,10,6,2,7,8,0,99966361,11618293,927521658,10000000000,35219777777664,(1049773527017/140051080808497152),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIw : Valid uAKd ∧ Priced uAKd :=
  ub9 uAKd (by decide +kernel) (ub8 uAKd ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTo:Covers 6 2 7 8 0 (11255/1024) (5673/512):=
  cover_leaf uAKd uBIw.1 uBIw.2
theorem uDTm:Covers 6 2 7 8 0 (2791/256) (5673/512):= (join uDTn uDTo)
def uAKg:Plan:=⟨(5673/512),(5721/512),2,10,6,2,7,8,0,99769753,11716597,927521658,10000000000,35219777777664,(1048858316777/140051080808497152),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIz : Valid uAKg ∧ Priced uAKg :=
  ub9 uAKg (by decide +kernel) (ub8 uAKg ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTt:Covers 6 2 7 8 0 (5673/512) (5721/512):=
  cover_leaf uAKg uBIz.1 uBIz.2
def uAKh:Plan:=⟨(5721/512),(5769/512),2,10,6,2,7,8,0,99573145,11814901,924001649,10000000000,35219777777664,(1045600115135/139519577246662656),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI0 : Valid uAKh ∧ Priced uAKh :=
  ub9 uAKh (by decide +kernel) (ub8 uAKh ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTu:Covers 6 2 7 8 0 (5721/512) (5769/512):=
  cover_leaf uAKh uBI0.1 uBI0.2
theorem uDTs:Covers 6 2 7 8 0 (5673/512) (5769/512):= (join uDTt uDTu)
def uAKi:Plan:=⟨(5769/512),(1455/128),2,10,6,2,7,8,0,99364249,11919349,924001649,10000000000,35219777777664,(1044647758271/139519577246662656),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI1 : Valid uAKi ∧ Priced uAKi :=
  ub9 uAKi (by decide +kernel) (ub8 uAKi ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTw:Covers 6 2 7 8 0 (5769/512) (1455/128):=
  cover_leaf uAKi uBI1.1 uBI1.2
def uAKj:Plan:=⟨(1455/128),(5871/512),2,10,6,2,7,8,0,99155353,12023797,924001649,10000000000,35219777777664,(1043695401407/139519577246662656),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI2 : Valid uAKj ∧ Priced uAKj :=
  ub9 uAKj (by decide +kernel) (ub8 uAKj ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTx:Covers 6 2 7 8 0 (1455/128) (5871/512):=
  cover_leaf uAKj uBI2.1 uBI2.2
theorem uDTv:Covers 6 2 7 8 0 (5769/512) (5871/512):= (join uDTw uDTx)
def uAKk:Plan:=⟨(5871/512),(1481/128),2,10,6,2,7,8,0,98938265,12132341,920508256,10000000000,35219777777664,(1042705697215/138992092566257664),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI3 : Valid uAKk ∧ Priced uAKk :=
  ub9 uAKk (by decide +kernel) (ub8 uAKk ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTz:Covers 6 2 7 8 0 (5871/512) (1481/128):=
  cover_leaf uAKk uBI3.1 uBI3.2
def uAKl:Plan:=⟨(1481/128),(5977/512),2,10,6,2,7,8,0,98721177,12240885,920508256,10000000000,35219777777664,(115746221447/15443565840695296),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI4 : Valid uAKl ∧ Priced uAKl :=
  ub9 uAKl (by decide +kernel) (ub8 uAKl ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT0:Covers 6 2 7 8 0 (1481/128) (5977/512):=
  cover_leaf uAKl uBI4.1 uBI4.2
theorem uDTy:Covers 6 2 7 8 0 (5871/512) (5977/512):= (join uDTz uDT0)
def uAKm:Plan:=⟨(5977/512),(377/32),2,10,6,2,7,8,0,98495897,12353525,917041179,10000000000,35219777777664,(2076799792321/276937162937597952),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI5 : Valid uAKm ∧ Priced uAKm :=
  ub9 uAKm (by decide +kernel) (ub8 uAKm ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT2:Covers 6 2 7 8 0 (5977/512) (377/32):=
  cover_leaf uAKm uBI5.1 uBI5.2
def uAKn:Plan:=⟨(377/32),(6087/512),2,10,6,2,7,8,0,98270617,12466165,917041179,10000000000,35219777777664,(2074791111361/276937162937597952),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI6 : Valid uAKn ∧ Priced uAKn :=
  ub9 uAKn (by decide +kernel) (ub8 uAKn ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT3:Covers 6 2 7 8 0 (377/32) (6087/512):=
  cover_leaf uAKn uBI6.1 uBI6.2
theorem uDT1:Covers 6 2 7 8 0 (5977/512) (6087/512):= (join uDT2 uDT3)
def uAKo:Plan:=⟨(6087/512),(12287/1024),2,10,6,2,7,8,0,98039193,12581877,917041179,10000000000,35219777777664,(2072727648193/276937162937597952),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI7 : Valid uAKo ∧ Priced uAKo :=
  ub9 uAKo (by decide +kernel) (ub8 uAKo ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT5:Covers 6 2 7 8 0 (6087/512) (12287/1024):=
  cover_leaf uAKo uBI7.1 uBI7.2
def uAKp:Plan:=⟨(12287/1024),(775/64),2,10,6,2,7,8,0,97807771,12697588,913600121,10000000000,35219777777664,(8282656811431/1103591992870305792),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI8 : Valid uAKp ∧ Priced uAKp :=
  ub9 uAKp (by decide +kernel) (ub8 uAKp ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT6:Covers 6 2 7 8 0 (12287/1024) (775/64):=
  cover_leaf uAKp uBI8.1 uBI8.2
theorem uDT4:Covers 6 2 7 8 0 (6087/512) (775/64):= (join uDT5 uDT6)
def uAKq:Plan:=⟨(775/64),(6257/512),2,10,6,2,7,8,0,97574299,12814324,913600121,10000000000,35219777777664,(8274329915815/1103591992870305792),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI9 : Valid uAKq ∧ Priced uAKq :=
  ub9 uAKq (by decide +kernel) (ub8 uAKq ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT8:Covers 6 2 7 8 0 (775/64) (6257/512):=
  cover_leaf uAKq uBI9.1 uBI9.2
def uAKr:Plan:=⟨(6257/512),(3157/256),2,10,6,2,7,8,0,97340827,12931060,910184790,10000000000,35219777777664,(229115804417/30540733643489280),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJA : Valid uAKr ∧ Priced uAKr :=
  ub9 uAKr (by decide +kernel) (ub8 uAKr ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT9:Covers 6 2 7 8 0 (6257/512) (3157/256):=
  cover_leaf uAKr uBJA.1 uBJA.2
theorem uDT7:Covers 6 2 7 8 0 (775/64) (3157/256):= (join uDT8 uDT9)
def uAKs:Plan:=⟨(3157/256),(6371/512),2,10,6,2,7,8,0,97107355,13047796,910184790,10000000000,35219777777664,(228889375489/30540733643489280),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJB : Valid uAKs ∧ Priced uAKs :=
  ub9 uAKs (by decide +kernel) (ub8 uAKs ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUB:Covers 6 2 7 8 0 (3157/256) (6371/512):=
  cover_leaf uAKs uBJB.1 uBJB.2
def uAKt:Plan:=⟨(6371/512),(1607/128),2,10,6,2,7,8,0,96873883,13164532,906794900,10000000000,35219777777664,(228662946561/30426987809996800),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJC : Valid uAKt ∧ Priced uAKt :=
  ub9 uAKt (by decide +kernel) (ub8 uAKt ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUC:Covers 6 2 7 8 0 (6371/512) (1607/128):=
  cover_leaf uAKt uBJC.1 uBJC.2
theorem uDUA:Covers 6 2 7 8 0 (3157/256) (1607/128):= (join uDUB uDUC)
def uAKu:Plan:=⟨(1607/128),(1621/128),2,10,6,2,7,8,0,96644507,13279220,906794900,10000000000,35219777777664,(685321470211/91280963429990400),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJD : Valid uAKu ∧ Priced uAKu :=
  ub9 uAKu (by decide +kernel) (ub8 uAKu ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUE:Covers 6 2 7 8 0 (1607/128) (1621/128):=
  cover_leaf uAKu uBJD.1 uBJD.2
def uAKv:Plan:=⟨(1621/128),(1635/128),2,10,6,2,7,8,0,96415131,13393908,903430166,10000000000,35219777777664,(910924750477/121256344287182848),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJE : Valid uAKv ∧ Priced uAKv :=
  ub9 uAKv (by decide +kernel) (ub8 uAKv ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUF:Covers 6 2 7 8 0 (1621/128) (1635/128):=
  cover_leaf uAKv uBJE.1 uBJE.2
theorem uDUD:Covers 6 2 7 8 0 (1607/128) (1635/128):= (join uDUE uDUF)
def uAKw:Plan:=⟨(1635/128),(13191/1024),2,10,6,2,7,8,0,96187803,13507572,903430166,10000000000,35219777777664,(910062798477/121256344287182848),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJF : Valid uAKw ∧ Priced uAKw :=
  ub9 uAKw (by decide +kernel) (ub8 uAKw ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUH:Covers 6 2 7 8 0 (1635/128) (13191/1024):=
  cover_leaf uAKw uBJF.1 uBJF.2
def uAKx:Plan:=⟨(13191/1024),(6651/512),2,10,6,2,7,8,0,95960475,13621236,903430166,10000000000,35219777777664,(909200846477/121256344287182848),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJG : Valid uAKx ∧ Priced uAKx :=
  ub9 uAKx (by decide +kernel) (ub8 uAKx ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUI:Covers 6 2 7 8 0 (13191/1024) (6651/512):=
  cover_leaf uAKx uBJG.1 uBJG.2
theorem uDUG:Covers 6 2 7 8 0 (1635/128) (6651/512):= (join uDUH uDUI)
def uAKy:Plan:=⟨(6651/512),(13429/1024),1,8,6,2,7,8,0,77388190,13751283,1033861811,10000000000,23177500000960,(2038257675749/624431625022734336),⟨683593750,75954861,75954861,0,0,772569444,0,96571181⟩⟩
private theorem uBJH : Valid uAKy ∧ Priced uAKy :=
  ub9 uAKy (by decide +kernel) (ub8 uAKy ⟨0,0,772569444,0,0⟩ ⟨75954861,0,772569444,0,0⟩ (by decide +kernel))
theorem uDUK:Covers 6 2 7 8 0 (6651/512) (13429/1024):=
  cover_leaf uAKy uBJH.1 uBJH.2
def uAKz:Plan:=⟨(13429/1024),(3389/256),1,8,6,2,7,8,0,77258142,13881331,1029490299,10000000000,23177500000960,(2036840770277/621791320184193024),⟨683593750,75954861,75954861,0,0,772569444,0,96571181⟩⟩
private theorem uBJI : Valid uAKz ∧ Priced uAKz :=
  ub9 uAKz (by decide +kernel) (ub8 uAKz ⟨0,0,772569444,0,0⟩ ⟨75954861,0,772569444,0,0⟩ (by decide +kernel))
theorem uDUL:Covers 6 2 7 8 0 (13429/1024) (3389/256):=
  cover_leaf uAKz uBJI.1 uBJI.2
theorem uDUJ:Covers 6 2 7 8 0 (6651/512) (3389/256):= (join uDUK uDUL)
def uAK2:Plan:=⟨(3389/256),(1979/100),0,6,6,2,7,8,0,70891199,20751300,880558496,10000000000,18072000001408,(271100640219/118186560704217088),⟨1015625000,112847222,112847222,0,0,1569444444,0,196180556⟩⟩
private theorem uBJL : Valid uAK2 ∧ Priced uAK2 :=
  ub9 uAK2 (by decide +kernel) (ub8 uAK2 ⟨0,0,1569444444,0,0⟩ ⟨112847222,0,1569444444,0,0⟩ (by decide +kernel))
theorem uDUP:Covers 6 2 7 8 0 (3389/256) (1979/100):=
  cover_leaf uAK2 uBJL.1 uBJL.2
theorem uBin:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join uDTI (join uDTp uDUM)) (join (join uDUQ uDUT) (join uDUW uDUZ))) (join (join (join uDUc uDUf) (join uDUi uDTL)) (join (join uDTO uDTR) (join uDTU uDTX)))) (join (join (join (join uDTa uDTd) (join uDTg uDTj)) (join (join uDTm uDTs) (join uDTv uDTy))) (join (join (join uDT1 uDT4) (join uDT7 uDUA)) (join (join uDUD uDUG) (join uDUJ uDUP)))))
