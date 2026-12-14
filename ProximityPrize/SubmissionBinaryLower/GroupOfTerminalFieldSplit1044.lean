import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.GroupOfLocatorSpectrum6422

-- Source unit TerminalFieldSplit544.lean
section UnitOfTerminalFieldSplit544
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)

def low5 : List BF64 := [elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369]
def high5 : List BF64 := [elt 14420655465752952238,elt 4710471732561905925,elt 10831700162888645672,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881,elt 16764069514853605424,elt 15602645750351760181,elt 10193398186043413672,elt 11578650651619446560,elt 11082109901165224450,elt 644677884509234062,elt 4824954489184847634,1]
private theorem row_eq5 : row21 = plus low5 (shift 7 high5) := by decide +kernel
theorem split5 : Ndom = linear emb low5 + (linear emb high5)^(2^7) := by
  have t := tower_eq (φ:=C) 21 le_rfl (X : Fld[X])
  rw [tower_row,row_eq5,lplus,lshift,subDomPoly_21] at t
  simpa only [linear,eval₂_C_X] using t.symm

end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldSplit544

-- Source unit TerminalFieldSplit644.lean
section UnitOfTerminalFieldSplit644
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)

def low6 : List BF64 := [elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]
def high6 : List BF64 := [elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
private theorem row_eq6 : row21 = plus low6 (shift 8 high6) := by decide +kernel
theorem split6 : Ndom = linear emb low6 + (linear emb high6)^(2^8) := by
  have t := tower_eq (φ:=C) 21 le_rfl (X : Fld[X])
  rw [tower_row,row_eq6,lplus,lshift,subDomPoly_21] at t
  simpa only [linear,eval₂_C_X] using t.symm

end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldSplit644

-- Source unit TerminalFieldSplit1044.lean
section UnitOfTerminalFieldSplit1044
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)

def low10 : List BF64 := [elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859,elt 92055202510182831]
def high10 : List BF64 := [elt 2774053160146792314,elt 8031593149098091057,elt 1626954117443241611,elt 6945055332103790914,elt 9896383770254419902,elt 16930338137087454346,elt 9184863446473525817,elt 16213640378404798014,elt 18050574894283569328,1]
private theorem row_eq10 : row21 = plus low10 (shift 12 high10) := by decide +kernel
theorem split10 : Ndom = linear emb low10 + (linear emb high10)^(2^12) := by
  have t := tower_eq (φ:=C) 21 le_rfl (X : Fld[X])
  rw [tower_row,row_eq10,lplus,lshift,subDomPoly_21] at t
  simpa only [linear,eval₂_C_X] using t.symm
private def gcd10_0 : List BF64 := [elt 15106501456131604877,elt 16495366075478174036,elt 11574401892022233803,elt 2108078730378459559,elt 11438190535924210690,elt 15275790936761994251,elt 8469060716251034310,elt 12063681978009456417,elt 8515907019988231526,elt 5635760456252365029,elt 12412441098559120999]
private theorem certgcd10_0 : combine 2 (elt 1) (elt 92055202510182831) low10 high10 = gcd10_0 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_1 : List BF64 := [elt 15106501456131604877,elt 7124804034204327684,elt 3234641838310750879,elt 9433053213226626093,elt 4325410607961985624,elt 13832377014660227425,elt 9897450749005147222,elt 8817285262794231202,elt 11919089773744121040,elt 1111810239747428149]
private theorem certgcd10_1 : combine 1 (elt 1) (elt 12412441098559120999) gcd10_0 high10 = gcd10_1 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_2 : List BF64 := [elt 11579477031882040919,elt 17360612124067773409,elt 3797436788002331968,elt 13487322730764239111,elt 7055588858752974632,elt 9070047192346661771,elt 17526184174358562435,elt 11840774068290235230,elt 12961414941658779264]
private theorem certgcd10_2 : combine 0 (elt 1) (elt 1111810239747428149) gcd10_1 high10 = gcd10_2 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_3 : List BF64 := [elt 14902943033509586186,elt 13797141072923418356,elt 4944842786214453160,elt 2007571657942919189,elt 13558017685939116038,elt 11758972932360618947,elt 11284361489917888672,elt 3908569931081327986,elt 7766647661374004176]
private theorem certgcd10_3 : combine 1 (elt 17811767336050898589) (elt 1) high10 gcd10_2 = gcd10_3 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_4 : List BF64 := [elt 10653401315805079864,elt 17456263073716726999,elt 15838640618491087408,elt 692652909312153618,elt 1979597791382204002,elt 11037417051152128585,elt 10552502876277498381,elt 11409570852173069963]
private theorem certgcd10_4 : combine 0 (elt 12961414941658779264) (elt 7766647661374004176) gcd10_3 gcd10_2 = gcd10_4 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_5 : List BF64 := [elt 9926005949493934419,elt 18090284580025002531,elt 466497180568729894,elt 14340569901356207211,elt 10755566916232857102,elt 4384081159749788811,elt 3462783209426229395,elt 16548571530320616105]
private theorem certgcd10_5 : combine 1 (elt 14778771677170118772) (elt 12961414941658779264) gcd10_2 gcd10_4 = gcd10_5 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_6 : List BF64 := [elt 11197720745953492859,elt 2235277437319214854,elt 6152668505707452235,elt 290874265094782238,elt 15271731085557254782,elt 16209667634290487131,elt 11000268974075111052]
private theorem certgcd10_6 : combine 0 (elt 11409570852173069963) (elt 16548571530320616105) gcd10_5 gcd10_4 = gcd10_6 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_7 : List BF64 := [elt 1218505136521308399,elt 10484223484821529908,elt 7038505555832668223,elt 18281194298149350427,elt 17082541683468548578,elt 14577270053302096649,elt 9789378885795694530]
private theorem certgcd10_7 : combine 1 (elt 11279194427220422097) (elt 11409570852173069963) gcd10_4 gcd10_6 = gcd10_7 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_8 : List BF64 := [elt 9648753053925498673,elt 6560081467284649759,elt 11638172211914379532,elt 18357219537349130137,elt 17125401210568660849,elt 17988623407375778777]
private theorem certgcd10_8 : combine 0 (elt 11000268974075111052) (elt 9789378885795694530) gcd10_7 gcd10_6 = gcd10_8 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_9 : List BF64 := [elt 2863179423434439215,elt 9724984166955498838,elt 12479630699809232925,elt 2668732703780546686,elt 4275617587294419153,elt 3900528810415749755]
private theorem certgcd10_9 : combine 1 (elt 1574564357611256348) (elt 11000268974075111052) gcd10_6 gcd10_8 = gcd10_9 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_10 : List BF64 := [elt 9108607607494433800,elt 474442185236120812,elt 12333471540327899469,elt 4739889345649281520,elt 2894309947108183271]
private theorem certgcd10_10 : combine 0 (elt 17988623407375778777) (elt 3900528810415749755) gcd10_9 gcd10_8 = gcd10_10 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_11 : List BF64 := [elt 14774922568411780327,elt 11908034960259720339,elt 5658127925660448160,elt 13030502387401586416,elt 3039074390627488984]
private theorem certgcd10_11 : combine 1 (elt 4505141897472348946) (elt 17988623407375778777) gcd10_8 gcd10_10 = gcd10_11 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_12 : List BF64 := [elt 18149698032873847905,elt 17211414058697298123,elt 4144920916635827874,elt 2099366104733923130]
private theorem certgcd10_12 : combine 0 (elt 2894309947108183271) (elt 3039074390627488984) gcd10_11 gcd10_10 = gcd10_12 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_13 : List BF64 := [elt 15676750667439580677,elt 12976673097829699270,elt 3677181656200922041,elt 4158727106741047420]
private theorem certgcd10_13 : combine 1 (elt 594308217286731935) (elt 2894309947108183271) gcd10_10 gcd10_12 = gcd10_13 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_14 : List BF64 := [elt 7828194763663490404,elt 15800407742037503785,elt 1113633499674186179]
private theorem certgcd10_14 : combine 0 (elt 2099366104733923130) (elt 4158727106741047420) gcd10_13 gcd10_12 = gcd10_14 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_15 : List BF64 := [elt 10731328771540574292,elt 1352771873953751502,elt 14052102283484052147]
private theorem certgcd10_15 : combine 1 (elt 5121374416809304501) (elt 2099366104733923130) gcd10_12 gcd10_14 = gcd10_15 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_16 : List BF64 := [elt 4850549991168089363,elt 3596471797603527668]
private theorem certgcd10_16 : combine 0 (elt 1113633499674186179) (elt 14052102283484052147) gcd10_15 gcd10_14 = gcd10_16 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_17 : List BF64 := [elt 3317653127565298790,elt 12037782153829849111]
private theorem certgcd10_17 : combine 1 (elt 3966628451040187303) (elt 1113633499674186179) gcd10_14 gcd10_16 = gcd10_17 ++ List.replicate 1 0 := by decide +kernel
private def gcd10_18 : List BF64 := [elt 2627299341764893037]
private theorem certgcd10_18 : combine 0 (elt 3596471797603527668) (elt 12037782153829849111) gcd10_17 gcd10_16 = gcd10_18 ++ List.replicate 1 0 := by decide +kernel

theorem inject10 {E : Type*} [Field E] [CharP E 2] (ι : BF64 →+* E)
    (x : E) (xlow10 : leval ι low10 x = 0) (xhigh10 : leval ι high10 x = 0) : x = 0 := by
  have xgcd10_0 := lcombine ι 2 1 (elt 1) (elt 92055202510182831) gcd10_0 certgcd10_0 xlow10 xhigh10
  have xgcd10_1 := lcombine ι 1 1 (elt 1) (elt 12412441098559120999) gcd10_1 certgcd10_1 xgcd10_0 xhigh10
  have xgcd10_2 := lcombine ι 0 1 (elt 1) (elt 1111810239747428149) gcd10_2 certgcd10_2 xgcd10_1 xhigh10
  have xgcd10_3 := lcombine ι 1 1 (elt 17811767336050898589) (elt 1) gcd10_3 certgcd10_3 xhigh10 xgcd10_2
  have xgcd10_4 := lcombine ι 0 1 (elt 12961414941658779264) (elt 7766647661374004176) gcd10_4 certgcd10_4 xgcd10_3 xgcd10_2
  have xgcd10_5 := lcombine ι 1 1 (elt 14778771677170118772) (elt 12961414941658779264) gcd10_5 certgcd10_5 xgcd10_2 xgcd10_4
  have xgcd10_6 := lcombine ι 0 1 (elt 11409570852173069963) (elt 16548571530320616105) gcd10_6 certgcd10_6 xgcd10_5 xgcd10_4
  have xgcd10_7 := lcombine ι 1 1 (elt 11279194427220422097) (elt 11409570852173069963) gcd10_7 certgcd10_7 xgcd10_4 xgcd10_6
  have xgcd10_8 := lcombine ι 0 1 (elt 11000268974075111052) (elt 9789378885795694530) gcd10_8 certgcd10_8 xgcd10_7 xgcd10_6
  have xgcd10_9 := lcombine ι 1 1 (elt 1574564357611256348) (elt 11000268974075111052) gcd10_9 certgcd10_9 xgcd10_6 xgcd10_8
  have xgcd10_10 := lcombine ι 0 1 (elt 17988623407375778777) (elt 3900528810415749755) gcd10_10 certgcd10_10 xgcd10_9 xgcd10_8
  have xgcd10_11 := lcombine ι 1 1 (elt 4505141897472348946) (elt 17988623407375778777) gcd10_11 certgcd10_11 xgcd10_8 xgcd10_10
  have xgcd10_12 := lcombine ι 0 1 (elt 2894309947108183271) (elt 3039074390627488984) gcd10_12 certgcd10_12 xgcd10_11 xgcd10_10
  have xgcd10_13 := lcombine ι 1 1 (elt 594308217286731935) (elt 2894309947108183271) gcd10_13 certgcd10_13 xgcd10_10 xgcd10_12
  have xgcd10_14 := lcombine ι 0 1 (elt 2099366104733923130) (elt 4158727106741047420) gcd10_14 certgcd10_14 xgcd10_13 xgcd10_12
  have xgcd10_15 := lcombine ι 1 1 (elt 5121374416809304501) (elt 2099366104733923130) gcd10_15 certgcd10_15 xgcd10_12 xgcd10_14
  have xgcd10_16 := lcombine ι 0 1 (elt 1113633499674186179) (elt 14052102283484052147) gcd10_16 certgcd10_16 xgcd10_15 xgcd10_14
  have xgcd10_17 := lcombine ι 1 1 (elt 3966628451040187303) (elt 1113633499674186179) gcd10_17 certgcd10_17 xgcd10_14 xgcd10_16
  have xgcd10_18 := lcombine ι 0 1 (elt 3596471797603527668) (elt 12037782153829849111) gcd10_18 certgcd10_18 xgcd10_17 xgcd10_16
  have nz : ι (elt 2627299341764893037) ≠ 0 := (_root_.map_ne_zero ι).mpr (by decide +kernel)
  change ι (elt 2627299341764893037) * x + 0 = 0 at xgcd10_18
  exact (mul_eq_zero.mp (by simpa using xgcd10_18 : ι (elt 2627299341764893037) * x = 0)).resolve_left nz

end ProximityPrize.SubmissionBinaryLower.B6444Field
end UnitOfTerminalFieldSplit1044
