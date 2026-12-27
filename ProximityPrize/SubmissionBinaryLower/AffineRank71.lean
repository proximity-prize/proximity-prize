import ProximityPrize.SubmissionBinaryLower.BoostArithmeticQ62
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
open B6444Field Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983]
private theorem eqc0:labels 4 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0, elt 9158326827523393227, elt 6482736654892209697, elt 15876300802673912100, elt 13381561737605908189, elt 16992344487832168176, elt 9497451841950448962, elt 13830569347276752923, elt 2927571725181025902, elt 6465835359994121592]
private theorem eqc1:labels 4 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0, 0, elt 13853645106257191410, elt 17908870440224204909, elt 2969542794763813517, elt 11875116620339056907, elt 789391445589156737, elt 15286385353061923909, elt 13060815038639359912, elt 7752938063327597967, elt 16851890254278694235]
private theorem eqc2:labels 4 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0, 0, 0, elt 8090118790907838002, elt 4959244458758202839, elt 8853641157121574737, elt 12242529151800618435, elt 1728827783438920413, elt 4512669367666593824, elt 13240499667915595434, elt 14980625566574664329, elt 6907510793186970840]
private theorem eqc3:labels 4 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0, 0, 0, 0, elt 15421980679815327348, elt 11593156244546491913, elt 15127147055285575873, elt 13514467798652784003, elt 6616145302695307258, elt 7303409578921105435, elt 16394756586811552425, elt 8574937998528191147, elt 12399655958283915419]
private theorem eqc4:labels 4 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[elt 7749400760350612682, elt 1996493105157908309, elt 17414174628332667191, elt 3175425424908977877, elt 15607252919758498888, elt 1556635814323292854, elt 14975067897373785197, elt 14708047315811519506, elt 42203700401925416, elt 11358436996113392820, elt 17277542053276244951, elt 1584895018686421264, 1]
private theorem eqc5:labels 4 2 low7 high7 (Sum.inr 0)=c5:=by decide +kernel
private def c6:List BF64:=[0, elt 10350846048616532803, elt 6408802207450598605, elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197, elt 6610380169721169096, elt 7445710693482303179, elt 7143937695300394226, elt 4990726079222186732, elt 11060270376076309754, elt 1950452029663107071, elt 840203972272512263, 1]
private theorem eqc6:labels 4 2 low7 high7 (Sum.inr 1)=c6:=by decide +kernel
private def c7:List BF64:=[0, 0, elt 10831700162888645672, elt 12520946048692256141, elt 6499741950313146293, elt 3163616784797158899, elt 8108592117424070881, elt 16764069514853605424, elt 15602645750351760181, elt 10193398186043413672, elt 11578650651619446560, elt 11082109901165224450, elt 644677884509234062, elt 4824954489184847634, 1]
private theorem eqc7:labels 4 2 low7 high7 (Sum.inr 2)=c7:=by decide +kernel
def d0:List BF64:=[elt 7508109156321067418, elt 11505206715342241041, elt 8902598769501723326, elt 1991618987265968931, elt 12474675494218680404]
theorem const0_0: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem const0_1: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const0_2: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const0_3: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const0_4: dot 4 d0 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const0_5: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 1074522060908590840:=by rw[eqc5];decide +kernel
theorem const0_6: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 387041488522666014:=by rw[eqc6];decide +kernel
theorem const0_7: dot 4 d0 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 5045339243370053203:=by rw[eqc7];decide +kernel
def d1:List BF64:=[elt 6977944686524177409, elt 11703199559019040049, elt 6387695519829104994, elt 10360993591024852846, elt 15042874990945583187]
theorem const1_0: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const1_1: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem const1_2: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const1_3: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const1_4: dot 4 d1 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const1_5: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 9171667138452022502:=by rw[eqc5];decide +kernel
theorem const1_6: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 8337153309588274670:=by rw[eqc6];decide +kernel
theorem const1_7: dot 4 d1 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 8339226412449236583:=by rw[eqc7];decide +kernel
def d2:List BF64:=[elt 605471377524013018, elt 11375532132604797410, elt 723527083175008823, elt 10460689228164451209, elt 14139411946956898405]
theorem const2_0: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const2_1: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const2_2: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem const2_3: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const2_4: dot 4 d2 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const2_5: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 7881991909562764362:=by rw[eqc5];decide +kernel
theorem const2_6: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 622622259724323154:=by rw[eqc6];decide +kernel
theorem const2_7: dot 4 d2 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 12458551827283060433:=by rw[eqc7];decide +kernel
def d3:List BF64:=[elt 16584818996523594752, elt 4648404642227552345, elt 16710182663629237937, elt 18190095229412298150, elt 14261429130019414993]
theorem const3_0: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const3_1: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const3_2: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const3_3: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem const3_4: dot 4 d3 (labels 4 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const3_5: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 17853402738240792278:=by rw[eqc5];decide +kernel
theorem const3_6: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 7174997710184244808:=by rw[eqc6];decide +kernel
theorem const3_7: dot 4 d3 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 2434451355739278868:=by rw[eqc7];decide +kernel
def d4:List BF64:=[elt 4400534302390314104, elt 10994365004793167553, elt 16092258961304662632, elt 16782488621550602170, elt 15071013929665536704]
theorem const4_0: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const4_1: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const4_2: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const4_3: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const4_4: dot 4 d4 (labels 4 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem const4_5: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 0)) = elt 12691879768217242245:=by rw[eqc5];decide +kernel
theorem const4_6: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 1)) = elt 15050033436942468185:=by rw[eqc6];decide +kernel
theorem const4_7: dot 4 d4 (labels 4 2 low7 high7 (Sum.inr 2)) = elt 2548378003630840658:=by rw[eqc7];decide +kernel
def d5:List BF64:=[elt 13089480659253527323, elt 6407557320309844142, elt 6262018643908607594, elt 3467115133137777598, elt 1919878330248036810]
theorem const5_0: fixTerm 0 d5 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const5_1: fixTerm 0 d5 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const5_2: fixTerm 0 d5 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const5_3: fixTerm 0 d5 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const5_4: fixTerm 0 d5 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const5_5: fixTerm 0 d5 (Sum.inr 0) = elt 4276081777483313158:=by rw[fixTerm,eqc5];decide +kernel
theorem const5_6: fixTerm 0 d5 (Sum.inr 1) = elt 11631685921788281887:=by rw[fixTerm,eqc6];decide +kernel
theorem const5_7: fixTerm 0 d5 (Sum.inr 2) = elt 6749146947720827536:=by rw[fixTerm,eqc7];decide +kernel
def d6:List BF64:=[elt 9527236712639112750, elt 14382000947623307367, elt 12811585959477159604, elt 3307063009952941559, elt 17184614032135523694]
theorem const6_0: fixTerm 1 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const6_1: fixTerm 1 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const6_2: fixTerm 1 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const6_3: fixTerm 1 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const6_4: fixTerm 1 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const6_5: fixTerm 1 d6 (Sum.inr 0) = elt 13765756526496780116:=by rw[fixTerm,eqc5];decide +kernel
theorem const6_6: fixTerm 1 d6 (Sum.inr 1) = elt 6141881015745780695:=by rw[fixTerm,eqc6];decide +kernel
theorem const6_7: fixTerm 1 d6 (Sum.inr 2) = elt 8237651819292886876:=by rw[fixTerm,eqc7];decide +kernel
def d7:List BF64:=[elt 2154201674943553927, elt 17684801807154415740, elt 10534009611197322754, elt 648053369219133917, elt 3596142494551758754]
theorem const7_0: fixTerm 2 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const7_1: fixTerm 2 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const7_2: fixTerm 2 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const7_3: fixTerm 2 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const7_4: fixTerm 2 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const7_5: fixTerm 2 d7 (Sum.inr 0) = elt 278913601479106957:=by rw[fixTerm,eqc5];decide +kernel
theorem const7_6: fixTerm 2 d7 (Sum.inr 1) = elt 10703953886579992834:=by rw[fixTerm,eqc6];decide +kernel
theorem const7_7: fixTerm 2 d7 (Sum.inr 2) = elt 13711180820464102358:=by rw[fixTerm,eqc7];decide +kernel
def d8:List BF64:=[elt 10163571610037929207, elt 11386574414442164955, elt 15001636223876290464, elt 12733602035519159617, elt 545695027621180344]
theorem const8_0: fixTerm 3 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const8_1: fixTerm 3 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const8_2: fixTerm 3 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const8_3: fixTerm 3 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const8_4: fixTerm 3 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const8_5: fixTerm 3 d8 (Sum.inr 0) = elt 2767132655175459316:=by rw[fixTerm,eqc5];decide +kernel
theorem const8_6: fixTerm 3 d8 (Sum.inr 1) = elt 335114514466586329:=by rw[fixTerm,eqc6];decide +kernel
theorem const8_7: fixTerm 3 d8 (Sum.inr 2) = elt 2275674601716742599:=by rw[fixTerm,eqc7];decide +kernel
def d9:List BF64:=[0, 0, 0, 0, 0]
theorem const9_0: fixTerm 4 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const9_1: fixTerm 4 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const9_2: fixTerm 4 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const9_3: fixTerm 4 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const9_4: fixTerm 4 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const9_5: fixTerm 4 d9 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const9_6: fixTerm 4 d9 (Sum.inr 1) = 1:=by rw[fixTerm,eqc6];decide +kernel
theorem const9_7: fixTerm 4 d9 (Sum.inr 2) = elt 4824954489184847634:=by rw[fixTerm,eqc7];decide +kernel
def d10:List BF64:=[0, 0, 0, 0, 0]
theorem const10_0: fixTerm 5 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const10_1: fixTerm 5 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const10_2: fixTerm 5 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const10_3: fixTerm 5 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const10_4: fixTerm 5 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const10_5: fixTerm 5 d10 (Sum.inr 0) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const10_6: fixTerm 5 d10 (Sum.inr 1) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem const10_7: fixTerm 5 d10 (Sum.inr 2) = 1:=by rw[fixTerm,eqc7];decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointLow73
