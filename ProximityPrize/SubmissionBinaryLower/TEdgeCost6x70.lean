import ProximityPrize.SubmissionBinaryLower.CompanionHaX70
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
open B6444Field Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
private def c0:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983]
private theorem eqc0:labels 5 2 low7 high7 (Sum.inl 0)=c0:=by decide +kernel
private def c1:List BF64:=[0, elt 9158326827523393227, elt 6482736654892209697, elt 15876300802673912100, elt 13381561737605908189, elt 16992344487832168176, elt 9497451841950448962, elt 13830569347276752923, elt 2927571725181025902, elt 6465835359994121592]
private theorem eqc1:labels 5 2 low7 high7 (Sum.inl 1)=c1:=by decide +kernel
private def c2:List BF64:=[0, 0, elt 13853645106257191410, elt 17908870440224204909, elt 2969542794763813517, elt 11875116620339056907, elt 789391445589156737, elt 15286385353061923909, elt 13060815038639359912, elt 7752938063327597967, elt 16851890254278694235]
private theorem eqc2:labels 5 2 low7 high7 (Sum.inl 2)=c2:=by decide +kernel
private def c3:List BF64:=[0, 0, 0, elt 8090118790907838002, elt 4959244458758202839, elt 8853641157121574737, elt 12242529151800618435, elt 1728827783438920413, elt 4512669367666593824, elt 13240499667915595434, elt 14980625566574664329, elt 6907510793186970840]
private theorem eqc3:labels 5 2 low7 high7 (Sum.inl 3)=c3:=by decide +kernel
private def c4:List BF64:=[0, 0, 0, 0, elt 15421980679815327348, elt 11593156244546491913, elt 15127147055285575873, elt 13514467798652784003, elt 6616145302695307258, elt 7303409578921105435, elt 16394756586811552425, elt 8574937998528191147, elt 12399655958283915419]
private theorem eqc4:labels 5 2 low7 high7 (Sum.inl 4)=c4:=by decide +kernel
private def c5:List BF64:=[0, 0, 0, 0, 0, elt 7754372533180802193, elt 13264873530831956743, elt 3101026369605225883, elt 13021247369752489007, elt 13592192480479955076, elt 15684627645196249669, elt 6369380413215208448, elt 15246391253545447221, elt 18029136022333988020]
private theorem eqc5:labels 5 2 low7 high7 (Sum.inl 5)=c5:=by decide +kernel
private def c6:List BF64:=[elt 7749400760350612682, elt 1996493105157908309, elt 17414174628332667191, elt 3175425424908977877, elt 15607252919758498888, elt 1556635814323292854, elt 14975067897373785197, elt 14708047315811519506, elt 42203700401925416, elt 11358436996113392820, elt 17277542053276244951, elt 1584895018686421264, 1]
private theorem eqc6:labels 5 2 low7 high7 (Sum.inr 0)=c6:=by decide +kernel
private def c7:List BF64:=[0, elt 10350846048616532803, elt 6408802207450598605, elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197, elt 6610380169721169096, elt 7445710693482303179, elt 7143937695300394226, elt 4990726079222186732, elt 11060270376076309754, elt 1950452029663107071, elt 840203972272512263, 1]
private theorem eqc7:labels 5 2 low7 high7 (Sum.inr 1)=c7:=by decide +kernel
private def c8:List BF64:=[0, 0, elt 10831700162888645672, elt 12520946048692256141, elt 6499741950313146293, elt 3163616784797158899, elt 8108592117424070881, elt 16764069514853605424, elt 15602645750351760181, elt 10193398186043413672, elt 11578650651619446560, elt 11082109901165224450, elt 644677884509234062, elt 4824954489184847634, 1]
private theorem eqc8:labels 5 2 low7 high7 (Sum.inr 2)=c8:=by decide +kernel
def d0:List BF64:=[elt 2817061605449980996, elt 17722141895798107560, elt 11039098411760585525, elt 17885305454856927762, elt 993004297884358695, elt 2476045340598209967]
theorem const0_0: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 0)) = 1:=by rw[eqc0];decide +kernel
theorem const0_1: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const0_2: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const0_3: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const0_4: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const0_5: dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const0_6: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 5284873151058028868:=by rw[eqc6];decide +kernel
theorem const0_7: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 9661241923344332626:=by rw[eqc7];decide +kernel
theorem const0_8: dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 3111936117581452816:=by rw[eqc8];decide +kernel
def d1:List BF64:=[elt 11495960054171013403, elt 2926246750283172080, elt 9584419636225239491, elt 5887166232216646059, elt 755729082980717301, elt 17215948568925636656]
theorem const1_0: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const1_1: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 1)) = 1:=by rw[eqc1];decide +kernel
theorem const1_2: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const1_3: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const1_4: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const1_5: dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const1_6: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 4525450624038210117:=by rw[eqc6];decide +kernel
theorem const1_7: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 11295569835831173907:=by rw[eqc7];decide +kernel
theorem const1_8: dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 16286818541440127772:=by rw[eqc8];decide +kernel
def d2:List BF64:=[elt 18094521896772793523, elt 16053800509329014518, elt 7411084271384759019, elt 891803248286454122, elt 16638553990217161713, elt 4851223692897429452]
theorem const2_0: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const2_1: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const2_2: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 2)) = 1:=by rw[eqc2];decide +kernel
theorem const2_3: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const2_4: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const2_5: dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const2_6: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 3075520479859117194:=by rw[eqc6];decide +kernel
theorem const2_7: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 9116415853257201863:=by rw[eqc7];decide +kernel
theorem const2_8: dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 4826219093100286082:=by rw[eqc8];decide +kernel
def d3:List BF64:=[elt 2663646386786808592, elt 3191301254807640848, elt 8004030357071917926, elt 6499275423658556158, elt 11598233845934866017, elt 9553794931217901415]
theorem const3_0: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const3_1: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const3_2: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const3_3: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 3)) = 1:=by rw[eqc3];decide +kernel
theorem const3_4: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const3_5: dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const3_6: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 17722049729336737113:=by rw[eqc6];decide +kernel
theorem const3_7: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 4149211038770109193:=by rw[eqc7];decide +kernel
theorem const3_8: dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 4679455265279132497:=by rw[eqc8];decide +kernel
def d4:List BF64:=[elt 18433290188736443679, elt 7467104880084782803, elt 7773839434506300972, elt 14007524289050543001, elt 1091723733646717255, elt 16036725530377268220]
theorem const4_0: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const4_1: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const4_2: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const4_3: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const4_4: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 4)) = 1:=by rw[eqc4];decide +kernel
theorem const4_5: dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 5)) = 0:=by rw[eqc5];decide +kernel
theorem const4_6: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 9152781441111352397:=by rw[eqc6];decide +kernel
theorem const4_7: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 5843246549007903139:=by rw[eqc7];decide +kernel
theorem const4_8: dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 5183357211619902678:=by rw[eqc8];decide +kernel
def d5:List BF64:=[elt 7158511831708217029, elt 13428079325118279368, elt 18178919634472161459, elt 107321920677606897, elt 9237920825127084512, elt 17878807732042717854]
theorem const5_0: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 0)) = 0:=by rw[eqc0];decide +kernel
theorem const5_1: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 1)) = 0:=by rw[eqc1];decide +kernel
theorem const5_2: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 2)) = 0:=by rw[eqc2];decide +kernel
theorem const5_3: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 3)) = 0:=by rw[eqc3];decide +kernel
theorem const5_4: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 4)) = 0:=by rw[eqc4];decide +kernel
theorem const5_5: dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 5)) = 1:=by rw[eqc5];decide +kernel
theorem const5_6: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 0)) = elt 15160021135821277531:=by rw[eqc6];decide +kernel
theorem const5_7: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 1)) = elt 861329631678935818:=by rw[eqc7];decide +kernel
theorem const5_8: dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 2)) = elt 13094298359622854814:=by rw[eqc8];decide +kernel
def d6:List BF64:=[elt 4309449264596855063, elt 10675649042813792712, elt 3652530907629055638, elt 1001496405665736394, elt 16020256046263603324, elt 2450876924697797187]
theorem const6_0: fixTerm 0 d6 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const6_1: fixTerm 0 d6 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const6_2: fixTerm 0 d6 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const6_3: fixTerm 0 d6 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const6_4: fixTerm 0 d6 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const6_5: fixTerm 0 d6 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const6_6: fixTerm 0 d6 (Sum.inr 0) = elt 4800830744747395550:=by rw[fixTerm,eqc6];decide +kernel
theorem const6_7: fixTerm 0 d6 (Sum.inr 1) = elt 17791334446332098663:=by rw[fixTerm,eqc7];decide +kernel
theorem const6_8: fixTerm 0 d6 (Sum.inr 2) = elt 17519912406079907498:=by rw[fixTerm,eqc8];decide +kernel
def d7:List BF64:=[elt 470043548571963408, elt 9704161005004829447, elt 1209131835296808402, elt 8485975395765220888, elt 8792520966285485396, elt 713910408505443653]
theorem const7_0: fixTerm 1 d7 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const7_1: fixTerm 1 d7 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const7_2: fixTerm 1 d7 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const7_3: fixTerm 1 d7 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const7_4: fixTerm 1 d7 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const7_5: fixTerm 1 d7 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const7_6: fixTerm 1 d7 (Sum.inr 0) = elt 10614108507646113532:=by rw[fixTerm,eqc6];decide +kernel
theorem const7_7: fixTerm 1 d7 (Sum.inr 1) = elt 257664181066501583:=by rw[fixTerm,eqc7];decide +kernel
theorem const7_8: fixTerm 1 d7 (Sum.inr 2) = elt 12353974386161777738:=by rw[fixTerm,eqc8];decide +kernel
def d8:List BF64:=[elt 15835095961199897150, elt 5201313257572121917, elt 873523613788284846, elt 9658673316515833877, elt 502415423415302054, elt 15100082952535280231]
theorem const8_0: fixTerm 2 d8 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const8_1: fixTerm 2 d8 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const8_2: fixTerm 2 d8 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const8_3: fixTerm 2 d8 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const8_4: fixTerm 2 d8 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const8_5: fixTerm 2 d8 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const8_6: fixTerm 2 d8 (Sum.inr 0) = elt 13581380411741142073:=by rw[fixTerm,eqc6];decide +kernel
theorem const8_7: fixTerm 2 d8 (Sum.inr 1) = elt 12713593476838091707:=by rw[fixTerm,eqc7];decide +kernel
theorem const8_8: fixTerm 2 d8 (Sum.inr 2) = elt 10466590573335080916:=by rw[fixTerm,eqc8];decide +kernel
def d9:List BF64:=[elt 17178644252490750391, elt 12519017192447851054, elt 16658918910122819280, elt 2726835337288773885, elt 8348271505711220163, elt 12686985803795184806]
theorem const9_0: fixTerm 3 d9 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const9_1: fixTerm 3 d9 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const9_2: fixTerm 3 d9 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const9_3: fixTerm 3 d9 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const9_4: fixTerm 3 d9 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const9_5: fixTerm 3 d9 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const9_6: fixTerm 3 d9 (Sum.inr 0) = elt 3473336957705789380:=by rw[fixTerm,eqc6];decide +kernel
theorem const9_7: fixTerm 3 d9 (Sum.inr 1) = elt 4116110844096889555:=by rw[fixTerm,eqc7];decide +kernel
theorem const9_8: fixTerm 3 d9 (Sum.inr 2) = elt 16275509821378468936:=by rw[fixTerm,eqc8];decide +kernel
def d10:List BF64:=[elt 9001112312016831617, elt 18095556835379389068, elt 3730309563080605026, elt 1687112271908188230, elt 354631342254838786, elt 11633084729287173]
theorem const10_0: fixTerm 4 d10 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const10_1: fixTerm 4 d10 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const10_2: fixTerm 4 d10 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const10_3: fixTerm 4 d10 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const10_4: fixTerm 4 d10 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const10_5: fixTerm 4 d10 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const10_6: fixTerm 4 d10 (Sum.inr 0) = elt 7998894775474008379:=by rw[fixTerm,eqc6];decide +kernel
theorem const10_7: fixTerm 4 d10 (Sum.inr 1) = elt 17557531421723745544:=by rw[fixTerm,eqc7];decide +kernel
theorem const10_8: fixTerm 4 d10 (Sum.inr 2) = elt 16799278633626733949:=by rw[fixTerm,eqc8];decide +kernel
def d11:List BF64:=[0, 0, 0, 0, 0, 0]
theorem const11_0: fixTerm 5 d11 (Sum.inl 0) = 0:=by rw[fixTerm,eqc0];decide +kernel
theorem const11_1: fixTerm 5 d11 (Sum.inl 1) = 0:=by rw[fixTerm,eqc1];decide +kernel
theorem const11_2: fixTerm 5 d11 (Sum.inl 2) = 0:=by rw[fixTerm,eqc2];decide +kernel
theorem const11_3: fixTerm 5 d11 (Sum.inl 3) = 0:=by rw[fixTerm,eqc3];decide +kernel
theorem const11_4: fixTerm 5 d11 (Sum.inl 4) = 0:=by rw[fixTerm,eqc4];decide +kernel
theorem const11_5: fixTerm 5 d11 (Sum.inl 5) = 0:=by rw[fixTerm,eqc5];decide +kernel
theorem const11_6: fixTerm 5 d11 (Sum.inr 0) = 0:=by rw[fixTerm,eqc6];decide +kernel
theorem const11_7: fixTerm 5 d11 (Sum.inr 1) = 0:=by rw[fixTerm,eqc7];decide +kernel
theorem const11_8: fixTerm 5 d11 (Sum.inr 2) = 1:=by rw[fixTerm,eqc8];decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6444Jet.JointTiny73
