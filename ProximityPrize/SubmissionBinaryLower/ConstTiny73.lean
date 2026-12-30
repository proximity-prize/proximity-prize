import ProximityPrize.SubmissionBinaryLower.SlotTiny73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (x y:F)
private def c0:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983]
private theorem CIz:ABT 5 2 AHr AG6 (Sum.inl 0)=c0:=by decide+kernel
private def c1:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592]
private theorem CI0:ABT 5 2 AHr AG6 (Sum.inl 1)=c1:=by decide+kernel
private def c2:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235]
private theorem CI1:ABT 5 2 AHr AG6 (Sum.inl 2)=c2:=by decide+kernel
private def c3:List BF64:=[0,0,0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329,HE 6907510793186970840]
private theorem CI2:ABT 5 2 AHr AG6 (Sum.inl 3)=c3:=by decide+kernel
private def c4:List BF64:=[0,0,0,0,HE 15421980679815327348,HE 11593156244546491913,HE 15127147055285575873,HE 13514467798652784003,HE 6616145302695307258,HE 7303409578921105435,HE 16394756586811552425,HE 8574937998528191147,HE 12399655958283915419]
private theorem CI3:ABT 5 2 AHr AG6 (Sum.inl 4)=c4:=by decide+kernel
private def c5:List BF64:=[0,0,0,0,0,HE 7754372533180802193,HE 13264873530831956743,HE 3101026369605225883,HE 13021247369752489007,HE 13592192480479955076,HE 15684627645196249669,HE 6369380413215208448,HE 15246391253545447221,HE 18029136022333988020]
private theorem CI4:ABT 5 2 AHr AG6 (Sum.inl 5)=c5:=by decide+kernel
private def c6:List BF64:=[HE 7749400760350612682,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
private theorem CI5:ABT 5 2 AHr AG6 (Sum.inr 0)=c6:=by decide+kernel
private def c7:List BF64:=[0,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,1]
private theorem CI6:ABT 5 2 AHr AG6 (Sum.inr 1)=c7:=by decide+kernel
private def c8:List BF64:=[0,0,HE 10831700162888645672,HE 12520946048692256141,HE 6499741950313146293,HE 3163616784797158899,HE 8108592117424070881,HE 16764069514853605424,HE 15602645750351760181,HE 10193398186043413672,HE 11578650651619446560,HE 11082109901165224450,HE 644677884509234062,HE 4824954489184847634,1]
private theorem K2:ABT 5 2 AHr AG6 (Sum.inr 2)=c8:=by decide+kernel
def d0:List BF64:=[HE 2817061605449980996,HE 17722141895798107560,HE 11039098411760585525,HE 17885305454856927762,HE 993004297884358695,HE 2476045340598209967]
theorem JkC:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inl 0))=1:=by rw[CIz];decide+kernel
theorem JkD:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem JkE:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem JkF:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem JkG:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem JkH:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inl 5))=0:=by rw[CI4];decide+kernel
theorem JkI:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inr 0))=HE 5284873151058028868:=by rw[CI5];decide+kernel
theorem JkJ:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inr 1))=HE 9661241923344332626:=by rw[CI6];decide+kernel
theorem RqC:dot 3 d0 (ABT 5 2 AHr AG6 (Sum.inr 2))=HE 3111936117581452816:=by rw[K2];decide+kernel
def d1:List BF64:=[HE 11495960054171013403,HE 2926246750283172080,HE 9584419636225239491,HE 5887166232216646059,HE 755729082980717301,HE 17215948568925636656]
theorem JkS:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem JkT:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inl 1))=1:=by rw[CI0];decide+kernel
theorem JkU:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem JkV:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem JkW:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem JkX:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inl 5))=0:=by rw[CI4];decide+kernel
theorem JkY:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inr 0))=HE 4525450624038210117:=by rw[CI5];decide+kernel
theorem JkZ:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inr 1))=HE 11295569835831173907:=by rw[CI6];decide+kernel
theorem Rpd:dot 3 d1 (ABT 5 2 AHr AG6 (Sum.inr 2))=HE 16286818541440127772:=by rw[K2];decide+kernel
def d2:List BF64:=[HE 18094521896772793523,HE 16053800509329014518,HE 7411084271384759019,HE 891803248286454122,HE 16638553990217161713,HE 4851223692897429452]
theorem Jka:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jkb:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jkc:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inl 2))=1:=by rw[CI1];decide+kernel
theorem Jkd:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem Jke:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem Jkf:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inl 5))=0:=by rw[CI4];decide+kernel
theorem Jkg:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inr 0))=HE 3075520479859117194:=by rw[CI5];decide+kernel
theorem Jkh:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inr 1))=HE 9116415853257201863:=by rw[CI6];decide+kernel
theorem Rpe:dot 3 d2 (ABT 5 2 AHr AG6 (Sum.inr 2))=HE 4826219093100286082:=by rw[K2];decide+kernel
def d3:List BF64:=[HE 2663646386786808592,HE 3191301254807640848,HE 8004030357071917926,HE 6499275423658556158,HE 11598233845934866017,HE 9553794931217901415]
theorem Jki:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jkj:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jkk:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem Jkl:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inl 3))=1:=by rw[CI2];decide+kernel
theorem Jkm:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem Jkn:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inl 5))=0:=by rw[CI4];decide+kernel
theorem Jko:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inr 0))=HE 17722049729336737113:=by rw[CI5];decide+kernel
theorem Jkp:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inr 1))=HE 4149211038770109193:=by rw[CI6];decide+kernel
theorem Rpf:dot 3 d3 (ABT 5 2 AHr AG6 (Sum.inr 2))=HE 4679455265279132497:=by rw[K2];decide+kernel
def d4:List BF64:=[HE 18433290188736443679,HE 7467104880084782803,HE 7773839434506300972,HE 14007524289050543001,HE 1091723733646717255,HE 16036725530377268220]
theorem Jkq:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jkr:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jks:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem Jkt:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem Jku:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inl 4))=1:=by rw[CI3];decide+kernel
theorem Jkv:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inl 5))=0:=by rw[CI4];decide+kernel
theorem Jjx:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inr 0))=HE 9152781441111352397:=by rw[CI5];decide+kernel
theorem Jjy:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inr 1))=HE 5843246549007903139:=by rw[CI6];decide+kernel
theorem Rpg:dot 3 d4 (ABT 5 2 AHr AG6 (Sum.inr 2))=HE 5183357211619902678:=by rw[K2];decide+kernel
def d5:List BF64:=[HE 7158511831708217029,HE 13428079325118279368,HE 18178919634472161459,HE 107321920677606897,HE 9237920825127084512,HE 17878807732042717854]
theorem Jjz:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jj0:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jj1:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem Jj2:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem Jj3:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem Jj4:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inl 5))=1:=by rw[CI4];decide+kernel
theorem Jj5:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inr 0))=HE 15160021135821277531:=by rw[CI5];decide+kernel
theorem Jj6:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inr 1))=HE 861329631678935818:=by rw[CI6];decide+kernel
theorem Rph:dot 3 d5 (ABT 5 2 AHr AG6 (Sum.inr 2))=HE 13094298359622854814:=by rw[K2];decide+kernel
def d6:List BF64:=[HE 4309449264596855063,HE 10675649042813792712,HE 3652530907629055638,HE 1001496405665736394,HE 16020256046263603324,HE 2450876924697797187]
theorem Jk2:ALd 0 d6 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem Jk3:ALd 0 d6 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem Jk4:ALd 0 d6 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem Jk5:ALd 0 d6 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem Jk6:ALd 0 d6 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem Jk7:ALd 0 d6 (Sum.inl 5)=0:=by rw[ALd,CI4];decide+kernel
theorem Jk8:ALd 0 d6 (Sum.inr 0)=HE 4800830744747395550:=by rw[ALd,CI5];decide+kernel
theorem Jk9:ALd 0 d6 (Sum.inr 1)=HE 17791334446332098663:=by rw[ALd,CI6];decide+kernel
theorem RqQ:ALd 0 d6 (Sum.inr 2)=HE 17519912406079907498:=by rw[ALd,K2];decide+kernel
def d7:List BF64:=[HE 470043548571963408,HE 9704161005004829447,HE 1209131835296808402,HE 8485975395765220888,HE 8792520966285485396,HE 713910408505443653]
theorem JlA:ALd 1 d7 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JlB:ALd 1 d7 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JlC:ALd 1 d7 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JlD:ALd 1 d7 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JlE:ALd 1 d7 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JlF:ALd 1 d7 (Sum.inl 5)=0:=by rw[ALd,CI4];decide+kernel
theorem JlG:ALd 1 d7 (Sum.inr 0)=HE 10614108507646113532:=by rw[ALd,CI5];decide+kernel
theorem JlH:ALd 1 d7 (Sum.inr 1)=HE 257664181066501583:=by rw[ALd,CI6];decide+kernel
theorem RqR:ALd 1 d7 (Sum.inr 2)=HE 12353974386161777738:=by rw[ALd,K2];decide+kernel
def d8:List BF64:=[HE 15835095961199897150,HE 5201313257572121917,HE 873523613788284846,HE 9658673316515833877,HE 502415423415302054,HE 15100082952535280231]
theorem JlI:ALd 2 d8 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JlJ:ALd 2 d8 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JlK:ALd 2 d8 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JlL:ALd 2 d8 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JlM:ALd 2 d8 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JlN:ALd 2 d8 (Sum.inl 5)=0:=by rw[ALd,CI4];decide+kernel
theorem JlO:ALd 2 d8 (Sum.inr 0)=HE 13581380411741142073:=by rw[ALd,CI5];decide+kernel
theorem JlP:ALd 2 d8 (Sum.inr 1)=HE 12713593476838091707:=by rw[ALd,CI6];decide+kernel
theorem RqS:ALd 2 d8 (Sum.inr 2)=HE 10466590573335080916:=by rw[ALd,K2];decide+kernel
def d9:List BF64:=[HE 17178644252490750391,HE 12519017192447851054,HE 16658918910122819280,HE 2726835337288773885,HE 8348271505711220163,HE 12686985803795184806]
theorem JlQ:ALd 3 d9 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JlR:ALd 3 d9 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JlS:ALd 3 d9 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JlT:ALd 3 d9 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JlU:ALd 3 d9 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JlV:ALd 3 d9 (Sum.inl 5)=0:=by rw[ALd,CI4];decide+kernel
theorem JlW:ALd 3 d9 (Sum.inr 0)=HE 3473336957705789380:=by rw[ALd,CI5];decide+kernel
theorem JlX:ALd 3 d9 (Sum.inr 1)=HE 4116110844096889555:=by rw[ALd,CI6];decide+kernel
theorem RqT:ALd 3 d9 (Sum.inr 2)=HE 16275509821378468936:=by rw[ALd,K2];decide+kernel
def d10:List BF64:=[HE 9001112312016831617,HE 18095556835379389068,HE 3730309563080605026,HE 1687112271908188230,HE 354631342254838786,HE 11633084729287173]
theorem JkK:ALd 4 d10 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JkL:ALd 4 d10 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JkM:ALd 4 d10 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JkN:ALd 4 d10 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JkO:ALd 4 d10 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JkP:ALd 4 d10 (Sum.inl 5)=0:=by rw[ALd,CI4];decide+kernel
theorem JkQ:ALd 4 d10 (Sum.inr 0)=HE 7998894775474008379:=by rw[ALd,CI5];decide+kernel
theorem JkR:ALd 4 d10 (Sum.inr 1)=HE 17557531421723745544:=by rw[ALd,CI6];decide+kernel
theorem RqD:ALd 4 d10 (Sum.inr 2)=HE 16799278633626733949:=by rw[ALd,K2];decide+kernel
def d11:List BF64:=[0,0,0,0,0,0]
theorem RqE:ALd 5 d11 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem RqF:ALd 5 d11 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem RqG:ALd 5 d11 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem RqH:ALd 5 d11 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem RpX:ALd 5 d11 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem RpY:ALd 5 d11 (Sum.inl 5)=0:=by rw[ALd,CI4];decide+kernel
theorem RpZ:ALd 5 d11 (Sum.inr 0)=0:=by rw[ALd,CI5];decide+kernel
theorem Rpa:ALd 5 d11 (Sum.inr 1)=0:=by rw[ALd,CI6];decide+kernel
theorem Rpb:ALd 5 d11 (Sum.inr 2)=1:=by rw[ALd,K2];decide+kernel
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
