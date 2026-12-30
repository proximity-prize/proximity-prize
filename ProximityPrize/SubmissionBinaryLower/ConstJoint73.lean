import ProximityPrize.SubmissionBinaryLower.SlotJoint73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (x y:F)
private def c0:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983]
private theorem CIz:ABT 4 2 AHr AG6 (Sum.inl 0)=c0:=by decide+kernel
private def c1:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592]
private theorem CI0:ABT 4 2 AHr AG6 (Sum.inl 1)=c1:=by decide+kernel
private def c2:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235]
private theorem CI1:ABT 4 2 AHr AG6 (Sum.inl 2)=c2:=by decide+kernel
private def c3:List BF64:=[0,0,0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329,HE 6907510793186970840]
private theorem CI2:ABT 4 2 AHr AG6 (Sum.inl 3)=c3:=by decide+kernel
private def c4:List BF64:=[0,0,0,0,HE 15421980679815327348,HE 11593156244546491913,HE 15127147055285575873,HE 13514467798652784003,HE 6616145302695307258,HE 7303409578921105435,HE 16394756586811552425,HE 8574937998528191147,HE 12399655958283915419]
private theorem CI3:ABT 4 2 AHr AG6 (Sum.inl 4)=c4:=by decide+kernel
private def c5:List BF64:=[HE 7749400760350612682,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
private theorem CI4:ABT 4 2 AHr AG6 (Sum.inr 0)=c5:=by decide+kernel
private def c6:List BF64:=[0,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,1]
private theorem CI5:ABT 4 2 AHr AG6 (Sum.inr 1)=c6:=by decide+kernel
private def c7:List BF64:=[0,0,HE 10831700162888645672,HE 12520946048692256141,HE 6499741950313146293,HE 3163616784797158899,HE 8108592117424070881,HE 16764069514853605424,HE 15602645750351760181,HE 10193398186043413672,HE 11578650651619446560,HE 11082109901165224450,HE 644677884509234062,HE 4824954489184847634,1]
private theorem CI6:ABT 4 2 AHr AG6 (Sum.inr 2)=c7:=by decide+kernel
def d0:List BF64:=[HE 7508109156321067418,HE 11505206715342241041,HE 8902598769501723326,HE 1991618987265968931,HE 12474675494218680404]
theorem JkC:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inl 0))=1:=by rw[CIz];decide+kernel
theorem JkD:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem JkE:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem JkF:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem JkG:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem JkH:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inr 0))=HE 1074522060908590840:=by rw[CI4];decide+kernel
theorem JkI:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inr 1))=HE 387041488522666014:=by rw[CI5];decide+kernel
theorem JkJ:dot 4 d0 (ABT 4 2 AHr AG6 (Sum.inr 2))=HE 5045339243370053203:=by rw[CI6];decide+kernel
def d1:List BF64:=[HE 6977944686524177409,HE 11703199559019040049,HE 6387695519829104994,HE 10360993591024852846,HE 15042874990945583187]
theorem JkS:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem JkT:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inl 1))=1:=by rw[CI0];decide+kernel
theorem JkU:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem JkV:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem JkW:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem JkX:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inr 0))=HE 9171667138452022502:=by rw[CI4];decide+kernel
theorem JkY:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inr 1))=HE 8337153309588274670:=by rw[CI5];decide+kernel
theorem JkZ:dot 4 d1 (ABT 4 2 AHr AG6 (Sum.inr 2))=HE 8339226412449236583:=by rw[CI6];decide+kernel
def d2:List BF64:=[HE 605471377524013018,HE 11375532132604797410,HE 723527083175008823,HE 10460689228164451209,HE 14139411946956898405]
theorem Jka:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jkb:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jkc:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inl 2))=1:=by rw[CI1];decide+kernel
theorem Jkd:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem Jke:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem Jkf:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inr 0))=HE 7881991909562764362:=by rw[CI4];decide+kernel
theorem Jkg:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inr 1))=HE 622622259724323154:=by rw[CI5];decide+kernel
theorem Jkh:dot 4 d2 (ABT 4 2 AHr AG6 (Sum.inr 2))=HE 12458551827283060433:=by rw[CI6];decide+kernel
def d3:List BF64:=[HE 16584818996523594752,HE 4648404642227552345,HE 16710182663629237937,HE 18190095229412298150,HE 14261429130019414993]
theorem Jki:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jkj:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jkk:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem Jkl:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inl 3))=1:=by rw[CI2];decide+kernel
theorem Jkm:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inl 4))=0:=by rw[CI3];decide+kernel
theorem Jkn:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inr 0))=HE 17853402738240792278:=by rw[CI4];decide+kernel
theorem Jko:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inr 1))=HE 7174997710184244808:=by rw[CI5];decide+kernel
theorem Jkp:dot 4 d3 (ABT 4 2 AHr AG6 (Sum.inr 2))=HE 2434451355739278868:=by rw[CI6];decide+kernel
def d4:List BF64:=[HE 4400534302390314104,HE 10994365004793167553,HE 16092258961304662632,HE 16782488621550602170,HE 15071013929665536704]
theorem Jkq:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inl 0))=0:=by rw[CIz];decide+kernel
theorem Jkr:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inl 1))=0:=by rw[CI0];decide+kernel
theorem Jks:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inl 2))=0:=by rw[CI1];decide+kernel
theorem Jkt:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inl 3))=0:=by rw[CI2];decide+kernel
theorem Jku:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inl 4))=1:=by rw[CI3];decide+kernel
theorem Jkv:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inr 0))=HE 12691879768217242245:=by rw[CI4];decide+kernel
theorem Jjx:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inr 1))=HE 15050033436942468185:=by rw[CI5];decide+kernel
theorem Jjy:dot 4 d4 (ABT 4 2 AHr AG6 (Sum.inr 2))=HE 2548378003630840658:=by rw[CI6];decide+kernel
def d5:List BF64:=[HE 13089480659253527323,HE 6407557320309844142,HE 6262018643908607594,HE 3467115133137777598,HE 1919878330248036810]
theorem Jjz:ALd 0 d5 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem Jj0:ALd 0 d5 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem Jj1:ALd 0 d5 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem Jj2:ALd 0 d5 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem Jj3:ALd 0 d5 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem Jj4:ALd 0 d5 (Sum.inr 0)=HE 4276081777483313158:=by rw[ALd,CI4];decide+kernel
theorem Jj5:ALd 0 d5 (Sum.inr 1)=HE 11631685921788281887:=by rw[ALd,CI5];decide+kernel
theorem Jj6:ALd 0 d5 (Sum.inr 2)=HE 6749146947720827536:=by rw[ALd,CI6];decide+kernel
def d6:List BF64:=[HE 9527236712639112750,HE 14382000947623307367,HE 12811585959477159604,HE 3307063009952941559,HE 17184614032135523694]
theorem Jk2:ALd 1 d6 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem Jk3:ALd 1 d6 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem Jk4:ALd 1 d6 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem Jk5:ALd 1 d6 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem Jk6:ALd 1 d6 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem Jk7:ALd 1 d6 (Sum.inr 0)=HE 13765756526496780116:=by rw[ALd,CI4];decide+kernel
theorem Jk8:ALd 1 d6 (Sum.inr 1)=HE 6141881015745780695:=by rw[ALd,CI5];decide+kernel
theorem Jk9:ALd 1 d6 (Sum.inr 2)=HE 8237651819292886876:=by rw[ALd,CI6];decide+kernel
def d7:List BF64:=[HE 2154201674943553927,HE 17684801807154415740,HE 10534009611197322754,HE 648053369219133917,HE 3596142494551758754]
theorem JlA:ALd 2 d7 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JlB:ALd 2 d7 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JlC:ALd 2 d7 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JlD:ALd 2 d7 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JlE:ALd 2 d7 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JlF:ALd 2 d7 (Sum.inr 0)=HE 278913601479106957:=by rw[ALd,CI4];decide+kernel
theorem JlG:ALd 2 d7 (Sum.inr 1)=HE 10703953886579992834:=by rw[ALd,CI5];decide+kernel
theorem JlH:ALd 2 d7 (Sum.inr 2)=HE 13711180820464102358:=by rw[ALd,CI6];decide+kernel
def d8:List BF64:=[HE 10163571610037929207,HE 11386574414442164955,HE 15001636223876290464,HE 12733602035519159617,HE 545695027621180344]
theorem JlI:ALd 3 d8 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JlJ:ALd 3 d8 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JlK:ALd 3 d8 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JlL:ALd 3 d8 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JlM:ALd 3 d8 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JlN:ALd 3 d8 (Sum.inr 0)=HE 2767132655175459316:=by rw[ALd,CI4];decide+kernel
theorem JlO:ALd 3 d8 (Sum.inr 1)=HE 335114514466586329:=by rw[ALd,CI5];decide+kernel
theorem JlP:ALd 3 d8 (Sum.inr 2)=HE 2275674601716742599:=by rw[ALd,CI6];decide+kernel
def d9:List BF64:=[0,0,0,0,0]
theorem JlQ:ALd 4 d9 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JlR:ALd 4 d9 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JlS:ALd 4 d9 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JlT:ALd 4 d9 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JlU:ALd 4 d9 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JlV:ALd 4 d9 (Sum.inr 0)=0:=by rw[ALd,CI4];decide+kernel
theorem JlW:ALd 4 d9 (Sum.inr 1)=1:=by rw[ALd,CI5];decide+kernel
theorem JlX:ALd 4 d9 (Sum.inr 2)=HE 4824954489184847634:=by rw[ALd,CI6];decide+kernel
def d10:List BF64:=[0,0,0,0,0]
theorem JkK:ALd 5 d10 (Sum.inl 0)=0:=by rw[ALd,CIz];decide+kernel
theorem JkL:ALd 5 d10 (Sum.inl 1)=0:=by rw[ALd,CI0];decide+kernel
theorem JkM:ALd 5 d10 (Sum.inl 2)=0:=by rw[ALd,CI1];decide+kernel
theorem JkN:ALd 5 d10 (Sum.inl 3)=0:=by rw[ALd,CI2];decide+kernel
theorem JkO:ALd 5 d10 (Sum.inl 4)=0:=by rw[ALd,CI3];decide+kernel
theorem JkP:ALd 5 d10 (Sum.inr 0)=0:=by rw[ALd,CI4];decide+kernel
theorem JkQ:ALd 5 d10 (Sum.inr 1)=0:=by rw[ALd,CI5];decide+kernel
theorem JkR:ALd 5 d10 (Sum.inr 2)=1:=by rw[ALd,CI6];decide+kernel
end ProximityPrize.SubmissionBinaryLower.ucG.utT
