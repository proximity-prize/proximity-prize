import ProximityPrize.SubmissionBinaryLower.LevelFlat71
import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 7500000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.ucG.u57
open Polynomial ucw
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {η:BF64→+*F} {p:F[X]}
local notation "Split" => Frame S 256 8192 (linear η AAZ) (linear η ABx) p
private def IC7:uk4.CiG 6 2 AAZ:=
 ⟨[HE 16159883573197050522,HE 2523204786373641144],
  [HE 2822645208414217044,HE 15326909119535608888],by decide,by decide,by decide+kernel,by decide+kernel⟩
section
local notation "Ix" => Fin 7 ⊕ Fin 1
private def K2:Ix ->List BF64
 | .inl i=>![[HE 1755029020406503782,HE 15341711093751884515,HE 3143369414483615700,HE 17344805658557047837,HE 14647932296012973736,HE 11576394446380191065,HE 4645547364422150104,HE 16878559248780369285],[HE 3827705028021219111,HE 6287981856266035454,HE 10703782271181743194,HE 5416384878375478752,HE 17846895346129217924,HE 7268324610825121795,HE 15374072779644044465,HE 5210574168466443437],[HE 5729199218428611749,HE 8356934364424386094,HE 10984243933363637879,HE 2538816544740873094,HE 7689191404764477199,HE 18326148426560370767,HE 15569356132411352181,HE 5213212181580557316],[HE 5680882086366689568,HE 11497327113438383771,HE 10483401617453125529,HE 4317901822024886779,HE 18246849726866051993,HE 10182353150098838857,HE 6758879551781666005,HE 18400184163034041858],[HE 4776697128394716657,HE 17641744744283856181,HE 6523979863239861295,HE 17350526979886978597,HE 17850834065187818932,HE 707356056669598061,HE 15036793471707077965,HE 7322175919422186265],[HE 7871234737455174496,HE 15174407751536766101,HE 8793740930550802919,HE 6002725212497147512,HE 17716980620806966538,HE 13055760788282055473,HE 12593425856249910599,HE 2092153252407406048],[HE 4497225256895841303,HE 12828149282552778959,HE 12077923688387487026,HE 2966087533398515328,HE 4341404933325689264,HE 13970817603294702347,HE 16361782146334651696,HE 13766388176962521556]] i
 | .inr _=>[HE 665309554630065546,HE 4315104880140167719,HE 11052144572562863162,HE 2968395111522618869,HE 15093155046155802309,HE 5312233008951927207,HE 14995247885048463146,HE 11485792377949079542]
private theorem K3:ABT 6 0 ABx AAZ (Sum.inl 0)=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987]:=by decide+kernel
private theorem K4:ABT 6 0 ABx AAZ (Sum.inl 1)=[HE 0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902]:=by decide+kernel
private theorem K5:ABT 6 0 ABx AAZ (Sum.inl 2)=[HE 0,HE 0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967]:=by decide+kernel
private theorem K6:ABT 6 0 ABx AAZ (Sum.inl 3)=[HE 0,HE 0,HE 0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329]:=by decide+kernel
private theorem K7:ABT 6 0 ABx AAZ (Sum.inl 4)=[HE 0,HE 0,HE 0,HE 0,HE 15421980679815327348,HE 11593156244546491913,HE 15127147055285575873,HE 13514467798652784003,HE 6616145302695307258,HE 7303409578921105435,HE 16394756586811552425,HE 8574937998528191147]:=by decide+kernel
private theorem K8:ABT 6 0 ABx AAZ (Sum.inl 5)=[HE 0,HE 0,HE 0,HE 0,HE 0,HE 7754372533180802193,HE 13264873530831956743,HE 3101026369605225883,HE 13021247369752489007,HE 13592192480479955076,HE 15684627645196249669,HE 6369380413215208448,HE 15246391253545447221]:=by decide+kernel
private theorem K9:ABT 6 0 ABx AAZ (Sum.inl 6)=[HE 0,HE 0,HE 0,HE 0,HE 0,HE 0,HE 15776615452011589994,HE 13079965823420167971,HE 3162111720077805102,HE 12007431837923591187,HE 16458379890823481085,HE 7825478973355827276,HE 13655157781928194160,HE 4496245923136216656]:=by decide+kernel
private theorem Kj:ABT 6 0 ABx AAZ (Sum.inr 0)=[HE 90132330843689587,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]:=by decide+kernel
private theorem Lw:∀ t:Ix,dot 0 (K2 (Sum.inl 0)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem Lx:∀ t:Ix,dot 0 (K2 (Sum.inl 1)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem M5:∀ t:Ix,dot 0 (K2 (Sum.inl 2)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem M8:∀ t:Ix,dot 0 (K2 (Sum.inl 3)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem M9:∀ t:Ix,dot 0 (K2 (Sum.inl 4)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem MM:∀ t:Ix,dot 0 (K2 (Sum.inl 5)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem MN:∀ t:Ix,dot 0 (K2 (Sum.inl 6)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inl 6)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem MP:∀ t:Ix,dot 0 (K2 (Sum.inr 0)) (ABT 6 0 ABx AAZ t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K3];decide+kernel
 .erw[K4];decide+kernel
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
theorem ShF (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=128):Cut S 64:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η ABx AAZ 6 0 6 7 0 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) K2
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact Lw
 .exact Lx
 .exact M5
 .exact M8
 .exact M9
 .exact MM
 .exact MN
 .exact MP
end
section
local notation "Ix" => Fin 6 ⊕ Fin 1
private def L5:Ix ->List BF64
 | .inl i=>![[HE 6736393810202086886,HE 8311297914451883041,HE 10033307929111365249,HE 14574629822792930296,HE 17197044537677558985,HE 9605458220090728560,HE 5845024278467622758],[HE 8867384298636864778,HE 13627108787008144591,HE 8607209258985993577,HE 10549583493339807214,HE 11551925670555033260,HE 1691421038950043619,HE 9446569360386464832],[HE 1594677063303495993,HE 9663596446941684262,HE 5548563542900148031,HE 16230991040276896248,HE 490681035911159321,HE 13485422180901934896,HE 17283843628355885497],[HE 13651154399251106475,HE 15079139548606692400,HE 10091534019034411321,HE 452855375202366080,HE 8139350562254618078,HE 17098475938302044483,HE 6562243828262270547],[HE 11937941058427195781,HE 17876363453156243554,HE 13042154238755948891,HE 14129125363751476551,HE 142720619602914915,HE 6131777417606393179,HE 8658854884093097678],[HE 17623872621440833931,HE 4197738889901324168,HE 4884278077803564913,HE 1994082294693873279,HE 4132780946271589308,HE 13284660539506268363,HE 12902970251470251219]] i
 | .inr _=>[HE 16538063718298588416,HE 16813990185631116642,HE 12865328522677603674,HE 11649516603296088280,HE 4066481474204996239,HE 16730147995757697607,HE 1545298236945172633]
private theorem L6:ABT 5 0 ABx AAZ (Sum.inl 0)=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987]:=by decide+kernel
private theorem L7:ABT 5 0 ABx AAZ (Sum.inl 1)=[HE 0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902]:=by decide+kernel
private theorem L8:ABT 5 0 ABx AAZ (Sum.inl 2)=[HE 0,HE 0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967]:=by decide+kernel
private theorem L9:ABT 5 0 ABx AAZ (Sum.inl 3)=[HE 0,HE 0,HE 0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329]:=by decide+kernel
private theorem LC:ABT 5 0 ABx AAZ (Sum.inl 4)=[HE 0,HE 0,HE 0,HE 0,HE 15421980679815327348,HE 11593156244546491913,HE 15127147055285575873,HE 13514467798652784003,HE 6616145302695307258,HE 7303409578921105435,HE 16394756586811552425,HE 8574937998528191147]:=by decide+kernel
private theorem LI:ABT 5 0 ABx AAZ (Sum.inl 5)=[HE 0,HE 0,HE 0,HE 0,HE 0,HE 7754372533180802193,HE 13264873530831956743,HE 3101026369605225883,HE 13021247369752489007,HE 13592192480479955076,HE 15684627645196249669,HE 6369380413215208448,HE 15246391253545447221]:=by decide+kernel
private theorem LL:ABT 5 0 ABx AAZ (Sum.inr 0)=[HE 90132330843689587,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]:=by decide+kernel
private theorem MT:∀ t:Ix,dot 1 (L5 (Sum.inl 0)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
private theorem MZ:∀ t:Ix,dot 1 (L5 (Sum.inl 1)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
private theorem Mc:∀ t:Ix,dot 1 (L5 (Sum.inl 2)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
private theorem Md:∀ t:Ix,dot 1 (L5 (Sum.inl 3)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
private theorem Mo:∀ t:Ix,dot 1 (L5 (Sum.inl 4)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
private theorem Mp:∀ t:Ix,dot 1 (L5 (Sum.inl 5)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
private theorem Mr:∀ t:Ix,dot 1 (L5 (Sum.inr 0)) (ABT 5 0 ABx AAZ t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L6];decide+kernel
 .erw[L7];decide+kernel
 .erw[L8];decide+kernel
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
theorem ShG (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=256):Cut S 128:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η ABx AAZ 5 0 7 6 1 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) L5
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact MT
 .exact MZ
 .exact Mc
 .exact Md
 .exact Mo
 .exact Mp
 .exact Mr
end
section
local notation "Ix" => Fin 5 ⊕ Fin 1
private def LP:Ix ->List BF64
 | .inl i=>![[HE 7548012946397591874,HE 3146818054856677360,HE 3974376491732711629,HE 2119841691888023001,HE 2881572167551433817,HE 4805457762297204069],[HE 11381539782633061792,HE 10096189401647473398,HE 16298117534263507980,HE 10374229965228714499,HE 10299360081702070324,HE 12951619389264602387],[HE 13376285407316520654,HE 2490283002620467675,HE 2423464286201964986,HE 4111666300314412192,HE 14494214577158548744,HE 14930582903831405874],[HE 15897755270485650152,HE 3948281479700305625,HE 16747096104299577235,HE 35428644035635686,HE 7735767993066376809,HE 5807412761854251570],[HE 6831391775791181838,HE 9739100247080155765,HE 7626856923278150026,HE 8511696888656916651,HE 517971162337416757,HE 18033888041891604481]] i
 | .inr _=>[HE 4183763225015151051,HE 12507501737347223700,HE 16338232559713589772,HE 7300931363471704305,HE 1134002607058734183,HE 16105675902424709766]
private theorem LR:ABT 4 0 ABx AAZ (Sum.inl 0)=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987]:=by decide+kernel
private theorem Lg:ABT 4 0 ABx AAZ (Sum.inl 1)=[HE 0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902]:=by decide+kernel
private theorem Ln:ABT 4 0 ABx AAZ (Sum.inl 2)=[HE 0,HE 0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967]:=by decide+kernel
private theorem Lo:ABT 4 0 ABx AAZ (Sum.inl 3)=[HE 0,HE 0,HE 0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329]:=by decide+kernel
private theorem Lq:ABT 4 0 ABx AAZ (Sum.inl 4)=[HE 0,HE 0,HE 0,HE 0,HE 15421980679815327348,HE 11593156244546491913,HE 15127147055285575873,HE 13514467798652784003,HE 6616145302695307258,HE 7303409578921105435,HE 16394756586811552425,HE 8574937998528191147]:=by decide+kernel
private theorem Ls:ABT 4 0 ABx AAZ (Sum.inr 0)=[HE 90132330843689587,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]:=by decide+kernel
private theorem Mx:∀ t:Ix,dot 2 (LP (Sum.inl 0)) (ABT 4 0 ABx AAZ t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
 .erw[Ls];decide+kernel
private theorem N0:∀ t:Ix,dot 2 (LP (Sum.inl 1)) (ABT 4 0 ABx AAZ t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
 .erw[Ls];decide+kernel
private theorem N1:∀ t:Ix,dot 2 (LP (Sum.inl 2)) (ABT 4 0 ABx AAZ t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
 .erw[Ls];decide+kernel
private theorem N2:∀ t:Ix,dot 2 (LP (Sum.inl 3)) (ABT 4 0 ABx AAZ t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
 .erw[Ls];decide+kernel
private theorem N4:∀ t:Ix,dot 2 (LP (Sum.inl 4)) (ABT 4 0 ABx AAZ t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
 .erw[Ls];decide+kernel
private theorem N5:∀ t:Ix,dot 2 (LP (Sum.inr 0)) (ABT 4 0 ABx AAZ t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
 .erw[Ls];decide+kernel
theorem ShJ (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=512):Cut S 256:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η ABx AAZ 4 0 8 5 2 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) LP
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact Mx
 .exact N0
 .exact N1
 .exact N2
 .exact N4
 .exact N5
end
end
end ProximityPrize.SubmissionBinaryLower.ucG.u57
