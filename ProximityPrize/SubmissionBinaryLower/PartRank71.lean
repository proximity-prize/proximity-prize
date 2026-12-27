import ProximityPrize.SubmissionBinaryLower.LevelFlat71
import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 7500000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.LowBalance71
open Polynomial B6444Field
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {η:BF64 →+* F} {p:F[X]}
local notation "Split" => Frame S 256 8192 (linear η high6) (linear η low6) p
private def pivot71:Pole53.Certificate 6 2 high6:=
 ⟨[elt 16159883573197050522,elt 2523204786373641144],
  [elt 2822645208414217044,elt 15326909119535608888],by decide,by decide,by decide +kernel,by decide +kernel⟩
section
local notation "Ix" => Fin 7 ⊕ Fin 1
private def decode0 : Ix → List BF64
 | .inl i => ![[elt 1755029020406503782,elt 15341711093751884515,elt 3143369414483615700,elt 17344805658557047837,elt 14647932296012973736,elt 11576394446380191065,elt 4645547364422150104,elt 16878559248780369285],[elt 3827705028021219111,elt 6287981856266035454,elt 10703782271181743194,elt 5416384878375478752,elt 17846895346129217924,elt 7268324610825121795,elt 15374072779644044465,elt 5210574168466443437],[elt 5729199218428611749,elt 8356934364424386094,elt 10984243933363637879,elt 2538816544740873094,elt 7689191404764477199,elt 18326148426560370767,elt 15569356132411352181,elt 5213212181580557316],[elt 5680882086366689568,elt 11497327113438383771,elt 10483401617453125529,elt 4317901822024886779,elt 18246849726866051993,elt 10182353150098838857,elt 6758879551781666005,elt 18400184163034041858],[elt 4776697128394716657,elt 17641744744283856181,elt 6523979863239861295,elt 17350526979886978597,elt 17850834065187818932,elt 707356056669598061,elt 15036793471707077965,elt 7322175919422186265],[elt 7871234737455174496,elt 15174407751536766101,elt 8793740930550802919,elt 6002725212497147512,elt 17716980620806966538,elt 13055760788282055473,elt 12593425856249910599,elt 2092153252407406048],[elt 4497225256895841303,elt 12828149282552778959,elt 12077923688387487026,elt 2966087533398515328,elt 4341404933325689264,elt 13970817603294702347,elt 16361782146334651696,elt 13766388176962521556]] i
 | .inr _ => [elt 665309554630065546,elt 4315104880140167719,elt 11052144572562863162,elt 2968395111522618869,elt 15093155046155802309,elt 5312233008951927207,elt 14995247885048463146,elt 11485792377949079542]
private theorem col0_0: labels 6 0 low6 high6 (Sum.inl 0)=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]:=by decide +kernel
private theorem col0_1: labels 6 0 low6 high6 (Sum.inl 1)=[elt 0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902]:=by decide +kernel
private theorem col0_2: labels 6 0 low6 high6 (Sum.inl 2)=[elt 0,elt 0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967]:=by decide +kernel
private theorem col0_3: labels 6 0 low6 high6 (Sum.inl 3)=[elt 0,elt 0,elt 0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329]:=by decide +kernel
private theorem col0_4: labels 6 0 low6 high6 (Sum.inl 4)=[elt 0,elt 0,elt 0,elt 0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147]:=by decide +kernel
private theorem col0_5: labels 6 0 low6 high6 (Sum.inl 5)=[elt 0,elt 0,elt 0,elt 0,elt 0,elt 7754372533180802193,elt 13264873530831956743,elt 3101026369605225883,elt 13021247369752489007,elt 13592192480479955076,elt 15684627645196249669,elt 6369380413215208448,elt 15246391253545447221]:=by decide +kernel
private theorem col0_6: labels 6 0 low6 high6 (Sum.inl 6)=[elt 0,elt 0,elt 0,elt 0,elt 0,elt 0,elt 15776615452011589994,elt 13079965823420167971,elt 3162111720077805102,elt 12007431837923591187,elt 16458379890823481085,elt 7825478973355827276,elt 13655157781928194160,elt 4496245923136216656]:=by decide +kernel
private theorem col0_7: labels 6 0 low6 high6 (Sum.inr 0)=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]:=by decide +kernel
private theorem row0_0:∀ t:Ix,dot 0 (decode0 (Sum.inl 0)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_1:∀ t:Ix,dot 0 (decode0 (Sum.inl 1)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_2:∀ t:Ix,dot 0 (decode0 (Sum.inl 2)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_3:∀ t:Ix,dot 0 (decode0 (Sum.inl 3)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_4:∀ t:Ix,dot 0 (decode0 (Sum.inl 4)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_5:∀ t:Ix,dot 0 (decode0 (Sum.inl 5)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_6:∀ t:Ix,dot 0 (decode0 (Sum.inl 6)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 6)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_7:∀ t:Ix,dot 0 (decode0 (Sum.inr 0)) (labels 6 0 low6 high6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
theorem rank128 (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=128):Cut S 64:=by
 have d:=f.jd
 have t:=f.top
 apply affine_rank η low6 high6 6 0 6 7 0 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) decode0
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row0_0
 ·exact row0_1
 ·exact row0_2
 ·exact row0_3
 ·exact row0_4
 ·exact row0_5
 ·exact row0_6
 ·exact row0_7
end
section
local notation "Ix" => Fin 6 ⊕ Fin 1
private def decode1 : Ix → List BF64
 | .inl i => ![[elt 6736393810202086886,elt 8311297914451883041,elt 10033307929111365249,elt 14574629822792930296,elt 17197044537677558985,elt 9605458220090728560,elt 5845024278467622758],[elt 8867384298636864778,elt 13627108787008144591,elt 8607209258985993577,elt 10549583493339807214,elt 11551925670555033260,elt 1691421038950043619,elt 9446569360386464832],[elt 1594677063303495993,elt 9663596446941684262,elt 5548563542900148031,elt 16230991040276896248,elt 490681035911159321,elt 13485422180901934896,elt 17283843628355885497],[elt 13651154399251106475,elt 15079139548606692400,elt 10091534019034411321,elt 452855375202366080,elt 8139350562254618078,elt 17098475938302044483,elt 6562243828262270547],[elt 11937941058427195781,elt 17876363453156243554,elt 13042154238755948891,elt 14129125363751476551,elt 142720619602914915,elt 6131777417606393179,elt 8658854884093097678],[elt 17623872621440833931,elt 4197738889901324168,elt 4884278077803564913,elt 1994082294693873279,elt 4132780946271589308,elt 13284660539506268363,elt 12902970251470251219]] i
 | .inr _ => [elt 16538063718298588416,elt 16813990185631116642,elt 12865328522677603674,elt 11649516603296088280,elt 4066481474204996239,elt 16730147995757697607,elt 1545298236945172633]
private theorem col1_0: labels 5 0 low6 high6 (Sum.inl 0)=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]:=by decide +kernel
private theorem col1_1: labels 5 0 low6 high6 (Sum.inl 1)=[elt 0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902]:=by decide +kernel
private theorem col1_2: labels 5 0 low6 high6 (Sum.inl 2)=[elt 0,elt 0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967]:=by decide +kernel
private theorem col1_3: labels 5 0 low6 high6 (Sum.inl 3)=[elt 0,elt 0,elt 0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329]:=by decide +kernel
private theorem col1_4: labels 5 0 low6 high6 (Sum.inl 4)=[elt 0,elt 0,elt 0,elt 0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147]:=by decide +kernel
private theorem col1_5: labels 5 0 low6 high6 (Sum.inl 5)=[elt 0,elt 0,elt 0,elt 0,elt 0,elt 7754372533180802193,elt 13264873530831956743,elt 3101026369605225883,elt 13021247369752489007,elt 13592192480479955076,elt 15684627645196249669,elt 6369380413215208448,elt 15246391253545447221]:=by decide +kernel
private theorem col1_6: labels 5 0 low6 high6 (Sum.inr 0)=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]:=by decide +kernel
private theorem row1_0:∀ t:Ix,dot 1 (decode1 (Sum.inl 0)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_1:∀ t:Ix,dot 1 (decode1 (Sum.inl 1)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_2:∀ t:Ix,dot 1 (decode1 (Sum.inl 2)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_3:∀ t:Ix,dot 1 (decode1 (Sum.inl 3)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_4:∀ t:Ix,dot 1 (decode1 (Sum.inl 4)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_5:∀ t:Ix,dot 1 (decode1 (Sum.inl 5)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_6:∀ t:Ix,dot 1 (decode1 (Sum.inr 0)) (labels 5 0 low6 high6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
theorem rank256 (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=256):Cut S 128:=by
 have d:=f.jd
 have t:=f.top
 apply affine_rank η low6 high6 5 0 7 6 1 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) decode1
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row1_0
 ·exact row1_1
 ·exact row1_2
 ·exact row1_3
 ·exact row1_4
 ·exact row1_5
 ·exact row1_6
end
section
local notation "Ix" => Fin 5 ⊕ Fin 1
private def decode2 : Ix → List BF64
 | .inl i => ![[elt 7548012946397591874,elt 3146818054856677360,elt 3974376491732711629,elt 2119841691888023001,elt 2881572167551433817,elt 4805457762297204069],[elt 11381539782633061792,elt 10096189401647473398,elt 16298117534263507980,elt 10374229965228714499,elt 10299360081702070324,elt 12951619389264602387],[elt 13376285407316520654,elt 2490283002620467675,elt 2423464286201964986,elt 4111666300314412192,elt 14494214577158548744,elt 14930582903831405874],[elt 15897755270485650152,elt 3948281479700305625,elt 16747096104299577235,elt 35428644035635686,elt 7735767993066376809,elt 5807412761854251570],[elt 6831391775791181838,elt 9739100247080155765,elt 7626856923278150026,elt 8511696888656916651,elt 517971162337416757,elt 18033888041891604481]] i
 | .inr _ => [elt 4183763225015151051,elt 12507501737347223700,elt 16338232559713589772,elt 7300931363471704305,elt 1134002607058734183,elt 16105675902424709766]
private theorem col2_0: labels 4 0 low6 high6 (Sum.inl 0)=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]:=by decide +kernel
private theorem col2_1: labels 4 0 low6 high6 (Sum.inl 1)=[elt 0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902]:=by decide +kernel
private theorem col2_2: labels 4 0 low6 high6 (Sum.inl 2)=[elt 0,elt 0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967]:=by decide +kernel
private theorem col2_3: labels 4 0 low6 high6 (Sum.inl 3)=[elt 0,elt 0,elt 0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329]:=by decide +kernel
private theorem col2_4: labels 4 0 low6 high6 (Sum.inl 4)=[elt 0,elt 0,elt 0,elt 0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147]:=by decide +kernel
private theorem col2_5: labels 4 0 low6 high6 (Sum.inr 0)=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]:=by decide +kernel
private theorem row2_0:∀ t:Ix,dot 2 (decode2 (Sum.inl 0)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_1:∀ t:Ix,dot 2 (decode2 (Sum.inl 1)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_2:∀ t:Ix,dot 2 (decode2 (Sum.inl 2)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_3:∀ t:Ix,dot 2 (decode2 (Sum.inl 3)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_4:∀ t:Ix,dot 2 (decode2 (Sum.inl 4)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_5:∀ t:Ix,dot 2 (decode2 (Sum.inr 0)) (labels 4 0 low6 high6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
theorem rank512 (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=512):Cut S 256:=by
 have d:=f.jd
 have t:=f.top
 apply affine_rank η low6 high6 4 0 8 5 2 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) decode2
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row2_0
 ·exact row2_1
 ·exact row2_2
 ·exact row2_3
 ·exact row2_4
 ·exact row2_5
end
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.LowBalance71
