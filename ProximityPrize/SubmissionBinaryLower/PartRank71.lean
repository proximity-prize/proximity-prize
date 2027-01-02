import ProximityPrize.SubmissionBinaryLower.LevelFlat71
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 7500000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.DE.u57
open Polynomial Fq
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{η:BF64 →+* F}{p:F[X]}
local notation "Split" => Frame S 256 8192 (linear η FY) (linear η Ih) p
private def wi:uk4.aSI 6 2 FY:=
 ⟨[iU 16159883573197050522,iU 2523204786373641144],
  [iU 2822645208414217044,iU 15326909119535608888],by decide,by decide,by decide+kernel,by decide+kernel⟩
section
local notation "Ix" => Fin 7 ⊕ Fin 1
private def w:Ix->List BF64
 | .inl i=> ![[iU 1755029020406503782,iU 15341711093751884515,iU 3143369414483615700,iU 17344805658557047837,iU 14647932296012973736,iU 11576394446380191065,iU 4645547364422150104,iU 16878559248780369285],[iU 3827705028021219111,iU 6287981856266035454,iU 10703782271181743194,iU 5416384878375478752,iU 17846895346129217924,iU 7268324610825121795,iU 15374072779644044465,iU 5210574168466443437],[iU 5729199218428611749,iU 8356934364424386094,iU 10984243933363637879,iU 2538816544740873094,iU 7689191404764477199,iU 18326148426560370767,iU 15569356132411352181,iU 5213212181580557316],[iU 5680882086366689568,iU 11497327113438383771,iU 10483401617453125529,iU 4317901822024886779,iU 18246849726866051993,iU 10182353150098838857,iU 6758879551781666005,iU 18400184163034041858],[iU 4776697128394716657,iU 17641744744283856181,iU 6523979863239861295,iU 17350526979886978597,iU 17850834065187818932,iU 707356056669598061,iU 15036793471707077965,iU 7322175919422186265],[iU 7871234737455174496,iU 15174407751536766101,iU 8793740930550802919,iU 6002725212497147512,iU 17716980620806966538,iU 13055760788282055473,iU 12593425856249910599,iU 2092153252407406048],[iU 4497225256895841303,iU 12828149282552778959,iU 12077923688387487026,iU 2966087533398515328,iU 4341404933325689264,iU 13970817603294702347,iU 16361782146334651696,iU 13766388176962521556]] i
 | .inr _=>[iU 665309554630065546,iU 4315104880140167719,iU 11052144572562863162,iU 2968395111522618869,iU 15093155046155802309,iU 5312233008951927207,iU 14995247885048463146,iU 11485792377949079542]
private lemma x:KT 6 0 Ih FY (Sum.inl 0)=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987]:=by decide+kernel
private lemma y:KT 6 0 Ih FY (Sum.inl 1)=[iU 0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902]:=by decide+kernel
private lemma u:KT 6 0 Ih FY (Sum.inl 2)=[iU 0,iU 0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967]:=by decide+kernel
private lemma v:KT 6 0 Ih FY (Sum.inl 3)=[iU 0,iU 0,iU 0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329]:=by decide+kernel
private lemma z:KT 6 0 Ih FY (Sum.inl 4)=[iU 0,iU 0,iU 0,iU 0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425,iU 8574937998528191147]:=by decide+kernel
private lemma q:KT 6 0 Ih FY (Sum.inl 5)=[iU 0,iU 0,iU 0,iU 0,iU 0,iU 7754372533180802193,iU 13264873530831956743,iU 3101026369605225883,iU 13021247369752489007,iU 13592192480479955076,iU 15684627645196249669,iU 6369380413215208448,iU 15246391253545447221]:=by decide+kernel
private lemma j:KT 6 0 Ih FY (Sum.inl 6)=[iU 0,iU 0,iU 0,iU 0,iU 0,iU 0,iU 15776615452011589994,iU 13079965823420167971,iU 3162111720077805102,iU 12007431837923591187,iU 16458379890823481085,iU 7825478973355827276,iU 13655157781928194160,iU 4496245923136216656]:=by decide+kernel
private lemma r:KT 6 0 Ih FY (Sum.inr 0)=[iU 90132330843689587,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]:=by decide+kernel
private lemma H:∀ t:Ix,dot 0 (w (Sum.inl 0)) (KT 6 0 Ih FY t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma J:∀ t:Ix,dot 0 (w (Sum.inl 1)) (KT 6 0 Ih FY t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma K:∀ t:Ix,dot 0 (w (Sum.inl 2)) (KT 6 0 Ih FY t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma L:∀ t:Ix,dot 0 (w (Sum.inl 3)) (KT 6 0 Ih FY t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma M:∀ t:Ix,dot 0 (w (Sum.inl 4)) (KT 6 0 Ih FY t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma N:∀ t:Ix,dot 0 (w (Sum.inl 5)) (KT 6 0 Ih FY t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma O:∀ t:Ix,dot 0 (w (Sum.inl 6)) (KT 6 0 Ih FY t)=
  if (Sum.inl 6)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
private lemma P:∀ t:Ix,dot 0 (w (Sum.inr 0)) (KT 6 0 Ih FY t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[x];decide+kernel
 ·erw[y];decide+kernel
 ·erw[u];decide+kernel
 ·erw[v];decide+kernel
 ·erw[z];decide+kernel
 ·erw[q];decide+kernel
 ·erw[j];decide+kernel
 ·erw[r];decide+kernel
lemma mio(f:Split)(a:S.e.natDegree=0)
 (dy:S.U.natDegree=128):Pb S 64:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η Ih FY 6 0 6 7 0 8 f a oQ
  oQ oQ oQ (by decide) w
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact H
 ·exact J
 ·exact K
 ·exact L
 ·exact M
 ·exact N
 ·exact O
 ·exact P
end
section
local notation "Ix" => Fin 6 ⊕ Fin 1
private def k:Ix->List BF64
 | .inl i=> ![[iU 6736393810202086886,iU 8311297914451883041,iU 10033307929111365249,iU 14574629822792930296,iU 17197044537677558985,iU 9605458220090728560,iU 5845024278467622758],[iU 8867384298636864778,iU 13627108787008144591,iU 8607209258985993577,iU 10549583493339807214,iU 11551925670555033260,iU 1691421038950043619,iU 9446569360386464832],[iU 1594677063303495993,iU 9663596446941684262,iU 5548563542900148031,iU 16230991040276896248,iU 490681035911159321,iU 13485422180901934896,iU 17283843628355885497],[iU 13651154399251106475,iU 15079139548606692400,iU 10091534019034411321,iU 452855375202366080,iU 8139350562254618078,iU 17098475938302044483,iU 6562243828262270547],[iU 11937941058427195781,iU 17876363453156243554,iU 13042154238755948891,iU 14129125363751476551,iU 142720619602914915,iU 6131777417606393179,iU 8658854884093097678],[iU 17623872621440833931,iU 4197738889901324168,iU 4884278077803564913,iU 1994082294693873279,iU 4132780946271589308,iU 13284660539506268363,iU 12902970251470251219]] i
 | .inr _=>[iU 16538063718298588416,iU 16813990185631116642,iU 12865328522677603674,iU 11649516603296088280,iU 4066481474204996239,iU 16730147995757697607,iU 1545298236945172633]
private lemma m:KT 5 0 Ih FY (Sum.inl 0)=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987]:=by decide+kernel
private lemma b:KT 5 0 Ih FY (Sum.inl 1)=[iU 0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902]:=by decide+kernel
private lemma c:KT 5 0 Ih FY (Sum.inl 2)=[iU 0,iU 0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967]:=by decide+kernel
private lemma g:KT 5 0 Ih FY (Sum.inl 3)=[iU 0,iU 0,iU 0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329]:=by decide+kernel
private lemma h:KT 5 0 Ih FY (Sum.inl 4)=[iU 0,iU 0,iU 0,iU 0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425,iU 8574937998528191147]:=by decide+kernel
private lemma n:KT 5 0 Ih FY (Sum.inl 5)=[iU 0,iU 0,iU 0,iU 0,iU 0,iU 7754372533180802193,iU 13264873530831956743,iU 3101026369605225883,iU 13021247369752489007,iU 13592192480479955076,iU 15684627645196249669,iU 6369380413215208448,iU 15246391253545447221]:=by decide+kernel
private lemma o:KT 5 0 Ih FY (Sum.inr 0)=[iU 90132330843689587,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]:=by decide+kernel
private lemma Q:∀ t:Ix,dot 1 (k (Sum.inl 0)) (KT 5 0 Ih FY t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
private lemma R:∀ t:Ix,dot 1 (k (Sum.inl 1)) (KT 5 0 Ih FY t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
private lemma T:∀ t:Ix,dot 1 (k (Sum.inl 2)) (KT 5 0 Ih FY t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
private lemma V:∀ t:Ix,dot 1 (k (Sum.inl 3)) (KT 5 0 Ih FY t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
private lemma W:∀ t:Ix,dot 1 (k (Sum.inl 4)) (KT 5 0 Ih FY t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
private lemma wa:∀ t:Ix,dot 1 (k (Sum.inl 5)) (KT 5 0 Ih FY t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
private lemma wb:∀ t:Ix,dot 1 (k (Sum.inr 0)) (KT 5 0 Ih FY t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[m];decide+kernel
 ·erw[b];decide+kernel
 ·erw[c];decide+kernel
 ·erw[g];decide+kernel
 ·erw[h];decide+kernel
 ·erw[n];decide+kernel
 ·erw[o];decide+kernel
lemma mip(f:Split)(a:S.e.natDegree=0)
 (dy:S.U.natDegree=256):Pb S 128:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η Ih FY 5 0 7 6 1 8 f a oQ
  oQ oQ oQ (by decide) k
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact Q
 ·exact R
 ·exact T
 ·exact V
 ·exact W
 ·exact wa
 ·exact wb
end
section
local notation "Ix" => Fin 5 ⊕ Fin 1
private def l:Ix->List BF64
 | .inl i=> ![[iU 7548012946397591874,iU 3146818054856677360,iU 3974376491732711629,iU 2119841691888023001,iU 2881572167551433817,iU 4805457762297204069],[iU 11381539782633061792,iU 10096189401647473398,iU 16298117534263507980,iU 10374229965228714499,iU 10299360081702070324,iU 12951619389264602387],[iU 13376285407316520654,iU 2490283002620467675,iU 2423464286201964986,iU 4111666300314412192,iU 14494214577158548744,iU 14930582903831405874],[iU 15897755270485650152,iU 3948281479700305625,iU 16747096104299577235,iU 35428644035635686,iU 7735767993066376809,iU 5807412761854251570],[iU 6831391775791181838,iU 9739100247080155765,iU 7626856923278150026,iU 8511696888656916651,iU 517971162337416757,iU 18033888041891604481]] i
 | .inr _=>[iU 4183763225015151051,iU 12507501737347223700,iU 16338232559713589772,iU 7300931363471704305,iU 1134002607058734183,iU 16105675902424709766]
private lemma s:KT 4 0 Ih FY (Sum.inl 0)=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987]:=by decide+kernel
private lemma A:KT 4 0 Ih FY (Sum.inl 1)=[iU 0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902]:=by decide+kernel
private lemma B:KT 4 0 Ih FY (Sum.inl 2)=[iU 0,iU 0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967]:=by decide+kernel
private lemma C:KT 4 0 Ih FY (Sum.inl 3)=[iU 0,iU 0,iU 0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329]:=by decide+kernel
private lemma D:KT 4 0 Ih FY (Sum.inl 4)=[iU 0,iU 0,iU 0,iU 0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425,iU 8574937998528191147]:=by decide+kernel
private lemma G:KT 4 0 Ih FY (Sum.inr 0)=[iU 90132330843689587,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]:=by decide+kernel
private lemma wc:∀ t:Ix,dot 2 (l (Sum.inl 0)) (KT 4 0 Ih FY t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[s];decide+kernel
 ·erw[A];decide+kernel
 ·erw[B];decide+kernel
 ·erw[C];decide+kernel
 ·erw[D];decide+kernel
 ·erw[G];decide+kernel
private lemma wd:∀ t:Ix,dot 2 (l (Sum.inl 1)) (KT 4 0 Ih FY t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[s];decide+kernel
 ·erw[A];decide+kernel
 ·erw[B];decide+kernel
 ·erw[C];decide+kernel
 ·erw[D];decide+kernel
 ·erw[G];decide+kernel
private lemma we:∀ t:Ix,dot 2 (l (Sum.inl 2)) (KT 4 0 Ih FY t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[s];decide+kernel
 ·erw[A];decide+kernel
 ·erw[B];decide+kernel
 ·erw[C];decide+kernel
 ·erw[D];decide+kernel
 ·erw[G];decide+kernel
private lemma wf:∀ t:Ix,dot 2 (l (Sum.inl 3)) (KT 4 0 Ih FY t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[s];decide+kernel
 ·erw[A];decide+kernel
 ·erw[B];decide+kernel
 ·erw[C];decide+kernel
 ·erw[D];decide+kernel
 ·erw[G];decide+kernel
private lemma wg:∀ t:Ix,dot 2 (l (Sum.inl 4)) (KT 4 0 Ih FY t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[s];decide+kernel
 ·erw[A];decide+kernel
 ·erw[B];decide+kernel
 ·erw[C];decide+kernel
 ·erw[D];decide+kernel
 ·erw[G];decide+kernel
private lemma wh:∀ t:Ix,dot 2 (l (Sum.inr 0)) (KT 4 0 Ih FY t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[s];decide+kernel
 ·erw[A];decide+kernel
 ·erw[B];decide+kernel
 ·erw[C];decide+kernel
 ·erw[D];decide+kernel
 ·erw[G];decide+kernel
lemma mis(f:Split)(a:S.e.natDegree=0)
 (dy:S.U.natDegree=512):Pb S 256:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η Ih FY 4 0 8 5 2 8 f a oQ
  oQ oQ oQ (by decide) l
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact wc
 ·exact wd
 ·exact we
 ·exact wf
 ·exact wg
 ·exact wh
