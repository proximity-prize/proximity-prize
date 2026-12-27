import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Affine53
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
local notation "Ix" => Fin 5 ⊕ Fin 2
private def decoder71:Ix→List BF64:=
 Sum.elim ![[elt 6358154074601876307,elt 3111568295288907354,elt 16387576652786364564,elt 15585872448728450430,elt 12593898712841394242,elt 6127742496358912046,elt 4568811838736381545],[elt 5892666187714769474,elt 10318527202691207596,elt 13039985404969825469,elt 17963329680640292212,elt 16456236925756613520,elt 2775804577351625604,elt 3964373219696961934],[elt 11525310655697813413,elt 7585098613227428094,elt 7493568732866580059,elt 9658611304284542628,elt 5885184240351437499,elt 2289226153518883675,elt 12927879450343390148],[elt 4523896740939644145,elt 2419181547285124893,elt 1985204497013748985,elt 17183505525181208719,elt 13250322197530027074,elt 10299742986815120928,elt 11400803486201370947],[elt 8686714848258767071,elt 8707075422744319655,elt 14368976522290791979,elt 10508454376021489196,elt 6744236902017645417,elt 2669525069665134388,elt 5892220743696498544]]
  ![[elt 12911109802176363085,elt 8048858681485446835,elt 10106706439331683910,elt 2356454832424159651,elt 2317724713683671465,elt 18027832011568246461,elt 15144456176533088512],[elt 7418856894905740723,elt 16959763296316003205,elt 8513778571512342095,elt 10095886896072324677,elt 9881128858942103872,elt 14860595542996956086,elt 7514832665384384941]]
private def col71_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem colEq71_0:labels 4 1 low7 high7 (Sum.inl 0)=col71_0:=by decide +kernel
private def col71_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem colEq71_1:labels 4 1 low7 high7 (Sum.inl 1)=col71_1:=by decide +kernel
private def col71_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem colEq71_2:labels 4 1 low7 high7 (Sum.inl 2)=col71_2:=by decide +kernel
private def col71_3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840]
private theorem colEq71_3:labels 4 1 low7 high7 (Sum.inl 3)=col71_3:=by decide +kernel
private def col71_4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147,elt 12399655958283915419]
private theorem colEq71_4:labels 4 1 low7 high7 (Sum.inl 4)=col71_4:=by decide +kernel
private def col71_5:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq71_5:labels 4 1 low7 high7 (Sum.inr 0)=col71_5:=by decide +kernel
private def col71_6:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq71_6:labels 4 1 low7 high7 (Sum.inr 1)=col71_6:=by decide +kernel
private theorem row71_0:∀ t:Ix,dot 2 (decoder71 (Sum.inl 0)) (labels 4 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
private theorem row71_1:∀ t:Ix,dot 2 (decoder71 (Sum.inl 1)) (labels 4 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
private theorem row71_2:∀ t:Ix,dot 2 (decoder71 (Sum.inl 2)) (labels 4 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
private theorem row71_3:∀ t:Ix,dot 2 (decoder71 (Sum.inl 3)) (labels 4 1 low7 high7 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
private theorem row71_4:∀ t:Ix,dot 2 (decoder71 (Sum.inl 4)) (labels 4 1 low7 high7 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
private theorem row71_5:∀ t:Ix,dot 2 (decoder71 (Sum.inr 0)) (labels 4 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
private theorem row71_6:∀ t:Ix,dot 2 (decoder71 (Sum.inr 1)) (labels 4 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq71_0];decide +kernel
 ·erw[colEq71_1];decide +kernel
 ·erw[colEq71_2];decide +kernel
 ·erw[colEq71_3];decide +kernel
 ·erw[colEq71_4];decide +kernel
 ·erw[colEq71_5];decide +kernel
 ·erw[colEq71_6];decide +kernel
theorem rank71 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 128:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low7 high7 4 1 7 6 2 9 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder71
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row71_0
 ·exact row71_1
 ·exact row71_2
 ·exact row71_3
 ·exact row71_4
 ·exact row71_5
 ·exact row71_6
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Affine53
