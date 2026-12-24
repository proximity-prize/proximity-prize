import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace JointSparse63
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
variable {P:ℕ} {h l:F[X]}
private theorem four_normalize (f:Frame S P D h l p) (e0:S.e.natDegree=0) (miss:p.coeff 3=0) :
  ∃ q:F[X],q.natDegree≤ p.natDegree ∧
   (h+q).natDegree=S.J.natDegree∧(l+q^P).natDegree=S.U.natDegree ∧
   Universal S 1 (h+q)∧Universal S 1 (l+q^P)∧q.coeff 3=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[←eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[←aa,natDegree_C_mul zn],
  by rw[←bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_,by simp[q,coeff_C_mul,miss]⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
private theorem four_rank (η:BF64 →+* F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0)
  (small:2^b*p.natDegree<2^s)
  (top1:2^a*S.U.natDegree≤2^(k+m)) (top2:2^b*S.J.natDegree≤2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) → List BF64)
  (len:∀ i,s+(w i).length≤j)
  (inv:∀ i t,dot s (w i) (labels a b lo hi t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 obtain ⟨q,dq,dv,du,zv,zu,qeq⟩:=four_normalize f e0 miss
 have sq:Sparse q:=by
  intro n pos nc
  have tn: n≤4:=(le_natDegree_of_ne_zero nc).trans (dq.trans dp)
  interval_cases n
  ·exact ⟨0,rfl⟩
  ·exact ⟨1,rfl⟩
  ·exact False.elim (nc qeq)
  ·exact ⟨2,rfl⟩
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply sparse_cut S (orbit a b u v) k m
 ·rintro (i|i)
  ·exact ((sparse_linear η lo).add (sq.twist j)).twist _
  ·exact ((sparse_linear η hi).add sq).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ a by omega))).trans top1
  ·change (v^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ b by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ inv
  rintro i (t|t) n low high
  ·have nj:n< j:=high.trans_le (len i)
   rw[orbit,labels,←linear_shift]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=support_pow _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  ·rw[orbit,labels,←linear_shift]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val≤ b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using dim
section
local notation "Ix" => Fin 6 ⊕ Fin 1
private def decoder1:Ix→List BF64:=
 Sum.elim ![[elt 6736393810202086886,elt 8311297914451883041,elt 10033307929111365249,elt 14574629822792930296,elt 17197044537677558985,elt 9605458220090728560,elt 5845024278467622758],[elt 8867384298636864778,elt 13627108787008144591,elt 8607209258985993577,elt 10549583493339807214,elt 11551925670555033260,elt 1691421038950043619,elt 9446569360386464832],[elt 1594677063303495993,elt 9663596446941684262,elt 5548563542900148031,elt 16230991040276896248,elt 490681035911159321,elt 13485422180901934896,elt 17283843628355885497],[elt 13651154399251106475,elt 15079139548606692400,elt 10091534019034411321,elt 452855375202366080,elt 8139350562254618078,elt 17098475938302044483,elt 6562243828262270547],[elt 11937941058427195781,elt 17876363453156243554,elt 13042154238755948891,elt 14129125363751476551,elt 142720619602914915,elt 6131777417606393179,elt 8658854884093097678],[elt 17623872621440833931,elt 4197738889901324168,elt 4884278077803564913,elt 1994082294693873279,elt 4132780946271589308,elt 13284660539506268363,elt 12902970251470251219]]
  ![[elt 16538063718298588416,elt 16813990185631116642,elt 12865328522677603674,elt 11649516603296088280,elt 4066481474204996239,elt 16730147995757697607,elt 1545298236945172633]]
private def col1_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]
private theorem colEq1_0:labels 5 0 low6 high6 (Sum.inl 0)=col1_0:=by decide +kernel
private def col1_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902]
private theorem colEq1_1:labels 5 0 low6 high6 (Sum.inl 1)=col1_1:=by decide +kernel
private def col1_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967]
private theorem colEq1_2:labels 5 0 low6 high6 (Sum.inl 2)=col1_2:=by decide +kernel
private def col1_3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329]
private theorem colEq1_3:labels 5 0 low6 high6 (Sum.inl 3)=col1_3:=by decide +kernel
private def col1_4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147]
private theorem colEq1_4:labels 5 0 low6 high6 (Sum.inl 4)=col1_4:=by decide +kernel
private def col1_5:List BF64:=[0,0,0,0,0,elt 7754372533180802193,elt 13264873530831956743,elt 3101026369605225883,elt 13021247369752489007,elt 13592192480479955076,elt 15684627645196249669,elt 6369380413215208448,elt 15246391253545447221]
private theorem colEq1_5:labels 5 0 low6 high6 (Sum.inl 5)=col1_5:=by decide +kernel
private def col1_6:List BF64:=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
private theorem colEq1_6:labels 5 0 low6 high6 (Sum.inr 0)=col1_6:=by decide +kernel
private theorem row1_0:∀ j:Ix,dot 1 (decoder1 (Sum.inl 0)) (labels 5 0 low6 high6 j)=
  if (Sum.inl 0)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
private theorem row1_1:∀ j:Ix,dot 1 (decoder1 (Sum.inl 1)) (labels 5 0 low6 high6 j)=
  if (Sum.inl 1)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
private theorem row1_2:∀ j:Ix,dot 1 (decoder1 (Sum.inl 2)) (labels 5 0 low6 high6 j)=
  if (Sum.inl 2)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
private theorem row1_3:∀ j:Ix,dot 1 (decoder1 (Sum.inl 3)) (labels 5 0 low6 high6 j)=
  if (Sum.inl 3)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
private theorem row1_4:∀ j:Ix,dot 1 (decoder1 (Sum.inl 4)) (labels 5 0 low6 high6 j)=
  if (Sum.inl 4)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
private theorem row1_5:∀ j:Ix,dot 1 (decoder1 (Sum.inl 5)) (labels 5 0 low6 high6 j)=
  if (Sum.inl 5)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
private theorem row1_6:∀ j:Ix,dot 1 (decoder1 (Sum.inr 0)) (labels 5 0 low6 high6 j)=
  if (Sum.inr 0)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq1_0];decide +kernel
 ·erw[colEq1_1];decide +kernel
 ·erw[colEq1_2];decide +kernel
 ·erw[colEq1_3];decide +kernel
 ·erw[colEq1_4];decide +kernel
 ·erw[colEq1_5];decide +kernel
 ·erw[colEq1_6];decide +kernel
theorem sparse1_63 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 128:=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low6 high6 5 0 7 6 1 8 f e (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder1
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
private def decoder2:Ix→List BF64:=
 Sum.elim ![[elt 7548012946397591874,elt 3146818054856677360,elt 3974376491732711629,elt 2119841691888023001,elt 2881572167551433817,elt 4805457762297204069],[elt 11381539782633061792,elt 10096189401647473398,elt 16298117534263507980,elt 10374229965228714499,elt 10299360081702070324,elt 12951619389264602387],[elt 13376285407316520654,elt 2490283002620467675,elt 2423464286201964986,elt 4111666300314412192,elt 14494214577158548744,elt 14930582903831405874],[elt 15897755270485650152,elt 3948281479700305625,elt 16747096104299577235,elt 35428644035635686,elt 7735767993066376809,elt 5807412761854251570],[elt 6831391775791181838,elt 9739100247080155765,elt 7626856923278150026,elt 8511696888656916651,elt 517971162337416757,elt 18033888041891604481]]
  ![[elt 4183763225015151051,elt 12507501737347223700,elt 16338232559713589772,elt 7300931363471704305,elt 1134002607058734183,elt 16105675902424709766]]
private def col2_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]
private theorem colEq2_0:labels 4 0 low6 high6 (Sum.inl 0)=col2_0:=by decide +kernel
private def col2_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902]
private theorem colEq2_1:labels 4 0 low6 high6 (Sum.inl 1)=col2_1:=by decide +kernel
private def col2_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967]
private theorem colEq2_2:labels 4 0 low6 high6 (Sum.inl 2)=col2_2:=by decide +kernel
private def col2_3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329]
private theorem colEq2_3:labels 4 0 low6 high6 (Sum.inl 3)=col2_3:=by decide +kernel
private def col2_4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147]
private theorem colEq2_4:labels 4 0 low6 high6 (Sum.inl 4)=col2_4:=by decide +kernel
private def col2_5:List BF64:=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
private theorem colEq2_5:labels 4 0 low6 high6 (Sum.inr 0)=col2_5:=by decide +kernel
private theorem row2_0:∀ j:Ix,dot 2 (decoder2 (Sum.inl 0)) (labels 4 0 low6 high6 j)=
  if (Sum.inl 0)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq2_0];decide +kernel
 ·erw[colEq2_1];decide +kernel
 ·erw[colEq2_2];decide +kernel
 ·erw[colEq2_3];decide +kernel
 ·erw[colEq2_4];decide +kernel
 ·erw[colEq2_5];decide +kernel
private theorem row2_1:∀ j:Ix,dot 2 (decoder2 (Sum.inl 1)) (labels 4 0 low6 high6 j)=
  if (Sum.inl 1)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq2_0];decide +kernel
 ·erw[colEq2_1];decide +kernel
 ·erw[colEq2_2];decide +kernel
 ·erw[colEq2_3];decide +kernel
 ·erw[colEq2_4];decide +kernel
 ·erw[colEq2_5];decide +kernel
private theorem row2_2:∀ j:Ix,dot 2 (decoder2 (Sum.inl 2)) (labels 4 0 low6 high6 j)=
  if (Sum.inl 2)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq2_0];decide +kernel
 ·erw[colEq2_1];decide +kernel
 ·erw[colEq2_2];decide +kernel
 ·erw[colEq2_3];decide +kernel
 ·erw[colEq2_4];decide +kernel
 ·erw[colEq2_5];decide +kernel
private theorem row2_3:∀ j:Ix,dot 2 (decoder2 (Sum.inl 3)) (labels 4 0 low6 high6 j)=
  if (Sum.inl 3)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq2_0];decide +kernel
 ·erw[colEq2_1];decide +kernel
 ·erw[colEq2_2];decide +kernel
 ·erw[colEq2_3];decide +kernel
 ·erw[colEq2_4];decide +kernel
 ·erw[colEq2_5];decide +kernel
private theorem row2_4:∀ j:Ix,dot 2 (decoder2 (Sum.inl 4)) (labels 4 0 low6 high6 j)=
  if (Sum.inl 4)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq2_0];decide +kernel
 ·erw[colEq2_1];decide +kernel
 ·erw[colEq2_2];decide +kernel
 ·erw[colEq2_3];decide +kernel
 ·erw[colEq2_4];decide +kernel
 ·erw[colEq2_5];decide +kernel
private theorem row2_5:∀ j:Ix,dot 2 (decoder2 (Sum.inr 0)) (labels 4 0 low6 high6 j)=
  if (Sum.inr 0)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq2_0];decide +kernel
 ·erw[colEq2_1];decide +kernel
 ·erw[colEq2_2];decide +kernel
 ·erw[colEq2_3];decide +kernel
 ·erw[colEq2_4];decide +kernel
 ·erw[colEq2_5];decide +kernel
theorem sparse2_63 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low6 high6 4 0 8 5 2 8 f e (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder2
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row2_0
 ·exact row2_1
 ·exact row2_2
 ·exact row2_3
 ·exact row2_4
 ·exact row2_5
end
section
local notation "Ix" => Fin 4 ⊕ Fin 1
private def decoder4:Ix→List BF64:=
 Sum.elim ![[elt 15656358606252179861,elt 16579762868617339877,elt 13380612264882538244,elt 1454742492850622452,elt 1325986289381324026],[elt 16714071439672945630,elt 11235088256470092115,elt 7090465588589070131,elt 613129017641335376,elt 4859524220891027615],[elt 1488917444396962699,elt 8219367967707853069,elt 15411412266230436692,elt 17813510749271605830,elt 13680281299046119553],[elt 11520406650645148460,elt 7235978605341312565,elt 1173541786692941776,elt 863406753778714378,elt 17780418348857593035]]
  ![[elt 13236086554595669924,elt 16074664927088864708,elt 3101288186067323443,elt 7712670178082088654,elt 17559111414312254341]]
private def col4_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987]
private theorem colEq4_0:labels 3 0 low6 high6 (Sum.inl 0)=col4_0:=by decide +kernel
private def col4_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902]
private theorem colEq4_1:labels 3 0 low6 high6 (Sum.inl 1)=col4_1:=by decide +kernel
private def col4_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967]
private theorem colEq4_2:labels 3 0 low6 high6 (Sum.inl 2)=col4_2:=by decide +kernel
private def col4_3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329]
private theorem colEq4_3:labels 3 0 low6 high6 (Sum.inl 3)=col4_3:=by decide +kernel
private def col4_4:List BF64:=[elt 90132330843689587,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
private theorem colEq4_4:labels 3 0 low6 high6 (Sum.inr 0)=col4_4:=by decide +kernel
private theorem row4_0:∀ j:Ix,dot 3 (decoder4 (Sum.inl 0)) (labels 3 0 low6 high6 j)=
  if (Sum.inl 0)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq4_0];decide +kernel
 ·erw[colEq4_1];decide +kernel
 ·erw[colEq4_2];decide +kernel
 ·erw[colEq4_3];decide +kernel
 ·erw[colEq4_4];decide +kernel
private theorem row4_1:∀ j:Ix,dot 3 (decoder4 (Sum.inl 1)) (labels 3 0 low6 high6 j)=
  if (Sum.inl 1)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq4_0];decide +kernel
 ·erw[colEq4_1];decide +kernel
 ·erw[colEq4_2];decide +kernel
 ·erw[colEq4_3];decide +kernel
 ·erw[colEq4_4];decide +kernel
private theorem row4_2:∀ j:Ix,dot 3 (decoder4 (Sum.inl 2)) (labels 3 0 low6 high6 j)=
  if (Sum.inl 2)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq4_0];decide +kernel
 ·erw[colEq4_1];decide +kernel
 ·erw[colEq4_2];decide +kernel
 ·erw[colEq4_3];decide +kernel
 ·erw[colEq4_4];decide +kernel
private theorem row4_3:∀ j:Ix,dot 3 (decoder4 (Sum.inl 3)) (labels 3 0 low6 high6 j)=
  if (Sum.inl 3)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq4_0];decide +kernel
 ·erw[colEq4_1];decide +kernel
 ·erw[colEq4_2];decide +kernel
 ·erw[colEq4_3];decide +kernel
 ·erw[colEq4_4];decide +kernel
private theorem row4_4:∀ j:Ix,dot 3 (decoder4 (Sum.inr 0)) (labels 3 0 low6 high6 j)=
  if (Sum.inr 0)=j then 1 else 0:=by
 rintro (j|j)<;>fin_cases j
 ·erw[colEq4_0];decide +kernel
 ·erw[colEq4_1];decide +kernel
 ·erw[colEq4_2];decide +kernel
 ·erw[colEq4_3];decide +kernel
 ·erw[colEq4_4];decide +kernel
theorem sparse4_63 (η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low6 high6 3 0 9 4 3 8 f e (by omega) miss
  (by omega) (by omega) (by omega) (by decide) decoder4
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row4_0
 ·exact row4_1
 ·exact row4_2
 ·exact row4_3
 ·exact row4_4
end
end JointSparse63
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
