import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Affine53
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
local notation "Ix" => Fin 4 ⊕ Fin 2
private def decoder72:Ix→List BF64:=
 Sum.elim ![[elt 4484140512773743042,elt 11019003446314711748,elt 11474893901739417222,elt 4592802528464326532,elt 575297296041717465,elt 11606435768587179088],[elt 5069854550960801788,elt 11056395828453456971,elt 6978550393047929951,elt 15083485153424511890,elt 5596783225622312916,elt 17130020895964281855],[elt 17013172287378878214,elt 8726590913316251093,elt 8899563601372593233,elt 4422803707134437194,elt 4919705436184828084,elt 12660926662767464806],[elt 7960768121735471064,elt 9174373127164473427,elt 11698955081846743912,elt 16830891607133168172,elt 8098643594530148623,elt 5822805944840499147]]
  ![[elt 11370794385020507288,elt 5848357017437396254,elt 7120604203648230154,elt 10699246508499918709,elt 15703462115485534240,elt 16083429801790702976],[elt 5823865400678720030,elt 17309659548417394329,elt 14508690096152417533,elt 15773013628286015220,elt 15890901953865735832,elt 11808140000249725071]]
private def col72_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem colEq72_0:labels 3 1 low7 high7 (Sum.inl 0)=col72_0:=by decide +kernel
private def col72_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem colEq72_1:labels 3 1 low7 high7 (Sum.inl 1)=col72_1:=by decide +kernel
private def col72_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem colEq72_2:labels 3 1 low7 high7 (Sum.inl 2)=col72_2:=by decide +kernel
private def col72_3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840]
private theorem colEq72_3:labels 3 1 low7 high7 (Sum.inl 3)=col72_3:=by decide +kernel
private def col72_4:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq72_4:labels 3 1 low7 high7 (Sum.inr 0)=col72_4:=by decide +kernel
private def col72_5:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq72_5:labels 3 1 low7 high7 (Sum.inr 1)=col72_5:=by decide +kernel
private theorem row72_0:∀ t:Ix,dot 3 (decoder72 (Sum.inl 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_1:∀ t:Ix,dot 3 (decoder72 (Sum.inl 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_2:∀ t:Ix,dot 3 (decoder72 (Sum.inl 2)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_3:∀ t:Ix,dot 3 (decoder72 (Sum.inl 3)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_4:∀ t:Ix,dot 3 (decoder72 (Sum.inr 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_5:∀ t:Ix,dot 3 (decoder72 (Sum.inr 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
theorem rank72 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low7 high7 3 1 8 5 3 9 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder72
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row72_0
 ·exact row72_1
 ·exact row72_2
 ·exact row72_3
 ·exact row72_4
 ·exact row72_5
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def decoder82:Ix→List BF64:=
 Sum.elim ![[elt 5849802263833343786,elt 10241051082440116603,elt 9899571926773678717,elt 13290598168398527740,elt 12580852015109899118,elt 12070598949330898570],[elt 10090373176841441181,elt 12629510820501886547,elt 1617146457627576470,elt 2486309902922901480,elt 11273724950238368241,elt 11383021428616747799],[elt 10717902161105147872,elt 16450148077573577333,elt 2035396617818921125,elt 302741795305337271,elt 666531194222047216,elt 4975700188900284683]]
  ![[elt 13749650252719763435,elt 3082056269119695510,elt 15340129586819007308,elt 8091957543789279813,elt 8514302848195630614,elt 12081599063993206861],[elt 10307542972758182643,elt 15496651978797845121,elt 9141247024110447899,elt 10805731811449683198,elt 15228234944993218053,elt 1830767709786688498],[elt 17060135437099250691,elt 8546171806301071673,elt 12994416035417290752,elt 5349720407943126107,elt 12864929311080528048,elt 4504380010288028271]]
private def col82_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem colEq82_0:labels 2 2 low8 high8 (Sum.inl 0)=col82_0:=by decide +kernel
private def col82_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem colEq82_1:labels 2 2 low8 high8 (Sum.inl 1)=col82_1:=by decide +kernel
private def col82_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980]
private theorem colEq82_2:labels 2 2 low8 high8 (Sum.inl 2)=col82_2:=by decide +kernel
private def col82_3:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem colEq82_3:labels 2 2 low8 high8 (Sum.inr 0)=col82_3:=by decide +kernel
private def col82_4:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq82_4:labels 2 2 low8 high8 (Sum.inr 1)=col82_4:=by decide +kernel
private def col82_5:List BF64:=[0,0,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq82_5:labels 2 2 low8 high8 (Sum.inr 2)=col82_5:=by decide +kernel
private theorem row82_0:∀ t:Ix,dot 4 (decoder82 (Sum.inl 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_1:∀ t:Ix,dot 4 (decoder82 (Sum.inl 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_2:∀ t:Ix,dot 4 (decoder82 (Sum.inl 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_3:∀ t:Ix,dot 4 (decoder82 (Sum.inr 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_4:∀ t:Ix,dot 4 (decoder82 (Sum.inr 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_5:∀ t:Ix,dot 4 (decoder82 (Sum.inr 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
theorem rank82 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low8 high8 2 2 8 5 4 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder82
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row82_0
 ·exact row82_1
 ·exact row82_2
 ·exact row82_3
 ·exact row82_4
 ·exact row82_5
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def decoder91:Ix→List BF64:=
 Sum.elim ![[elt 3690567799491595744,elt 12579913165045486911,elt 7659881544491538515,elt 7969475100760793374,elt 11800212921961491651,elt 11408122756081771715,elt 2989469061241671850],[elt 11525591848393748723,elt 9519549576886704336,elt 4934133433850885392,elt 7716485378500346681,elt 6236162608959359747,elt 948174294202473944,elt 2013551018854598472],[elt 7760765532189594205,elt 11698525576379271572,elt 18058070288710113541,elt 6407640418712142404,elt 7664732091493413869,elt 8834234133943600231,elt 8595688034444051063]]
  ![[elt 3515089648967395780,elt 12918426265863888898,elt 316766108523097807,elt 5209281810017530047,elt 13416783356263886300,elt 5331309237202094332,elt 15281596770130371558],[elt 109303430355282122,elt 4472436182542379515,elt 13999361575485114702,elt 5922661422048535965,elt 11526672193649805324,elt 18056866548035667843,elt 13446185235958954578],[elt 1775659534597002222,elt 10277851827941605538,elt 2895955832529601838,elt 7157005712837390206,elt 6604101962169377402,elt 15126266576201752778,elt 11014273092827074077],[elt 13215949412165549161,elt 6066771125271579863,elt 11467034041485594157,elt 10304040030074613595,elt 9432373572555118097,elt 13599203587847518430,elt 11122387377283727815]]
private def col91_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859]
private theorem colEq91_0:labels 2 3 low9 high9 (Sum.inl 0)=col91_0:=by decide +kernel
private def col91_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846,elt 12666161745327777090]
private theorem colEq91_1:labels 2 3 low9 high9 (Sum.inl 1)=col91_1:=by decide +kernel
private def col91_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980,elt 18104793562557845593]
private theorem colEq91_2:labels 2 3 low9 high9 (Sum.inl 2)=col91_2:=by decide +kernel
private def col91_3:List BF64:=[elt 12238678262416052052,elt 4434217453538490520,elt 14863800344385871798,elt 831718630394178969,elt 15588305590881227224,elt 14402229958428825785,elt 6916148002011163310,elt 13931752214822562026,elt 868989363384747198,elt 6105703808822424813,elt 1]
private theorem colEq91_3:labels 2 3 low9 high9 (Sum.inr 0)=col91_3:=by decide +kernel
private def col91_4:List BF64:=[0,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem colEq91_4:labels 2 3 low9 high9 (Sum.inr 1)=col91_4:=by decide +kernel
private def col91_5:List BF64:=[0,0,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq91_5:labels 2 3 low9 high9 (Sum.inr 2)=col91_5:=by decide +kernel
private def col91_6:List BF64:=[0,0,0,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq91_6:labels 2 3 low9 high9 (Sum.inr 3)=col91_6:=by decide +kernel
private theorem row91_0:∀ t:Ix,dot 4 (decoder91 (Sum.inl 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_1:∀ t:Ix,dot 4 (decoder91 (Sum.inl 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_2:∀ t:Ix,dot 4 (decoder91 (Sum.inl 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_3:∀ t:Ix,dot 4 (decoder91 (Sum.inr 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_4:∀ t:Ix,dot 4 (decoder91 (Sum.inr 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_5:∀ t:Ix,dot 4 (decoder91 (Sum.inr 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_6:∀ t:Ix,dot 4 (decoder91 (Sum.inr 3)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
theorem rank91 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low9 high9 2 3 7 6 4 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder91
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row91_0
 ·exact row91_1
 ·exact row91_2
 ·exact row91_3
 ·exact row91_4
 ·exact row91_5
 ·exact row91_6
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def decoder74:Ix→List BF64:=
 Sum.elim ![[elt 15590375440546575243,elt 11061079570339879819,elt 17575463203400170066,elt 17989347811752876483,elt 1240116146800813610],[elt 18302411843839123562,elt 13457851698627948697,elt 2528664626344610688,elt 14627511806769980494,elt 11443505476673280392],[elt 603471950393575008,elt 2626520322407540352,elt 8819308331572773124,elt 5407446235289193967,elt 18127624859897612330]]
  ![[elt 15724689927439780153,elt 14240732063397884009,elt 10710617965278899231,elt 2596131722014713853,elt 14406353799947806833],[elt 12336734879877133490,elt 9414584303319772373,elt 13235702954534963763,elt 10622096393688228795,elt 8286282506027453661]]
private def col74_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem colEq74_0:labels 2 1 low7 high7 (Sum.inl 0)=col74_0:=by decide +kernel
private def col74_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem colEq74_1:labels 2 1 low7 high7 (Sum.inl 1)=col74_1:=by decide +kernel
private def col74_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem colEq74_2:labels 2 1 low7 high7 (Sum.inl 2)=col74_2:=by decide +kernel
private def col74_3:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq74_3:labels 2 1 low7 high7 (Sum.inr 0)=col74_3:=by decide +kernel
private def col74_4:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq74_4:labels 2 1 low7 high7 (Sum.inr 1)=col74_4:=by decide +kernel
private theorem row74_0:∀ t:Ix,dot 4 (decoder74 (Sum.inl 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_1:∀ t:Ix,dot 4 (decoder74 (Sum.inl 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_2:∀ t:Ix,dot 4 (decoder74 (Sum.inl 2)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_3:∀ t:Ix,dot 4 (decoder74 (Sum.inr 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_4:∀ t:Ix,dot 4 (decoder74 (Sum.inr 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
theorem rank74 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low7 high7 2 1 9 4 4 9 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) decoder74
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row74_0
 ·exact row74_1
 ·exact row74_2
 ·exact row74_3
 ·exact row74_4
end
section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def decoder84x73:Ix→List BF64:=
 Sum.elim ![[elt 6741475072710400891, elt 6379702957646824369, elt 3863032472426293048, elt 10562131234785902000, elt 2181887752068265593], [elt 15497744725710168672, elt 3055202196532373323, elt 12404434938294271633, elt 5532522105772100486, elt 6467759711728816480]]
  ![[elt 8759400471763468242, elt 8585996117361368089, elt 13502110880563641726, elt 15229772067307480630, elt 8131901448386285535], [elt 2350579836698423605, elt 18314770616819693041, elt 10135464428979990224, elt 5934986745384209439, elt 15741094969616798179], [elt 12654912737578656086, elt 2912180985770040540, elt 12180004776551316793, elt 10953331125746963262, elt 16976893271125668237]]
private def col84x73_0:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983, elt 2605943247650469149]
private theorem colEq84x73_0:labels 1 2 low8 high8 (Sum.inl 0)=col84x73_0:=by decide +kernel
private def col84x73_1:List BF64:=[0, elt 9158326827523393227, elt 6482736654892209697, elt 15876300802673912100, elt 13381561737605908189, elt 16992344487832168176, elt 9497451841950448962, elt 13830569347276752923, elt 2927571725181025902, elt 6465835359994121592, elt 3017810787958839846]
private theorem colEq84x73_1:labels 1 2 low8 high8 (Sum.inl 1)=col84x73_1:=by decide +kernel
private def col84x73_2:List BF64:=[elt 1462363865569063631, elt 13441323501902239633, elt 2322049297448366215, elt 7356811269969866638, elt 495541006127658561, elt 7549703835726118081, elt 7048459002220392391, elt 17888673349677367955, elt 7210186885956321138, elt 6279147176467313812, elt 18061388202325500989, 1]
private theorem colEq84x73_2:labels 1 2 low8 high8 (Sum.inr 0)=col84x73_2:=by decide +kernel
private def col84x73_3:List BF64:=[0, elt 1996493105157908309, elt 17414174628332667191, elt 3175425424908977877, elt 15607252919758498888, elt 1556635814323292854, elt 14975067897373785197, elt 14708047315811519506, elt 42203700401925416, elt 11358436996113392820, elt 17277542053276244951, elt 1584895018686421264, 1]
private theorem colEq84x73_3:labels 1 2 low8 high8 (Sum.inr 1)=col84x73_3:=by decide +kernel
private def col84x73_4:List BF64:=[0, 0, elt 6408802207450598605, elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197, elt 6610380169721169096, elt 7445710693482303179, elt 7143937695300394226, elt 4990726079222186732, elt 11060270376076309754, elt 1950452029663107071, elt 840203972272512263, 1]
private theorem colEq84x73_4:labels 1 2 low8 high8 (Sum.inr 2)=col84x73_4:=by decide +kernel
private theorem row84x73_0:∀ t:Ix,dot 5 (decoder84x73 (Sum.inl 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84x73_0];decide +kernel
 ·erw[colEq84x73_1];decide +kernel
 ·erw[colEq84x73_2];decide +kernel
 ·erw[colEq84x73_3];decide +kernel
 ·erw[colEq84x73_4];decide +kernel
private theorem row84x73_1:∀ t:Ix,dot 5 (decoder84x73 (Sum.inl 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84x73_0];decide +kernel
 ·erw[colEq84x73_1];decide +kernel
 ·erw[colEq84x73_2];decide +kernel
 ·erw[colEq84x73_3];decide +kernel
 ·erw[colEq84x73_4];decide +kernel
private theorem row84x73_2:∀ t:Ix,dot 5 (decoder84x73 (Sum.inr 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84x73_0];decide +kernel
 ·erw[colEq84x73_1];decide +kernel
 ·erw[colEq84x73_2];decide +kernel
 ·erw[colEq84x73_3];decide +kernel
 ·erw[colEq84x73_4];decide +kernel
private theorem row84x73_3:∀ t:Ix,dot 5 (decoder84x73 (Sum.inr 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84x73_0];decide +kernel
 ·erw[colEq84x73_1];decide +kernel
 ·erw[colEq84x73_2];decide +kernel
 ·erw[colEq84x73_3];decide +kernel
 ·erw[colEq84x73_4];decide +kernel
private theorem row84x73_4:∀ t:Ix,dot 5 (decoder84x73 (Sum.inr 2)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84x73_0];decide +kernel
 ·erw[colEq84x73_1];decide +kernel
 ·erw[colEq84x73_2];decide +kernel
 ·erw[colEq84x73_3];decide +kernel
 ·erw[colEq84x73_4];decide +kernel
theorem rank84 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low8 high8 1 2 9 4 5 10 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) decoder84x73
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row84x73_0
 ·exact row84x73_1
 ·exact row84x73_2
 ·exact row84x73_3
 ·exact row84x73_4
