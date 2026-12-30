import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace utN
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
variable {P:ℕ} {h l:F[X]}
private theorem N7 (f:Frame S P D h l p) (e0:S.e.natDegree=0) (AUr:p.coeff 3=0):
  ∃ q:F[X],q.natDegree<=p.natDegree/\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree/\
   Cwz S 1 (h+q)/\Cwz S 1 (l+q^P)/\q.coeff 3=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,<-mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Cwz S 1 b):Cwz S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[<-eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[<-aa,natDegree_C_mul zn],
  by rw[<-bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_,by simp[q,coeff_C_mul,AUr]⟩
 .intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 .intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
private theorem Ls (η:BF64→+*F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=4) (AUr:p.coeff 3=0)
  (small:2^b*p.natDegree<2^s)
  (Ef3:2^a*S.U.natDegree<=2^(k+m)) (Ef4:2^b*S.J.natDegree<=2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) ->List BF64)
  (len:∀ i,s+(w i).length<=j)
  (inv:∀ i t,dot s (w i) (ABT a b lo hi t)=if i=t then 1 else 0):
  Cut S (2^k):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 obtain ⟨q,dq,dv,du,zv,zu,qeq⟩:=N7 f e0 AUr
 have sq:ATk q:=by
  intro n pos nc
  have tn:n<=4:=(le_natDegree_of_ne_zero nc).trans (dq.trans dp)
  interval_cases n
  .exact ⟨0,rfl⟩
  .exact ⟨1,rfl⟩
  .exact False.elim (nc qeq)
  .exact ⟨2,rfl⟩
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply GTH S (orbit a b u v) k m
 .rintro (i|i)
  .exact ((ueW η lo).add (sq.ASe j)).ASe _
  .exact ((ueW η hi).add sq).ASe _
 .rintro (i|i)
  .change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=a by omega))).trans Ef3
  .change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=b by omega))).trans Ef4
 .rintro (i|i) R _ _ σ x y nil hJ hU he
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  .rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 .apply recover η s w _ _ inv
  rintro i (t|t) n low high
  .have nj:n<j:=high.trans_le (len i)
   rw[orbit,ABT,<-ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  .rw[orbit,ABT,<-ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<=b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 .simpa only [Fintype.card_sum,Fintype.card_fin] using dim
section
local notation "Ix" => Fin 4 ⊕ Fin 2
private def K4:Ix->List BF64:=
 Sum.elim ![[HE 4484140512773743042,HE 11019003446314711748,HE 11474893901739417222,HE 4592802528464326532,HE 575297296041717465,HE 11606435768587179088],[HE 5069854550960801788,HE 11056395828453456971,HE 6978550393047929951,HE 15083485153424511890,HE 5596783225622312916,HE 17130020895964281855],[HE 17013172287378878214,HE 8726590913316251093,HE 8899563601372593233,HE 4422803707134437194,HE 4919705436184828084,HE 12660926662767464806],[HE 7960768121735471064,HE 9174373127164473427,HE 11698955081846743912,HE 16830891607133168172,HE 8098643594530148623,HE 5822805944840499147]]
  ![[HE 11370794385020507288,HE 5848357017437396254,HE 7120604203648230154,HE 10699246508499918709,HE 15703462115485534240,HE 16083429801790702976],[HE 5823865400678720030,HE 17309659548417394329,HE 14508690096152417533,HE 15773013628286015220,HE 15890901953865735832,HE 11808140000249725071]]
private def MM:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983]
private theorem K5:ABT 3 1 AHr AG6 (Sum.inl 0)=MM:=by decide+kernel
private def MN:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592]
private theorem K6:ABT 3 1 AHr AG6 (Sum.inl 1)=MN:=by decide+kernel
private def MP:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235]
private theorem K7:ABT 3 1 AHr AG6 (Sum.inl 2)=MP:=by decide+kernel
private def MT:List BF64:=[0,0,0,HE 8090118790907838002,HE 4959244458758202839,HE 8853641157121574737,HE 12242529151800618435,HE 1728827783438920413,HE 4512669367666593824,HE 13240499667915595434,HE 14980625566574664329,HE 6907510793186970840]
private theorem K8:ABT 3 1 AHr AG6 (Sum.inl 3)=MT:=by decide+kernel
private def MZ:List BF64:=[HE 7749400760350612682,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,HE 1]
private theorem K9:ABT 3 1 AHr AG6 (Sum.inr 0)=MZ:=by decide+kernel
private def Mc:List BF64:=[0,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]
private theorem Kj:ABT 3 1 AHr AG6 (Sum.inr 1)=Mc:=by decide+kernel
private theorem NL:∀ t:Ix,dot 3 (K4 (Sum.inl 0)) (ABT 3 1 AHr AG6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem Nn:∀ t:Ix,dot 3 (K4 (Sum.inl 1)) (ABT 3 1 AHr AG6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem Nr:∀ t:Ix,dot 3 (K4 (Sum.inl 2)) (ABT 3 1 AHr AG6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem Nt:∀ t:Ix,dot 3 (K4 (Sum.inl 3)) (ABT 3 1 AHr AG6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem Nz:∀ t:Ix,dot 3 (K4 (Sum.inr 0)) (ABT 3 1 AHr AG6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
private theorem O0:∀ t:Ix,dot 3 (K4 (Sum.inr 1)) (ABT 3 1 AHr AG6 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[K5];decide+kernel
 .erw[K6];decide+kernel
 .erw[K7];decide+kernel
 .erw[K8];decide+kernel
 .erw[K9];decide+kernel
 .erw[Kj];decide+kernel
theorem FpL (η:BF64→+*F)
  (f:Frame S 512 4096 (linear η AG6) (linear η AHr) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η AHr AG6 3 1 8 5 3 9 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) K4
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact NL
 .exact Nn
 .exact Nr
 .exact Nt
 .exact Nz
 .exact O0
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def uvg:Ix->List BF64:=
 Sum.elim ![[HE 5849802263833343786,HE 10241051082440116603,HE 9899571926773678717,HE 13290598168398527740,HE 12580852015109899118,HE 12070598949330898570],[HE 10090373176841441181,HE 12629510820501886547,HE 1617146457627576470,HE 2486309902922901480,HE 11273724950238368241,HE 11383021428616747799],[HE 10717902161105147872,HE 16450148077573577333,HE 2035396617818921125,HE 302741795305337271,HE 666531194222047216,HE 4975700188900284683]]
  ![[HE 13749650252719763435,HE 3082056269119695510,HE 15340129586819007308,HE 8091957543789279813,HE 8514302848195630614,HE 12081599063993206861],[HE 10307542972758182643,HE 15496651978797845121,HE 9141247024110447899,HE 10805731811449683198,HE 15228234944993218053,HE 1830767709786688498],[HE 17060135437099250691,HE 8546171806301071673,HE 12994416035417290752,HE 5349720407943126107,HE 12864929311080528048,HE 4504380010288028271]]
private def JjE:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149]
private theorem uxy:ABT 2 2 Abc AcN (Sum.inl 0)=JjE:=by decide+kernel
private def JjF:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846]
private theorem uxz:ABT 2 2 Abc AcN (Sum.inl 1)=JjF:=by decide+kernel
private def JjG:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235,HE 7964994287021530980]
private theorem ux1:ABT 2 2 Abc AcN (Sum.inl 2)=JjG:=by decide+kernel
private def JjH:List BF64:=[HE 1462363865569063631,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,HE 1]
private theorem ux2:ABT 2 2 Abc AcN (Sum.inr 0)=JjH:=by decide+kernel
private def M8:List BF64:=[0,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,HE 1]
private theorem L5:ABT 2 2 Abc AcN (Sum.inr 1)=M8:=by decide+kernel
private def M9:List BF64:=[0,0,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]
private theorem L6:ABT 2 2 Abc AcN (Sum.inr 2)=M9:=by decide+kernel
private theorem P8:∀ t:Ix,dot 4 (uvg (Sum.inl 0)) (ABT 2 2 Abc AcN t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
private theorem P9:∀ t:Ix,dot 4 (uvg (Sum.inl 1)) (ABT 2 2 Abc AcN t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
private theorem PL:∀ t:Ix,dot 4 (uvg (Sum.inl 2)) (ABT 2 2 Abc AcN t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
private theorem PR:∀ t:Ix,dot 4 (uvg (Sum.inr 0)) (ABT 2 2 Abc AcN t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
private theorem Pe:∀ t:Ix,dot 4 (uvg (Sum.inr 1)) (ABT 2 2 Abc AcN t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
private theorem Pn:∀ t:Ix,dot 4 (uvg (Sum.inr 2)) (ABT 2 2 Abc AcN t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uxy];decide+kernel
 .erw[uxz];decide+kernel
 .erw[ux1];decide+kernel
 .erw[ux2];decide+kernel
 .erw[L5];decide+kernel
 .erw[L6];decide+kernel
theorem Haq (η:BF64→+*F)
  (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η Abc AcN 2 2 8 5 4 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact P8
 .exact P9
 .exact PL
 .exact PR
 .exact Pe
 .exact Pn
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def utZ:Ix->List BF64:=
 Sum.elim ![[HE 3690567799491595744,HE 12579913165045486911,HE 7659881544491538515,HE 7969475100760793374,HE 11800212921961491651,HE 11408122756081771715,HE 2989469061241671850],[HE 11525591848393748723,HE 9519549576886704336,HE 4934133433850885392,HE 7716485378500346681,HE 6236162608959359747,HE 948174294202473944,HE 2013551018854598472],[HE 7760765532189594205,HE 11698525576379271572,HE 18058070288710113541,HE 6407640418712142404,HE 7664732091493413869,HE 8834234133943600231,HE 8595688034444051063]]
  ![[HE 3515089648967395780,HE 12918426265863888898,HE 316766108523097807,HE 5209281810017530047,HE 13416783356263886300,HE 5331309237202094332,HE 15281596770130371558],[HE 109303430355282122,HE 4472436182542379515,HE 13999361575485114702,HE 5922661422048535965,HE 11526672193649805324,HE 18056866548035667843,HE 13446185235958954578],[HE 1775659534597002222,HE 10277851827941605538,HE 2895955832529601838,HE 7157005712837390206,HE 6604101962169377402,HE 15126266576201752778,HE 11014273092827074077],[HE 13215949412165549161,HE 6066771125271579863,HE 11467034041485594157,HE 10304040030074613595,HE 9432373572555118097,HE 13599203587847518430,HE 11122387377283727815]]
private def JjI:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149,HE 6281003321732852859]
private theorem uvY:ABT 2 3 AqA A9F (Sum.inl 0)=JjI:=by decide+kernel
private def JjJ:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846,HE 12666161745327777090]
private theorem uvZ:ABT 2 3 AqA A9F (Sum.inl 1)=JjJ:=by decide+kernel
private def JjK:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235,HE 7964994287021530980,HE 18104793562557845593]
private theorem uva:ABT 2 3 AqA A9F (Sum.inl 2)=JjK:=by decide+kernel
private def JjL:List BF64:=[HE 12238678262416052052,HE 4434217453538490520,HE 14863800344385871798,HE 831718630394178969,HE 15588305590881227224,HE 14402229958428825785,HE 6916148002011163310,HE 13931752214822562026,HE 868989363384747198,HE 6105703808822424813,HE 1]
private theorem uvb:ABT 2 3 AqA A9F (Sum.inr 0)=JjL:=by decide+kernel
private def JjM:List BF64:=[0,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,HE 1]
private theorem uvc:ABT 2 3 AqA A9F (Sum.inr 1)=JjM:=by decide+kernel
private def N5:List BF64:=[0,0,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,HE 1]
private theorem K2:ABT 2 3 AqA A9F (Sum.inr 2)=N5:=by decide+kernel
private def N6:List BF64:=[0,0,0,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]
private theorem K3:ABT 2 3 AqA A9F (Sum.inr 3)=N6:=by decide+kernel
private theorem Q3:∀ t:Ix,dot 4 (utZ (Sum.inl 0)) (ABT 2 3 AqA A9F t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
private theorem Q4:∀ t:Ix,dot 4 (utZ (Sum.inl 1)) (ABT 2 3 AqA A9F t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
private theorem Q6:∀ t:Ix,dot 4 (utZ (Sum.inl 2)) (ABT 2 3 AqA A9F t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
private theorem Q7:∀ t:Ix,dot 4 (utZ (Sum.inr 0)) (ABT 2 3 AqA A9F t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
private theorem Q8:∀ t:Ix,dot 4 (utZ (Sum.inr 1)) (ABT 2 3 AqA A9F t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
private theorem N8:∀ t:Ix,dot 4 (utZ (Sum.inr 2)) (ABT 2 3 AqA A9F t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
private theorem N9:∀ t:Ix,dot 4 (utZ (Sum.inr 3)) (ABT 2 3 AqA A9F t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[uvY];decide+kernel
 .erw[uvZ];decide+kernel
 .erw[uva];decide+kernel
 .erw[uvb];decide+kernel
 .erw[uvc];decide+kernel
 .erw[K2];decide+kernel
 .erw[K3];decide+kernel
theorem Imf (η:BF64→+*F)
  (f:Frame S 2048 1024 (linear η A9F) (linear η AqA) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=1):Cut S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η AqA A9F 2 3 7 6 4 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact Q3
 .exact Q4
 .exact Q6
 .exact Q7
 .exact Q8
 .exact N8
 .exact N9
end
section
local notation "Ix" => Fin 2 ⊕ Fin 4
private def Lw:Ix->List BF64:=
 Sum.elim
  ![[HE 4096746891608475880,HE 14191161347443337604,HE 15609622953482981690,HE 17496553789548032574,HE 4901484584434910380,HE 12019196329003482928],
    [HE 12588081969168169742,HE 11592016686003305058,HE 18353544735566157551,HE 12191967922667477473,HE 7258843492509341554,HE 1718534029507946253]]
  ![[HE 10240899775670423880,HE 10289433409294936375,HE 3685156797407901209,HE 3287830029934278142,HE 9872161973369041434,HE 12619557809419540773],
    [HE 17966897247241517899,HE 6711164256715586742,HE 410757228127710348,HE 289738635712998439,HE 11179158481735598432,HE 15915565753810499349],
    [HE 3171682067526555329,HE 1512813940846704807,HE 4391967044499106710,HE 10455767589780219305,HE 10609348344630112648,HE 17451643660841973427],
    [HE 13830782922699885487,HE 123449203630748436,HE 11129597867647376950,HE 3950038821647654266,HE 4096064379338784006,HE 12277607681207213850]]
private theorem Lx (i:Ix):∀ t:Ix,dot 5 (Lw i) (ABT 1 3 AqA A9F t)=
  if i=t then 1 else 0:=by
 rintro (t|t)<;>rcases i with (i|i)<;>fin_cases i<;>fin_cases t<;>decide+kernel
theorem LYK (η:BF64→+*F)
  (f:Frame S 2048 1024 (linear η A9F) (linear η AqA) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=2):Cut S 256:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 have m3:p.coeff 3=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 apply Ls η AqA A9F 1 3 8 5 5 11 f e0 (by omega) m3
  (by omega) (by omega) (by omega) (by decide) Lw
 .rintro (i|i)<;>fin_cases i<;>decide
 exact Lx
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def L7:Ix->List BF64:=
 Sum.elim ![[HE 15590375440546575243,HE 11061079570339879819,HE 17575463203400170066,HE 17989347811752876483,HE 1240116146800813610],[HE 18302411843839123562,HE 13457851698627948697,HE 2528664626344610688,HE 14627511806769980494,HE 11443505476673280392],[HE 603471950393575008,HE 2626520322407540352,HE 8819308331572773124,HE 5407446235289193967,HE 18127624859897612330]]
  ![[HE 15724689927439780153,HE 14240732063397884009,HE 10710617965278899231,HE 2596131722014713853,HE 14406353799947806833],[HE 12336734879877133490,HE 9414584303319772373,HE 13235702954534963763,HE 10622096393688228795,HE 8286282506027453661]]
private def Md:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983]
private theorem L9:ABT 2 1 AHr AG6 (Sum.inl 0)=Md:=by decide+kernel
private def Mo:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592]
private theorem LC:ABT 2 1 AHr AG6 (Sum.inl 1)=Mo:=by decide+kernel
private def Mp:List BF64:=[0,0,HE 13853645106257191410,HE 17908870440224204909,HE 2969542794763813517,HE 11875116620339056907,HE 789391445589156737,HE 15286385353061923909,HE 13060815038639359912,HE 7752938063327597967,HE 16851890254278694235]
private theorem LI:ABT 2 1 AHr AG6 (Sum.inl 2)=Mp:=by decide+kernel
private def Mr:List BF64:=[HE 7749400760350612682,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,HE 1]
private theorem LL:ABT 2 1 AHr AG6 (Sum.inr 0)=Mr:=by decide+kernel
private def M5:List BF64:=[0,HE 10350846048616532803,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,HE 1]
private theorem LP:ABT 2 1 AHr AG6 (Sum.inr 1)=M5:=by decide+kernel
private theorem O2:∀ t:Ix,dot 4 (L7 (Sum.inl 0)) (ABT 2 1 AHr AG6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
 .erw[LP];decide+kernel
private theorem On:∀ t:Ix,dot 4 (L7 (Sum.inl 1)) (ABT 2 1 AHr AG6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
 .erw[LP];decide+kernel
private theorem P5:∀ t:Ix,dot 4 (L7 (Sum.inl 2)) (ABT 2 1 AHr AG6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
 .erw[LP];decide+kernel
private theorem P6:∀ t:Ix,dot 4 (L7 (Sum.inr 0)) (ABT 2 1 AHr AG6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
 .erw[LP];decide+kernel
private theorem P7:∀ t:Ix,dot 4 (L7 (Sum.inr 1)) (ABT 2 1 AHr AG6 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[L9];decide+kernel
 .erw[LC];decide+kernel
 .erw[LI];decide+kernel
 .erw[LL];decide+kernel
 .erw[LP];decide+kernel
theorem Hap (η:BF64→+*F)
  (f:Frame S 512 4096 (linear η AG6) (linear η AHr) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=4) (AUr:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply Ls η AHr AG6 2 1 9 4 4 9 f e0 (by omega) AUr
  (by omega) (by omega) (by omega) (by decide) L7
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact O2
 .exact On
 .exact P5
 .exact P6
 .exact P7
end
section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def L8:Ix->List BF64:=
 Sum.elim ![[HE 6741475072710400891,HE 6379702957646824369,HE 3863032472426293048,HE 10562131234785902000,HE 2181887752068265593],[HE 15497744725710168672,HE 3055202196532373323,HE 12404434938294271633,HE 5532522105772100486,HE 6467759711728816480]]
  ![[HE 8759400471763468242,HE 8585996117361368089,HE 13502110880563641726,HE 15229772067307480630,HE 8131901448386285535],[HE 2350579836698423605,HE 18314770616819693041,HE 10135464428979990224,HE 5934986745384209439,HE 15741094969616798179],[HE 12654912737578656086,HE 2912180985770040540,HE 12180004776551316793,HE 10953331125746963262,HE 16976893271125668237]]
private def Mx:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149]
private theorem LR:ABT 1 2 Abc AcN (Sum.inl 0)=Mx:=by decide+kernel
private def N0:List BF64:=[0,HE 9158326827523393227,HE 6482736654892209697,HE 15876300802673912100,HE 13381561737605908189,HE 16992344487832168176,HE 9497451841950448962,HE 13830569347276752923,HE 2927571725181025902,HE 6465835359994121592,HE 3017810787958839846]
private theorem Lg:ABT 1 2 Abc AcN (Sum.inl 1)=N0:=by decide+kernel
private def N1:List BF64:=[HE 1462363865569063631,HE 13441323501902239633,HE 2322049297448366215,HE 7356811269969866638,HE 495541006127658561,HE 7549703835726118081,HE 7048459002220392391,HE 17888673349677367955,HE 7210186885956321138,HE 6279147176467313812,HE 18061388202325500989,1]
private theorem Ln:ABT 1 2 Abc AcN (Sum.inr 0)=N1:=by decide+kernel
private def N2:List BF64:=[0,HE 1996493105157908309,HE 17414174628332667191,HE 3175425424908977877,HE 15607252919758498888,HE 1556635814323292854,HE 14975067897373785197,HE 14708047315811519506,HE 42203700401925416,HE 11358436996113392820,HE 17277542053276244951,HE 1584895018686421264,1]
private theorem Lo:ABT 1 2 Abc AcN (Sum.inr 1)=N2:=by decide+kernel
private def N4:List BF64:=[0,0,HE 6408802207450598605,HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,HE 6610380169721169096,HE 7445710693482303179,HE 7143937695300394226,HE 4990726079222186732,HE 11060270376076309754,HE 1950452029663107071,HE 840203972272512263,1]
private theorem Lq:ABT 1 2 Abc AcN (Sum.inr 2)=N4:=by decide+kernel
private theorem Po:∀ t:Ix,dot 5 (L8 (Sum.inl 0)) (ABT 1 2 Abc AcN t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
private theorem Pq:∀ t:Ix,dot 5 (L8 (Sum.inl 1)) (ABT 1 2 Abc AcN t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
private theorem Py:∀ t:Ix,dot 5 (L8 (Sum.inr 0)) (ABT 1 2 Abc AcN t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
private theorem Q0:∀ t:Ix,dot 5 (L8 (Sum.inr 1)) (ABT 1 2 Abc AcN t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
private theorem Q1:∀ t:Ix,dot 5 (L8 (Sum.inr 2)) (ABT 1 2 Abc AcN t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 .erw[LR];decide+kernel
 .erw[Lg];decide+kernel
 .erw[Ln];decide+kernel
 .erw[Lo];decide+kernel
 .erw[Lq];decide+kernel
theorem O3p (η:BF64→+*F)
  (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree<=4) (AUr:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply Ls η Abc AcN 1 2 9 4 5 10 f e0 (by omega) AUr
  (by omega) (by omega) (by omega) (by decide) L8
 .rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 .exact Po
 .exact Pq
 .exact Py
 .exact Q0
 .exact Q1
