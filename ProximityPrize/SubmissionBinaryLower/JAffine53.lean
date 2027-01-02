import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace utN
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{D:ℕ}{p:F[X]}
variable {P:ℕ}{h l:F[X]}
private lemma ud(f:Frame S P D h l p)(r:S.e.natDegree=0)(c:p.coeff 3=0):
  ∃ q:F[X],q.natDegree<=p.natDegree /\
   (h+q).natDegree=S.J.natDegree/\(l+q^P).natDegree=S.U.natDegree /\
   a5o S 1 (h+q)/\a5o S 1 (l+q^P)/\q.coeff 3=0:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp r
 have d:z≠0:=by intro s;apply f.en;rw[<-hz,s,map_zero]
 let q:=C z⁻¹*p
 have o:C z*q=p:=by
  unfold q
  rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ d,map_one,one_mul]
 have m:C z*(h+q)=S.J:=by rw[mul_add,o,hz,mul_comm,f.ej]
 have n:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,<-mul_pow,o,hz,mul_comm,f.eu,f.len]
 have zero {t:F}{a b:F[X]}(tn:t≠0)(eq:C t*a=b)
   (univ:a5o S 1 b):a5o S 1 a:=by
  intro R _ _ σ x y nil g j k
  have z:=univ R σ x y nil g j k
  rw[<-eq,map_mul] at z
  apply((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine⟨q,natDegree_C_mul_le _ _,by rw[<-m,natDegree_C_mul d],
  by rw[<-n,natDegree_C_mul (pow_ne_zero _ d)],zero d m ?_,zero (pow_ne_zero _ d) n ?_,by simp[q,coeff_C_mul,c]⟩
 ·intro R _ _ σ x y nil g j k
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact g
 ·intro R _ _ σ x y nil g j k
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact j
private lemma wH(η:BF64 →+* F)(o l:List BF64)
  (a b k m s j:ℕ)(f:Frame S (2^j) D (linear η l) (linear η o) p)
  (E:S.e.natDegree=0)(K:p.natDegree<=4)(d:p.coeff 3=0)
  (c:2^b*p.natDegree<2^s)
  (g:2^a*S.U.natDegree<=2^(k+m))(h:2^b*S.J.natDegree<=2^(k+m))
  (A:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1)->List BF64)
  (C:∀ i,s+(w i).length<=j)
  (B:∀ i t,dot s (w i) (KT a b o l t)=if i=t then 1 else 0):
  Pb S (2^k):=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp E
 have V:z≠0:=by intro L;apply f.en;rw[<-hz,L,map_zero]
 obtain⟨q,dq,dv,du,zv,zu,qeq⟩:=ud f E d
 have I:aa5 q:=by
  intro n N G
  have T:n<=4:=(le_natDegree_of_ne_zero G).trans (dq.trans K)
  interval_cases n
  ·exact⟨0,rfl⟩
  ·exact⟨1,rfl⟩
  ·exact False.elim (G qeq)
  ·exact⟨2,rfl⟩
 let u:=linear η o+q^(2^j)
 let v:=linear η l+q
 apply cQh S (orbit a b u v) k m
 ·rintro(i|i)
  ·exact((ueW η o).add (I.ad4 j)).ad4 _
  ·exact((ueW η l).add I).ad4 _
 ·rintro(i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=a by omega))).trans g
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=b by omega))).trans h
 ·rintro(i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ B
  rintro i (t|t) n low high
  ·have M:n< j:=high.trans_le (C i)
   rw[orbit,KT,<-ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra H
   rw[<-pow_mul,Nat.mul_comm,pow_mul] at H
   obtain⟨r,hr,_⟩:=uiL _ _ _ H
   have O:r≠0:=by intro P;rw[P,zero_mul] at hr;exact(by positivity:0<(2:ℕ)^n).ne' hr
   have Q:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero O)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) M
   omega
  ·rw[orbit,KT,<-ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val<=b by omega)) dq) (c.trans_le (Nat.pow_le_pow_right oQ low))
 ·simpa only[Fintype.card_sum,Fintype.card_fin] using A
section
local notation "Ix" => Fin 4 ⊕ Fin 2
private def wc:Ix->List BF64:=
 Sum.elim ![[iU 4484140512773743042,iU 11019003446314711748,iU 11474893901739417222,iU 4592802528464326532,iU 575297296041717465,iU 11606435768587179088],[iU 5069854550960801788,iU 11056395828453456971,iU 6978550393047929951,iU 15083485153424511890,iU 5596783225622312916,iU 17130020895964281855],[iU 17013172287378878214,iU 8726590913316251093,iU 8899563601372593233,iU 4422803707134437194,iU 4919705436184828084,iU 12660926662767464806],[iU 7960768121735471064,iU 9174373127164473427,iU 11698955081846743912,iU 16830891607133168172,iU 8098643594530148623,iU 5822805944840499147]]
  ![[iU 11370794385020507288,iU 5848357017437396254,iU 7120604203648230154,iU 10699246508499918709,iU 15703462115485534240,iU 16083429801790702976],[iU 5823865400678720030,iU 17309659548417394329,iU 14508690096152417533,iU 15773013628286015220,iU 15890901953865735832,iU 11808140000249725071]]
private def wW:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983]
private lemma wj:KT 3 1 Qm Os (Sum.inl 0)=wW:=by decide+kernel
private def wX:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592]
private lemma wk:KT 3 1 Qm Os (Sum.inl 1)=wX:=by decide+kernel
private def wY:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235]
private lemma wl:KT 3 1 Qm Os (Sum.inl 2)=wY:=by decide+kernel
private def wZ:List BF64:=[0,0,0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329,iU 6907510793186970840]
private lemma wm:KT 3 1 Qm Os (Sum.inl 3)=wZ:=by decide+kernel
private def w0:List BF64:=[iU 7749400760350612682,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,iU 1]
private lemma wn:KT 3 1 Qm Os (Sum.inr 0)=w0:=by decide+kernel
private def w1:List BF64:=[0,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]
private lemma wo:KT 3 1 Qm Os (Sum.inr 1)=w1:=by decide+kernel
private lemma ug:∀ t:Ix,dot 3 (wc (Sum.inl 0)) (KT 3 1 Qm Os t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wj];decide+kernel
 ·erw[wk];decide+kernel
 ·erw[wl];decide+kernel
 ·erw[wm];decide+kernel
 ·erw[wn];decide+kernel
 ·erw[wo];decide+kernel
private lemma uh:∀ t:Ix,dot 3 (wc (Sum.inl 1)) (KT 3 1 Qm Os t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wj];decide+kernel
 ·erw[wk];decide+kernel
 ·erw[wl];decide+kernel
 ·erw[wm];decide+kernel
 ·erw[wn];decide+kernel
 ·erw[wo];decide+kernel
private lemma ui:∀ t:Ix,dot 3 (wc (Sum.inl 2)) (KT 3 1 Qm Os t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wj];decide+kernel
 ·erw[wk];decide+kernel
 ·erw[wl];decide+kernel
 ·erw[wm];decide+kernel
 ·erw[wn];decide+kernel
 ·erw[wo];decide+kernel
private lemma uj:∀ t:Ix,dot 3 (wc (Sum.inl 3)) (KT 3 1 Qm Os t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wj];decide+kernel
 ·erw[wk];decide+kernel
 ·erw[wl];decide+kernel
 ·erw[wm];decide+kernel
 ·erw[wn];decide+kernel
 ·erw[wo];decide+kernel
private lemma uk:∀ t:Ix,dot 3 (wc (Sum.inr 0)) (KT 3 1 Qm Os t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wj];decide+kernel
 ·erw[wk];decide+kernel
 ·erw[wl];decide+kernel
 ·erw[wm];decide+kernel
 ·erw[wn];decide+kernel
 ·erw[wo];decide+kernel
private lemma ul:∀ t:Ix,dot 3 (wc (Sum.inr 1)) (KT 3 1 Qm Os t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wj];decide+kernel
 ·erw[wk];decide+kernel
 ·erw[wl];decide+kernel
 ·erw[wm];decide+kernel
 ·erw[wn];decide+kernel
 ·erw[wo];decide+kernel
lemma cxK(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (a:S.e.natDegree=0)(b:p.natDegree<=2):Pb S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η Qm Os 3 1 8 5 3 9 f a oT
  oT oT oT oQ wc
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact ug
 ·exact uh
 ·exact ui
 ·exact uj
 ·exact uk
 ·exact ul
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def wi:Ix->List BF64:=
 Sum.elim ![[iU 5849802263833343786,iU 10241051082440116603,iU 9899571926773678717,iU 13290598168398527740,iU 12580852015109899118,iU 12070598949330898570],[iU 10090373176841441181,iU 12629510820501886547,iU 1617146457627576470,iU 2486309902922901480,iU 11273724950238368241,iU 11383021428616747799],[iU 10717902161105147872,iU 16450148077573577333,iU 2035396617818921125,iU 302741795305337271,iU 666531194222047216,iU 4975700188900284683]]
  ![[iU 13749650252719763435,iU 3082056269119695510,iU 15340129586819007308,iU 8091957543789279813,iU 8514302848195630614,iU 12081599063993206861],[iU 10307542972758182643,iU 15496651978797845121,iU 9141247024110447899,iU 10805731811449683198,iU 15228234944993218053,iU 1830767709786688498],[iU 17060135437099250691,iU 8546171806301071673,iU 12994416035417290752,iU 5349720407943126107,iU 12864929311080528048,iU 4504380010288028271]]
private def wK:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149]
private lemma wv:KT 2 2 aeN aeK (Sum.inl 0)=wK:=by decide+kernel
private def wL:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846]
private lemma ww:KT 2 2 aeN aeK (Sum.inl 1)=wL:=by decide+kernel
private def wM:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235,iU 7964994287021530980]
private lemma wt:KT 2 2 aeN aeK (Sum.inl 2)=wM:=by decide+kernel
private def wN:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,iU 1]
private lemma wu:KT 2 2 aeN aeK (Sum.inr 0)=wN:=by decide+kernel
private def wU:List BF64:=[0,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,iU 1]
private lemma wp:KT 2 2 aeN aeK (Sum.inr 1)=wU:=by decide+kernel
private def wV:List BF64:=[0,0,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]
private lemma wq:KT 2 2 aeN aeK (Sum.inr 2)=wV:=by decide+kernel
private lemma ur:∀ t:Ix,dot 4 (wi (Sum.inl 0)) (KT 2 2 aeN aeK t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wv];decide+kernel
 ·erw[ww];decide+kernel
 ·erw[wt];decide+kernel
 ·erw[wu];decide+kernel
 ·erw[wp];decide+kernel
 ·erw[wq];decide+kernel
private lemma us:∀ t:Ix,dot 4 (wi (Sum.inl 1)) (KT 2 2 aeN aeK t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wv];decide+kernel
 ·erw[ww];decide+kernel
 ·erw[wt];decide+kernel
 ·erw[wu];decide+kernel
 ·erw[wp];decide+kernel
 ·erw[wq];decide+kernel
private lemma ut:∀ t:Ix,dot 4 (wi (Sum.inl 2)) (KT 2 2 aeN aeK t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wv];decide+kernel
 ·erw[ww];decide+kernel
 ·erw[wt];decide+kernel
 ·erw[wu];decide+kernel
 ·erw[wp];decide+kernel
 ·erw[wq];decide+kernel
private lemma uu:∀ t:Ix,dot 4 (wi (Sum.inr 0)) (KT 2 2 aeN aeK t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wv];decide+kernel
 ·erw[ww];decide+kernel
 ·erw[wt];decide+kernel
 ·erw[wu];decide+kernel
 ·erw[wp];decide+kernel
 ·erw[wq];decide+kernel
private lemma uv:∀ t:Ix,dot 4 (wi (Sum.inr 1)) (KT 2 2 aeN aeK t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wv];decide+kernel
 ·erw[ww];decide+kernel
 ·erw[wt];decide+kernel
 ·erw[wu];decide+kernel
 ·erw[wp];decide+kernel
 ·erw[wq];decide+kernel
private lemma uw:∀ t:Ix,dot 4 (wi (Sum.inr 2)) (KT 2 2 aeN aeK t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wv];decide+kernel
 ·erw[ww];decide+kernel
 ·erw[wt];decide+kernel
 ·erw[wu];decide+kernel
 ·erw[wp];decide+kernel
 ·erw[wq];decide+kernel
lemma dHI(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (a:S.e.natDegree=0)(b:p.natDegree<=2):Pb S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η aeN aeK 2 2 8 5 4 10 f a oT
  oT oT oT oQ wi
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact ur
 ·exact us
 ·exact ut
 ·exact uu
 ·exact uv
 ·exact uw
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def W:Ix->List BF64:=
 Sum.elim ![[iU 3690567799491595744,iU 12579913165045486911,iU 7659881544491538515,iU 7969475100760793374,iU 11800212921961491651,iU 11408122756081771715,iU 2989469061241671850],[iU 11525591848393748723,iU 9519549576886704336,iU 4934133433850885392,iU 7716485378500346681,iU 6236162608959359747,iU 948174294202473944,iU 2013551018854598472],[iU 7760765532189594205,iU 11698525576379271572,iU 18058070288710113541,iU 6407640418712142404,iU 7664732091493413869,iU 8834234133943600231,iU 8595688034444051063]]
  ![[iU 3515089648967395780,iU 12918426265863888898,iU 316766108523097807,iU 5209281810017530047,iU 13416783356263886300,iU 5331309237202094332,iU 15281596770130371558],[iU 109303430355282122,iU 4472436182542379515,iU 13999361575485114702,iU 5922661422048535965,iU 11526672193649805324,iU 18056866548035667843,iU 13446185235958954578],[iU 1775659534597002222,iU 10277851827941605538,iU 2895955832529601838,iU 7157005712837390206,iU 6604101962169377402,iU 15126266576201752778,iU 11014273092827074077],[iU 13215949412165549161,iU 6066771125271579863,iU 11467034041485594157,iU 10304040030074613595,iU 9432373572555118097,iU 13599203587847518430,iU 11122387377283727815]]
private def wO:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149,iU 6281003321732852859]
private lemma wd:KT 2 3 apf aoc (Sum.inl 0)=wO:=by decide+kernel
private def wP:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846,iU 12666161745327777090]
private lemma we:KT 2 3 apf aoc (Sum.inl 1)=wP:=by decide+kernel
private def wQ:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235,iU 7964994287021530980,iU 18104793562557845593]
private lemma wf:KT 2 3 apf aoc (Sum.inl 2)=wQ:=by decide+kernel
private def wR:List BF64:=[iU 12238678262416052052,iU 4434217453538490520,iU 14863800344385871798,iU 831718630394178969,iU 15588305590881227224,iU 14402229958428825785,iU 6916148002011163310,iU 13931752214822562026,iU 868989363384747198,iU 6105703808822424813,iU 1]
private lemma wg:KT 2 3 apf aoc (Sum.inr 0)=wR:=by decide+kernel
private def wS:List BF64:=[0,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,iU 1]
private lemma wh:KT 2 3 apf aoc (Sum.inr 1)=wS:=by decide+kernel
private def ub:List BF64:=[0,0,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,iU 1]
private lemma wa:KT 2 3 apf aoc (Sum.inr 2)=ub:=by decide+kernel
private def uc:List BF64:=[0,0,0,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]
private lemma wb:KT 2 3 apf aoc (Sum.inr 3)=uc:=by decide+kernel
private lemma uC:∀ t:Ix,dot 4 (W (Sum.inl 0)) (KT 2 3 apf aoc t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
private lemma uD:∀ t:Ix,dot 4 (W (Sum.inl 1)) (KT 2 3 apf aoc t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
private lemma uE:∀ t:Ix,dot 4 (W (Sum.inl 2)) (KT 2 3 apf aoc t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
private lemma uF:∀ t:Ix,dot 4 (W (Sum.inr 0)) (KT 2 3 apf aoc t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
private lemma uG:∀ t:Ix,dot 4 (W (Sum.inr 1)) (KT 2 3 apf aoc t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
private lemma ue:∀ t:Ix,dot 4 (W (Sum.inr 2)) (KT 2 3 apf aoc t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
private lemma uf:∀ t:Ix,dot 4 (W (Sum.inr 3)) (KT 2 3 apf aoc t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wd];decide+kernel
 ·erw[we];decide+kernel
 ·erw[wf];decide+kernel
 ·erw[wg];decide+kernel
 ·erw[wh];decide+kernel
 ·erw[wa];decide+kernel
 ·erw[wb];decide+kernel
lemma dHJ(η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η aoc) (linear η apf) p)
  (a:S.e.natDegree=0)(b:p.natDegree<=1):Pb S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η apf aoc 2 3 7 6 4 11 f a oT
  oT oT oT oQ W
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact uC
 ·exact uD
 ·exact uE
 ·exact uF
 ·exact uG
 ·exact ue
 ·exact uf
end
section
local notation "Ix" => Fin 2 ⊕ Fin 4
private def wI:Ix->List BF64:=
 Sum.elim
  ![[iU 4096746891608475880,iU 14191161347443337604,iU 15609622953482981690,iU 17496553789548032574,iU 4901484584434910380,iU 12019196329003482928],
   [iU 12588081969168169742,iU 11592016686003305058,iU 18353544735566157551,iU 12191967922667477473,iU 7258843492509341554,iU 1718534029507946253]]
  ![[iU 10240899775670423880,iU 10289433409294936375,iU 3685156797407901209,iU 3287830029934278142,iU 9872161973369041434,iU 12619557809419540773],
   [iU 17966897247241517899,iU 6711164256715586742,iU 410757228127710348,iU 289738635712998439,iU 11179158481735598432,iU 15915565753810499349],
   [iU 3171682067526555329,iU 1512813940846704807,iU 4391967044499106710,iU 10455767589780219305,iU 10609348344630112648,iU 17451643660841973427],
   [iU 13830782922699885487,iU 123449203630748436,iU 11129597867647376950,iU 3950038821647654266,iU 4096064379338784006,iU 12277607681207213850]]
private lemma wJ(i:Ix):∀ t:Ix,dot 5 (wI i) (KT 1 3 apf aoc t)=
  if i=t then 1 else 0:=by
 rintro(t|t)<;>rcases i with (i|i)<;>fin_cases i<;>fin_cases t<;>decide+kernel
lemma ga8(η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η aoc) (linear η apf) p)
  (a:S.e.natDegree=0)(c:p.natDegree<=2):Pb S 256:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 have b:p.coeff 3=0:=coeff_eq_zero_of_natDegree_lt oT
 apply wH η apf aoc 1 3 8 5 5 11 f a oT b
  oT oT oT oQ wI
 ·rintro(i|i)<;>fin_cases i<;>decide
 exact wJ
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def wr:Ix->List BF64:=
 Sum.elim ![[iU 15590375440546575243,iU 11061079570339879819,iU 17575463203400170066,iU 17989347811752876483,iU 1240116146800813610],[iU 18302411843839123562,iU 13457851698627948697,iU 2528664626344610688,iU 14627511806769980494,iU 11443505476673280392],[iU 603471950393575008,iU 2626520322407540352,iU 8819308331572773124,iU 5407446235289193967,iU 18127624859897612330]]
  ![[iU 15724689927439780153,iU 14240732063397884009,iU 10710617965278899231,iU 2596131722014713853,iU 14406353799947806833],[iU 12336734879877133490,iU 9414584303319772373,iU 13235702954534963763,iU 10622096393688228795,iU 8286282506027453661]]
private def w2:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983]
private lemma wx:KT 2 1 Qm Os (Sum.inl 0)=w2:=by decide+kernel
private def w3:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592]
private lemma wy:KT 2 1 Qm Os (Sum.inl 1)=w3:=by decide+kernel
private def w4:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235]
private lemma wz:KT 2 1 Qm Os (Sum.inl 2)=w4:=by decide+kernel
private def w5:List BF64:=[iU 7749400760350612682,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,iU 1]
private lemma wA:KT 2 1 Qm Os (Sum.inr 0)=w5:=by decide+kernel
private def wT:List BF64:=[0,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]
private lemma wB:KT 2 1 Qm Os (Sum.inr 1)=wT:=by decide+kernel
private lemma um:∀ t:Ix,dot 4 (wr (Sum.inl 0)) (KT 2 1 Qm Os t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wx];decide+kernel
 ·erw[wy];decide+kernel
 ·erw[wz];decide+kernel
 ·erw[wA];decide+kernel
 ·erw[wB];decide+kernel
private lemma un:∀ t:Ix,dot 4 (wr (Sum.inl 1)) (KT 2 1 Qm Os t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wx];decide+kernel
 ·erw[wy];decide+kernel
 ·erw[wz];decide+kernel
 ·erw[wA];decide+kernel
 ·erw[wB];decide+kernel
private lemma uo:∀ t:Ix,dot 4 (wr (Sum.inl 2)) (KT 2 1 Qm Os t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wx];decide+kernel
 ·erw[wy];decide+kernel
 ·erw[wz];decide+kernel
 ·erw[wA];decide+kernel
 ·erw[wB];decide+kernel
private lemma up:∀ t:Ix,dot 4 (wr (Sum.inr 0)) (KT 2 1 Qm Os t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wx];decide+kernel
 ·erw[wy];decide+kernel
 ·erw[wz];decide+kernel
 ·erw[wA];decide+kernel
 ·erw[wB];decide+kernel
private lemma uq:∀ t:Ix,dot 4 (wr (Sum.inr 1)) (KT 2 1 Qm Os t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wx];decide+kernel
 ·erw[wy];decide+kernel
 ·erw[wz];decide+kernel
 ·erw[wA];decide+kernel
 ·erw[wB];decide+kernel
lemma dHH(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (b:S.e.natDegree=0)(c:p.natDegree<=4)(a:p.coeff 3=0):Pb S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply wH η Qm Os 2 1 9 4 4 9 f b oT a
  oT oT oT oQ wr
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact um
 ·exact un
 ·exact uo
 ·exact up
 ·exact uq
end
section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def ws:Ix->List BF64:=
 Sum.elim ![[iU 6741475072710400891,iU 6379702957646824369,iU 3863032472426293048,iU 10562131234785902000,iU 2181887752068265593],[iU 15497744725710168672,iU 3055202196532373323,iU 12404434938294271633,iU 5532522105772100486,iU 6467759711728816480]]
  ![[iU 8759400471763468242,iU 8585996117361368089,iU 13502110880563641726,iU 15229772067307480630,iU 8131901448386285535],[iU 2350579836698423605,iU 18314770616819693041,iU 10135464428979990224,iU 5934986745384209439,iU 15741094969616798179],[iU 12654912737578656086,iU 2912180985770040540,iU 12180004776551316793,iU 10953331125746963262,iU 16976893271125668237]]
private def w6:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149]
private lemma wC:KT 1 2 aeN aeK (Sum.inl 0)=w6:=by decide+kernel
private def w7:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846]
private lemma wD:KT 1 2 aeN aeK (Sum.inl 1)=w7:=by decide+kernel
private def w8:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
private lemma wE:KT 1 2 aeN aeK (Sum.inr 0)=w8:=by decide+kernel
private def w9:List BF64:=[0,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private lemma wF:KT 1 2 aeN aeK (Sum.inr 1)=w9:=by decide+kernel
private def ua:List BF64:=[0,0,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,1]
private lemma wG:KT 1 2 aeN aeK (Sum.inr 2)=ua:=by decide+kernel
private lemma ux:∀ t:Ix,dot 5 (ws (Sum.inl 0)) (KT 1 2 aeN aeK t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wC];decide+kernel
 ·erw[wD];decide+kernel
 ·erw[wE];decide+kernel
 ·erw[wF];decide+kernel
 ·erw[wG];decide+kernel
private lemma uy:∀ t:Ix,dot 5 (ws (Sum.inl 1)) (KT 1 2 aeN aeK t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wC];decide+kernel
 ·erw[wD];decide+kernel
 ·erw[wE];decide+kernel
 ·erw[wF];decide+kernel
 ·erw[wG];decide+kernel
private lemma uz:∀ t:Ix,dot 5 (ws (Sum.inr 0)) (KT 1 2 aeN aeK t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wC];decide+kernel
 ·erw[wD];decide+kernel
 ·erw[wE];decide+kernel
 ·erw[wF];decide+kernel
 ·erw[wG];decide+kernel
private lemma uA:∀ t:Ix,dot 5 (ws (Sum.inr 1)) (KT 1 2 aeN aeK t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wC];decide+kernel
 ·erw[wD];decide+kernel
 ·erw[wE];decide+kernel
 ·erw[wF];decide+kernel
 ·erw[wG];decide+kernel
private lemma uB:∀ t:Ix,dot 5 (ws (Sum.inr 2)) (KT 1 2 aeN aeK t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[wC];decide+kernel
 ·erw[wD];decide+kernel
 ·erw[wE];decide+kernel
 ·erw[wF];decide+kernel
 ·erw[wG];decide+kernel
lemma jbw(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (b:S.e.natDegree=0)(c:p.natDegree<=4)(a:p.coeff 3=0):Pb S 512:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply wH η aeN aeK 1 2 9 4 5 10 f b oT a
  oT oT oT oQ ws
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact ux
 ·exact uy
 ·exact uz
 ·exact uA
 ·exact uB
