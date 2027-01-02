import ProximityPrize.SubmissionBinaryLower.PolyJoint73
import ProximityPrize.SubmissionBinaryLower.ConstTiny73
set_option Elab.async false
set_option linter.all false
section _Merged_CombTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.uzx
open Fq Polynomial ProximityPrize.SubmissionBinaryLower.DE.utT
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
def coJ:Table:=[(0,0,iU 8243779331701470412),(1,0,iU 9485183980018112503),(2,0,iU 8087737635970171344),(3,0,iU 16524943451593506157),(4,0,iU 18010029483068467091),(5,0,iU 4823280504242225694),(6,0,iU 8526691513719547530),(7,0,iU 2472288488933701593)]
private def eOY:Table:=[(0,0,iU 4901515282416461405),(1,0,iU 18413158859598076879),(2,0,iU 4764968729785945703)]
private def c0I:Table:=[(0,0,iU 274864232817262277),(1,0,iU 3686271165429561665),(2,0,iU 3837447685427958791),(3,0,iU 9204507287632225748),(4,0,iU 8144981735450510392),(5,0,iU 14407849844599599645),(6,0,iU 957604520440087568),(7,0,iU 18356059056401093483),(8,0,iU 1253199794087276746),(9,0,iU 6123645484745655141)]
private lemma eBy:times eOY coJ=c0I:=by decide+kernel
def eLp:Table:=[(0,0,iU 11147444351197553919),(1,0,iU 4572437147002123412),(2,0,iU 15092149926280332727),(3,0,iU 16770676172221709689),(4,0,iU 5321484776955646645),(5,0,iU 8940977802105622307),(6,0,iU 10537992095981344438),(7,0,iU 6003361633651910123)]
private def jej:Table:=[(0,0,iU 11517861267672629486),(1,0,iU 8164696489436627774),(2,0,iU 10020088650716932769)]
private def gaJ:Table:=[(0,0,iU 12539992352847617577),(1,0,iU 13247970397246955249),(2,0,iU 8167839742844407753),(3,0,iU 10377400545403506002),(4,0,iU 15935189973284785368),(5,0,iU 596456869992351176),(6,0,iU 2290080871766159048),(7,0,iU 12572211714937899460),(8,0,iU 17817784460793637281),(9,0,iU 5000675850424470556)]
private lemma lMu:times jej eLp=gaJ:=by decide+kernel
def eCa:Table:=[(0,0,iU 5869553188546842463),(1,0,iU 18210341048597146690),(2,0,iU 14739127085519135723),(3,0,iU 13775896326346046633),(4,0,iU 14925332064225925398),(5,0,iU 8541683780977249762),(6,0,iU 13205277598887575272),(7,0,iU 1340673764739936235)]
private def mfZ:Table:=[(0,0,iU 4736329569924166989),(1,0,iU 11668234345040114011),(2,0,iU 1171729450708200050)]
private def hOL:Table:=[(0,0,iU 7706145865012410692),(1,0,iU 6150039705521582527),(2,0,iU 6726607997412929276),(3,0,iU 10780390259495906539),(4,0,iU 5390396891633031501),(5,0,iU 15767863892403535024),(6,0,iU 7075544973899102656),(7,0,iU 17869366502856457106),(8,0,iU 16582603484776257899),(9,0,iU 1269583190018510713)]
private lemma lMv:times mfZ eCa=hOL:=by decide+kernel
def ftR:Table:=[(0,0,iU 16282812839853763604),(1,0,iU 2561128277019546555),(2,0,iU 14518255063898428679),(3,0,iU 15954894388078451450),(4,0,iU 741003013338060989),(5,0,iU 10622439221604666365),(6,0,iU 7976560102549782721),(7,0,iU 15445059563450674952)]
private def mf1:Table:=[(0,0,iU 6848450455142405443)]
private def hON:Table:=[(0,0,iU 14350220892678150569),(1,0,iU 15108220492333667855),(2,0,iU 1819756596457272626),(3,0,iU 8801361464481612909),(4,0,iU 16637258065082257837),(5,0,iU 1542282688551013221),(6,0,iU 8120969783364834072),(7,0,iU 12049411229601767741)]
private lemma lMz:times mf1 ftR=hON:=by decide+kernel
private lemma eKF:(join hON (join hOL (join gaJ (join c0I []))))=[(0,0,1)]:=by decide+kernel
lemma fpW(d:amk η x y coJ=0)
 (c:amk η x y eLp=0)
 (b:amk η x y eCa=0)
 (a:amk η x y ftR=0)
 :False:=by
 have t:=congrArg (amk η x y) eKF
 rw[join_eq,<-lMz,bsP,a,mul_zero,zero_add,join_eq,<-lMv,bsP,b,mul_zero,zero_add,join_eq,<-lMu,bsP,c,mul_zero,zero_add,join_eq,<-eBy,bsP,d,mul_zero,zero_add,amk,amk,amk,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t
 exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.DE.uzx
end _Merged_CombTiny73
section _Merged_MinorTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.uzx
open Fq Polynomial ProximityPrize.SubmissionBinaryLower.DE.utT
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
structure Row where
 a:Table
 b:Table
 c:Table
def cond(d e f:F)(p:Row):Prop:=
 amk η x y p.a*d+amk η x y p.b*e+amk η x y p.c*f=0
def minor(p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private lemma vanish(a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0)(q:d*u+e*v+f*w=0)(r:g*u+h*v+i*w=0)
 (k:¬(u=0/\v=0/\w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra j
 apply k
 refine⟨(mul_eq_zero.mp ?_).resolve_left j,(mul_eq_zero.mp ?_).resolve_left j,
  (mul_eq_zero.mp ?_).resolve_left j⟩
 ·linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 ·linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 ·linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
lemma btI{u v w:F}(a:¬(u=0/\v=0/\w=0))
 {p q r:Row}(b:cond η x y u v w p)(c:cond η x y u v w q)(d:cond η x y u v w r):
 amk η x y (minor p q r)=0:=by
 simp only[minor,join_eq,bsP]
 exact vanish _ _ _ _ _ _ _ _ _ _ _ _ b c d a
def aWn:Row:=⟨[(0,0,iU 4800830744747395550),(1,0,iU 5284873151058028868)],
 [(0,0,iU 17791334446332098663),(1,0,iU 9661241923344332626)],
 [(0,0,iU 17519912406079907498),(1,0,iU 3111936117581452816)]⟩
def aFW:Row:=⟨[(0,0,iU 10614108507646113532),(2,0,iU 4525450624038210117)],
 [(0,0,iU 257664181066501583),(2,0,iU 11295569835831173907)],
 [(0,0,iU 12353974386161777738),(2,0,iU 16286818541440127772)]⟩
def aML:Row:=⟨[(0,0,iU 13581380411741142073),(4,0,iU 3075520479859117194)],
 [(0,0,iU 12713593476838091707),(4,0,iU 9116415853257201863)],
 [(0,0,iU 10466590573335080916),(4,0,iU 4826219093100286082)]⟩
def aFX:Row:=⟨[(0,0,iU 3473336957705789380),(8,0,iU 17722049729336737113)],
 [(0,0,iU 4116110844096889555),(8,0,iU 4149211038770109193)],
 [(0,0,iU 16275509821378468936),(8,0,iU 4679455265279132497)]⟩
def aJz:Row:=⟨[(0,0,iU 7998894775474008379),(16,0,iU 9152781441111352397)],
 [(0,0,iU 17557531421723745544),(16,0,iU 5843246549007903139)],
 [(0,0,iU 16799278633626733949),(16,0,iU 5183357211619902678)]⟩
def aCo:Row:=⟨[(32,0,iU 15160021135821277531)],
 [(32,0,iU 861329631678935818)],
 [(0,0,1),(32,0,iU 13094298359622854814)]⟩
private lemma eCj:minor aWn aFW aML=coJ:=by decide+kernel
private lemma l7p:minor aFW aML aFX=(bow eLp):=by decide+kernel
private lemma l7q:minor aML aFX aJz=(bow (bow eCa)):=by decide+kernel
private lemma l7u:minor aFX aJz aCo=(bow (bow (bow ftR))):=by decide+kernel
lemma esx(u v w:F)
 (h0:cond η x y u v w aWn)
 (h1:cond η x y u v w aFW)
 (h2:cond η x y u v w aML)
 (h3:cond η x y u v w aFX)
 (h4:cond η x y u v w aJz)
 (h5:cond η x y u v w aCo)
 :u=0/\v=0/\w=0:=by
 by_contra a
 apply fpW η x y
 ·have t:=btI η x y a h0 h1 h2
  rw[eCj] at t
  exact t
 ·have t:=btI η x y a h1 h2 h3
  rw[l7p,bGy,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=btI η x y a h2 h3 h4
  rw[l7q,bGy,pow_eq_zero_iff (by decide),bGy,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=btI η x y a h3 h4 h5
  rw[l7u,bGy,pow_eq_zero_iff (by decide),bGy,pow_eq_zero_iff (by decide),bGy,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.DE.uzx
end _Merged_MinorTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.uzx
open Fq Polynomial ProximityPrize.SubmissionBinaryLower.DE.utT
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
variable (q:F[X])(dq:q.natDegree<=1)(v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private lemma cLC:v (Sum.inl 0)=v (Sum.inr 0)*η (iU 5284873151058028868)+v (Sum.inr 1)*η (iU 9661241923344332626)+v (Sum.inr 2)*η (iU 3111936117581452816):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,foc,fod,foe,fof,fog,foh,foi,foj,lrm] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cLD:v (Sum.inl 1)=v (Sum.inr 0)*η (iU 4525450624038210117)+v (Sum.inr 1)*η (iU 11295569835831173907)+v (Sum.inr 2)*η (iU 16286818541440127772):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fot,fov,fow,fox,foy,foz,foA,foB,lqG] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cMe:v (Sum.inl 2)=v (Sum.inr 0)*η (iU 3075520479859117194)+v (Sum.inr 1)*η (iU 9116415853257201863)+v (Sum.inr 2)*η (iU 4826219093100286082):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,foC,foD,foE,foF,foG,foH,foI,foJ,lqH] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cMf:v (Sum.inl 3)=v (Sum.inr 0)*η (iU 17722049729336737113)+v (Sum.inr 1)*η (iU 4149211038770109193)+v (Sum.inr 2)*η (iU 4679455265279132497):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,foK,foL,foM,foN,foO,foP,foQ,foR,lqI] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cMg:v (Sum.inl 4)=v (Sum.inr 0)*η (iU 9152781441111352397)+v (Sum.inr 1)*η (iU 5843246549007903139)+v (Sum.inr 2)*η (iU 5183357211619902678):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,foS,foT,foU,foV,foW,foX,fnZ,fn0,lqJ] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma hSz:v (Sum.inl 5)=v (Sum.inr 0)*η (iU 15160021135821277531)+v (Sum.inr 1)*η (iU 861329631678935818)+v (Sum.inr 2)*η (iU 13094298359622854814):=by
 have h:=base η q dq v hz d5 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fn1,fn2,fn3,fn4,fn5,fn6,fn7,fn8,lqK] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma eA5:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aWn:=by
 have h:=a4F η q dq v hz d6 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fo6,fo7,fo8,fo9,fpa,fpb,fpc,fpd,lry] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cLC η q dq v hz] at h
 simp only[cond,aWn,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA6:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aFW:=by
 have h:=a4F η q dq v hz d7 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fpe,fpf,fpg,fph,fpi,fpj,fpk,fpl,lrz] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cLD η q dq v hz] at h
 simp only[cond,aFW,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma aW7:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aML:=by
 have h:=a4F η q dq v hz d8 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fpm,fpn,fpo,fpp,fpq,fpr,fps,fpt,lrA] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cMe η q dq v hz] at h
 simp only[cond,aML,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA7:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aFX:=by
 have h:=a4F η q dq v hz d9 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fpv,fpw,fpx,fpy,fpz,fpA,fpB,fpC,lrB] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cMf η q dq v hz] at h
 simp only[cond,aFX,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA8:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aJz:=by
 have h:=a4F η q dq v hz d10 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,fok,fol,fom,fon,foo,fop,foq,fos,lrn] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cMg η q dq v hz] at h
 simp only[cond,aJz,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA9:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aCo:=by
 have h:=a4F η q dq v hz d11 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,lro,lrp,lrq,lrr,lqB,lqC,lqD,lqE,lqF] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have f:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 5=(q.coeff 1^(2^9))^32:=by simp[offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[a,b,c,d,e,f,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[hSz η q dq v hz] at h
 simp only[cond,aCo,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
lemma independent(a:v≠0):False:=by
 have g:=esx η _ _ _ _ _
  (eA5 η q dq v hz)
  (eA6 η q dq v hz)
  (aW7 η q dq v hz)
  (eA7 η q dq v hz)
  (eA8 η q dq v hz)
  (eA9 η q dq v hz)
 apply a
 funext j
 obtain⟨g0,g1,g2⟩:=g
 rcases j with j|j
 ·fin_cases j
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! cLC η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! cLD η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! cMe η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! cMf η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! cMg η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! hSz η q dq v hz
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
lemma mit{S:Source F}{p:F[X]}
 (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
 (g:S.e.natDegree=0)(c:p.natDegree<=1):Pb S 64:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have a:2^5*S.U.natDegree<=2^(6+8):=by omega
 have b:2^2*S.J.natDegree<=2^(6+8):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain⟨q,dq,dv,du,zv,zu⟩:=normalize f g
 let u:=linear η Qm+q^(2^9)
 let v:=linear η Os+q
 apply cQh S (orbit 5 2 u v) 6 8
 ·rintro(i|i)
  ·exact((ueW η Qm).add ((u1C ((dq.trans c).trans (by decide:(1:ℕ)<=2))).ad4 9)).ad4 _
  ·exact((ueW η Os).add (u1C ((dq.trans c).trans (by decide:(1:ℕ)<=2)))).ad4 _
 ·rintro(i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=5 by omega))).trans a
  ·change (v^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=2 by omega))).trans b
 ·rintro(i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·intro v j h
  exact independent η q (dq.trans c) v h j
 ·simp
