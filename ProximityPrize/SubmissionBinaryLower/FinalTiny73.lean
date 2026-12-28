import ProximityPrize.SubmissionBinaryLower.BinPack36
import ProximityPrize.SubmissionBinaryLower.BinPack37
set_option linter.all false
set_option Elab.async false
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
def m012:Table:=[(0,0,elt 8243779331701470412),(1,0,elt 9485183980018112503),(2,0,elt 8087737635970171344),(3,0,elt 16524943451593506157),(4,0,elt 18010029483068467091),(5,0,elt 4823280504242225694),(6,0,elt 8526691513719547530),(7,0,elt 2472288488933701593)]
private def wm012:Table:=[(0,0,elt 4901515282416461405),(1,0,elt 18413158859598076879),(2,0,elt 4764968729785945703)]
private def pm012:Table:=[(0,0,elt 274864232817262277),(1,0,elt 3686271165429561665),(2,0,elt 3837447685427958791),(3,0,elt 9204507287632225748),(4,0,elt 8144981735450510392),(5,0,elt 14407849844599599645),(6,0,elt 957604520440087568),(7,0,elt 18356059056401093483),(8,0,elt 1253199794087276746),(9,0,elt 6123645484745655141)]
private theorem eqm012: times wm012 m012 = pm012:=by decide +kernel
def m123r:Table:=[(0,0,elt 11147444351197553919),(1,0,elt 4572437147002123412),(2,0,elt 15092149926280332727),(3,0,elt 16770676172221709689),(4,0,elt 5321484776955646645),(5,0,elt 8940977802105622307),(6,0,elt 10537992095981344438),(7,0,elt 6003361633651910123)]
private def wm123r:Table:=[(0,0,elt 11517861267672629486),(1,0,elt 8164696489436627774),(2,0,elt 10020088650716932769)]
private def pm123r:Table:=[(0,0,elt 12539992352847617577),(1,0,elt 13247970397246955249),(2,0,elt 8167839742844407753),(3,0,elt 10377400545403506002),(4,0,elt 15935189973284785368),(5,0,elt 596456869992351176),(6,0,elt 2290080871766159048),(7,0,elt 12572211714937899460),(8,0,elt 17817784460793637281),(9,0,elt 5000675850424470556)]
private theorem uCAd: times wm123r m123r = pm123r:=by decide +kernel
def m234rr:Table:=[(0,0,elt 5869553188546842463),(1,0,elt 18210341048597146690),(2,0,elt 14739127085519135723),(3,0,elt 13775896326346046633),(4,0,elt 14925332064225925398),(5,0,elt 8541683780977249762),(6,0,elt 13205277598887575272),(7,0,elt 1340673764739936235)]
private def uD1s:Table:=[(0,0,elt 4736329569924166989),(1,0,elt 11668234345040114011),(2,0,elt 1171729450708200050)]
private def uBBB:Table:=[(0,0,elt 7706145865012410692),(1,0,elt 6150039705521582527),(2,0,elt 6726607997412929276),(3,0,elt 10780390259495906539),(4,0,elt 5390396891633031501),(5,0,elt 15767863892403535024),(6,0,elt 7075544973899102656),(7,0,elt 17869366502856457106),(8,0,elt 16582603484776257899),(9,0,elt 1269583190018510713)]
private theorem uCAe: times uD1s m234rr = uBBB:=by decide +kernel
def uAiM:Table:=[(0,0,elt 16282812839853763604),(1,0,elt 2561128277019546555),(2,0,elt 14518255063898428679),(3,0,elt 15954894388078451450),(4,0,elt 741003013338060989),(5,0,elt 10622439221604666365),(6,0,elt 7976560102549782721),(7,0,elt 15445059563450674952)]
private def uD1u:Table:=[(0,0,elt 6848450455142405443)]
private def uBBD:Table:=[(0,0,elt 14350220892678150569),(1,0,elt 15108220492333667855),(2,0,elt 1819756596457272626),(3,0,elt 8801361464481612909),(4,0,elt 16637258065082257837),(5,0,elt 1542282688551013221),(6,0,elt 8120969783364834072),(7,0,elt 12049411229601767741)]
private theorem uCAi: times uD1u uAiM = uBBD:=by decide +kernel
private theorem eqsum: (join uBBD (join uBBB (join pm123r (join pm012 [])))) = [(0,0,1)]:=by decide +kernel
theorem uAd6 (hm012:atPoint η x y m012=0)
 (hm123r:atPoint η x y m123r=0)
 (hm234rr:atPoint η x y m234rr=0)
 (hm345rrr:atPoint η x y uAiM=0)
 : False:=by
 have t:=congrArg (atPoint η x y) eqsum
 rw[join_eq,←uCAi,times_eq,hm345rrr,mul_zero,zero_add,join_eq,←uCAe,times_eq,hm234rr,mul_zero,zero_add,join_eq,←uCAd,times_eq,hm123r,mul_zero,zero_add,join_eq,←eqm012,times_eq,hm012,mul_zero,zero_add,atPoint,atPoint,atPoint,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t
 exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)

structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F) (p:Row):Prop:=
 atPoint η x y p.a*d+atPoint η x y p.b*e+atPoint η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private theorem vanish (a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0) (q:d*u+e*v+f*w=0) (r:g*u+h*v+i*w=0)
 (nz:¬(u=0 ∧ v=0 ∧ w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra bad
 apply nz
 refine ⟨(mul_eq_zero.mp ?_).resolve_left bad,(mul_eq_zero.mp ?_).resolve_left bad,
  (mul_eq_zero.mp ?_).resolve_left bad⟩
 ·linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 ·linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 ·linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
theorem needed {u v w:F} (bad:¬(u=0 ∧ v=0 ∧ w=0))
 {p q r:Row} (hp:cond η x y u v w p) (hq:cond η x y u v w q) (hr:cond η x y u v w r) :
 atPoint η x y (minor p q r)=0:=by
 simp only[minor,join_eq,times_eq]
 exact vanish _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr bad
def row0:Row:=⟨[(0,0,elt 4800830744747395550),(1,0,elt 5284873151058028868)],
 [(0,0,elt 17791334446332098663),(1,0,elt 9661241923344332626)],
 [(0,0,elt 17519912406079907498),(1,0,elt 3111936117581452816)]⟩
def row1:Row:=⟨[(0,0,elt 10614108507646113532),(2,0,elt 4525450624038210117)],
 [(0,0,elt 257664181066501583),(2,0,elt 11295569835831173907)],
 [(0,0,elt 12353974386161777738),(2,0,elt 16286818541440127772)]⟩
def row2:Row:=⟨[(0,0,elt 13581380411741142073),(4,0,elt 3075520479859117194)],
 [(0,0,elt 12713593476838091707),(4,0,elt 9116415853257201863)],
 [(0,0,elt 10466590573335080916),(4,0,elt 4826219093100286082)]⟩
def row3:Row:=⟨[(0,0,elt 3473336957705789380),(8,0,elt 17722049729336737113)],
 [(0,0,elt 4116110844096889555),(8,0,elt 4149211038770109193)],
 [(0,0,elt 16275509821378468936),(8,0,elt 4679455265279132497)]⟩
def row4:Row:=⟨[(0,0,elt 7998894775474008379),(16,0,elt 9152781441111352397)],
 [(0,0,elt 17557531421723745544),(16,0,elt 5843246549007903139)],
 [(0,0,elt 16799278633626733949),(16,0,elt 5183357211619902678)]⟩
def row5:Row:=⟨[(32,0,elt 15160021135821277531)],
 [(32,0,elt 861329631678935818)],
 [(0,0,1),(32,0,elt 13094298359622854814)]⟩
private theorem okm012:minor row0 row1 row2=m012:=by decide +kernel
private theorem uCcM:minor row1 row2 row3=(twice m123r):=by decide +kernel
private theorem uCcN:minor row2 row3 row4=(twice (twice m234rr)):=by decide +kernel
private theorem uCcR:minor row3 row4 row5=(twice (twice (twice uAiM))):=by decide +kernel
theorem onlyZero (u v w:F)
 (h0:cond η x y u v w row0)
 (h1:cond η x y u v w row1)
 (h2:cond η x y u v w row2)
 (h3:cond η x y u v w row3)
 (h4:cond η x y u v w row4)
 (h5:cond η x y u v w row5)
 : u=0 ∧ v=0 ∧ w=0:=by
 by_contra nz
 apply uAd6 η x y
 ·have t:=needed η x y nz h0 h1 h2
  rw[okm012] at t
  exact t
 ·have t:=needed η x y nz h1 h2 h3
  rw[uCcM,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h4
  rw[uCcN,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[uCcR,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
variable (q:F[X]) (dq:q.natDegree≤1) (v:I → F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private theorem uAB8: v (Sum.inl 0)=v (Sum.inr 0)*η (elt 5284873151058028868) + v (Sum.inr 1)*η (elt 9661241923344332626) + v (Sum.inr 2)*η (elt 3111936117581452816):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbG,uAbH,uAbI,uAbJ,uAbK,uAbL,uAbM,uAbN,uBgu] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uAB9: v (Sum.inl 1)=v (Sum.inr 0)*η (elt 4525450624038210117) + v (Sum.inr 1)*η (elt 11295569835831173907) + v (Sum.inr 2)*η (elt 16286818541440127772):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbW,uAbX,uAbY,uAbZ,uAba,uAbb,uAbc,uAbd,uBg5] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACA: v (Sum.inl 2)=v (Sum.inr 0)*η (elt 3075520479859117194) + v (Sum.inr 1)*η (elt 9116415853257201863) + v (Sum.inr 2)*η (elt 4826219093100286082):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbe,uAbf,uAbg,uAbh,uAbi,uAbj,uAbk,uAbl,uBg6] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACB: v (Sum.inl 3)=v (Sum.inr 0)*η (elt 17722049729336737113) + v (Sum.inr 1)*η (elt 4149211038770109193) + v (Sum.inr 2)*η (elt 4679455265279132497):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbm,uAbn,uAbo,uAbp,uAbq,uAbr,uAbs,uAbt,uBg7] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uACC: v (Sum.inl 4)=v (Sum.inr 0)*η (elt 9152781441111352397) + v (Sum.inr 1)*η (elt 5843246549007903139) + v (Sum.inr 2)*η (elt 5183357211619902678):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbu,uAbv,uAbw,uAbx,uAby,uAbz,uAb0,uAb1,uBg8] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem uBN2: v (Sum.inl 5)=v (Sum.inr 0)*η (elt 15160021135821277531) + v (Sum.inr 1)*η (elt 861329631678935818) + v (Sum.inr 2)*η (elt 13094298359622854814):=by
 have h:=base η q dq v hz d5 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAb2,uAb3,uAb4,uAb5,uAb6,uAb7,uAb8,uAb9,uBg9] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private theorem check0: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row0:=by
 have h:=late η q dq v hz d6 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcA,uAcB,uAcC,uAcD,uAcE,uAcF,uAcG,uAcH,uBhA] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 0=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB8 η q dq v hz] at h
 simp only[cond,row0,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check1: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row1:=by
 have h:=late η q dq v hz d7 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcI,uAcJ,uAcK,uAcL,uAcM,uAcN,uAcO,uAcP,uBhB] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 1=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uAB9 η q dq v hz] at h
 simp only[cond,row1,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check2: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row2:=by
 have h:=late η q dq v hz d8 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcQ,uAcR,uAcS,uAcT,uAcU,uAcV,uAcW,uAcX,uBhC] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 2=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACA η q dq v hz] at h
 simp only[cond,row2,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check3: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row3:=by
 have h:=late η q dq v hz d9 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAcY,uAcZ,uAca,uAcb,uAcc,uAcd,uAce,uAcf,uBhD] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 3=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACB η q dq v hz] at h
 simp only[cond,row3,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check4: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row4:=by
 have h:=late η q dq v hz d10 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uAbO,uAbP,uAbQ,uAbR,uAbS,uAbT,uAbU,uAbV,uBgv] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 4=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uACC η q dq v hz] at h
 simp only[cond,row4,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
private theorem check5: cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) row5:=by
 have h:=late η q dq v hz d11 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_six,Fin.sum_univ_three,uBgw,uBgx,uBgy,uBgz,uBg0,uBg1,uBg2,uBg3,uBg4] at h
 have e0:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e1:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e2:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e3:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e4:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=0:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 have e5:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 5) 5=(q.coeff 1^(2^9))^32:=by simp [offset,err,Fin.val_zero,Fin.val_one,coeff_eq_zero_of_natDegree_lt (show q.natDegree<2 by omega)]
 simp only[e0,e1,e2,e3,e4,e5,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[uBN2 η q dq v hz] at h
 simp only[cond,row5,atPoint,pow_zero,map_one,mul_one,add_zero]
 convert h using 1 <;> ring
theorem independent (ne:v≠0):False:=by
 have g:=onlyZero η _ _ _ _ _
  (check0 η q dq v hz)
  (check1 η q dq v hz)
  (check2 η q dq v hz)
  (check3 η q dq v hz)
  (check4 η q dq v hz)
  (check5 η q dq v hz)
 apply ne
 funext j
 obtain ⟨g0,g1,g2⟩:=g
 rcases j with j|j
 ·fin_cases j
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB8 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uAB9 η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACA η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACB η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uACC η q dq v hz
  ·simpa only[g0,g1,g2,zero_mul,zero_add,Pi.zero_apply] using! uBN2 η q dq v hz
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
theorem uDCU {S:Source F} {p:F[X]}
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 64:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have top1:2^5*S.U.natDegree≤2^(6+8):=by omega
 have top2:2^2*S.J.natDegree≤2^(6+8):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η low7+q^(2^9)
 let v:=linear η high7+q
 apply sparse_cut S (orbit 5 2 u v) 6 8
 ·rintro (i|i)
  ·exact ((ueW η low7).add ((u1C ((dq.trans dp).trans (by decide : (1:ℕ)≤2))).twist 9)).twist _
  ·exact ((ueW η high7).add (u1C ((dq.trans dp).trans (by decide : (1:ℕ)≤2)))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ 5 by omega))).trans top1
  ·change (v^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ 2 by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·intro v ne hz
  exact independent η q (dq.trans dp) v hz ne
 ·simp
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end
end
