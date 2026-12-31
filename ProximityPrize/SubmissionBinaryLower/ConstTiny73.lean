import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
section _Merged_SlotTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
abbrev I:=Fin 6 ⊕ Fin 3
noncomputable def orb (q:F[X]):I->F[X]:=
 orbit 5 2 (linear η low7+q^(2^9)) (linear η high7+q)
def err(i j:ℕ):F:=
 (if i=j then x^(2^j) else 0)+(if i=j+1 then y^(2^j) else 0)
theorem extract(q:F[X])(dq:q.natDegree<=2)(i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i)) =
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[<-pow_mul,<-pow_add]
 have co (n:ℕ):(q^(2^(9+j))).coeff (n*2^(9+j))=q.coeff n^(2^(9+j)):=by
  rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using co 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,<-Nat.add_assoc,pow_succ',co 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra ne
  obtain⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact(by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have lt:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero nz)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have le:q.natDegree*2^(9+j)<=2*2^(9+j):=Nat.mul_le_mul_right _ dq
  rw[<-pow_succ'] at le
  rw[Nat.mul_comm]
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
theorem quiet(q:F[X])(dq:q.natDegree<=1)(j:Fin 3)(k:ℕ)(le:3<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) le
 have:=Nat.mul_le_mul a dq
 omega
theorem base(q:F[X])(dq:q.natDegree<=1)(v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64)(len:w.length=6):
 ∑ j,v j*η (dot 3 w (labels 5 2 low7 high7 j))=0:=by
 have h:=congrArg (readVec η 3 w) hz
 rw[read_zero,read_sum] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[read_scale,<-ui0]
 congr 1
 apply read_agree
 intro k lo hi
 symm
 rcases j with j|j
 ·rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra ne
  rw[<-pow_mul,Nat.mul_comm,pow_mul] at ne
  obtain⟨r,hr,_⟩:=uiL _ _ _ ne
  have nz:r≠0:=by intro hz;rw[hz,zero_mul] at hr;exact(by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero nz)
  have low:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,labels,<-ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q dq j k lo,add_zero]
def offset:I->ℕ->F
 | .inl j,k=>err x y k j.val
 | .inr _,_=>0
def fixTerm(k:ℕ)(w:List BF64)(j:I):BF64 :=
 dot 3 w (labels 5 2 low7 high7 j)+atIndex (labels 5 2 low7 high7 j) (9+k)
theorem late(q:F[X])(dq:q.natDegree<=1)(v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64)(len:w.length=6)(k:ℕ):
 ∑ j,v j*(η (fixTerm k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X]=>p.coeff (2^(9+k))) hz
 rw[coeff_zero,finsetSum_coeff] at h
 have h0:=base η q dq v hz w len
 have h1:=congrArg₂ (·+·) h0 h
 rw[zero_add,<-Finset.sum_add_distrib] at h1
 refine Eq.trans (Finset.sum_congr rfl ?_) h1
 intro j _
 rw[coeff_C_mul,<-mul_add,fixTerm,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q (show q.natDegree<=2 by omega),offset]
 ·rw[orb,orbit,labels,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q dq j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
end _Merged_SlotTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
private def c0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem eqc0:labels 5 2 low7 high7 (Sum.inl 0)=c0:=by decide+kernel
private def c1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem eqc1:labels 5 2 low7 high7 (Sum.inl 1)=c1:=by decide+kernel
private def c2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem eqc2:labels 5 2 low7 high7 (Sum.inl 2)=c2:=by decide+kernel
private def c3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840]
private theorem eqc3:labels 5 2 low7 high7 (Sum.inl 3)=c3:=by decide+kernel
private def c4:List BF64:=[0,0,0,0,elt 15421980679815327348,elt 11593156244546491913,elt 15127147055285575873,elt 13514467798652784003,elt 6616145302695307258,elt 7303409578921105435,elt 16394756586811552425,elt 8574937998528191147,elt 12399655958283915419]
private theorem eqc4:labels 5 2 low7 high7 (Sum.inl 4)=c4:=by decide+kernel
private def c5:List BF64:=[0,0,0,0,0,elt 7754372533180802193,elt 13264873530831956743,elt 3101026369605225883,elt 13021247369752489007,elt 13592192480479955076,elt 15684627645196249669,elt 6369380413215208448,elt 15246391253545447221,elt 18029136022333988020]
private theorem eqc5:labels 5 2 low7 high7 (Sum.inl 5)=c5:=by decide+kernel
private def c6:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,1]
private theorem eqc6:labels 5 2 low7 high7 (Sum.inr 0)=c6:=by decide+kernel
private def c7:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
private theorem eqc7:labels 5 2 low7 high7 (Sum.inr 1)=c7:=by decide+kernel
private def c8:List BF64:=[0,0,elt 10831700162888645672,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881,elt 16764069514853605424,elt 15602645750351760181,elt 10193398186043413672,elt 11578650651619446560,elt 11082109901165224450,elt 644677884509234062,elt 4824954489184847634,1]
private theorem eqc8:labels 5 2 low7 high7 (Sum.inr 2)=c8:=by decide+kernel
def d0:List BF64:=[elt 2817061605449980996,elt 17722141895798107560,elt 11039098411760585525,elt 17885305454856927762,elt 993004297884358695,elt 2476045340598209967]
theorem uAbG:dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 0))=1:=by rw[eqc0];decide+kernel
theorem uAbH:dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide+kernel
theorem uAbI:dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide+kernel
theorem uAbJ:dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide+kernel
theorem uAbK:dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide+kernel
theorem uAbL:dot 3 d0 (labels 5 2 low7 high7 (Sum.inl 5))=0:=by rw[eqc5];decide+kernel
theorem uAbM:dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 0))=elt 5284873151058028868:=by rw[eqc6];decide+kernel
theorem uAbN:dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 1))=elt 9661241923344332626:=by rw[eqc7];decide+kernel
theorem uBgu:dot 3 d0 (labels 5 2 low7 high7 (Sum.inr 2))=elt 3111936117581452816:=by rw[eqc8];decide+kernel
def d1:List BF64:=[elt 11495960054171013403,elt 2926246750283172080,elt 9584419636225239491,elt 5887166232216646059,elt 755729082980717301,elt 17215948568925636656]
theorem uAbW:dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide+kernel
theorem uAbX:dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 1))=1:=by rw[eqc1];decide+kernel
theorem uAbY:dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide+kernel
theorem uAbZ:dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide+kernel
theorem uAba:dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide+kernel
theorem uAbb:dot 3 d1 (labels 5 2 low7 high7 (Sum.inl 5))=0:=by rw[eqc5];decide+kernel
theorem uAbc:dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 0))=elt 4525450624038210117:=by rw[eqc6];decide+kernel
theorem uAbd:dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 1))=elt 11295569835831173907:=by rw[eqc7];decide+kernel
theorem uBg5:dot 3 d1 (labels 5 2 low7 high7 (Sum.inr 2))=elt 16286818541440127772:=by rw[eqc8];decide+kernel
def d2:List BF64:=[elt 18094521896772793523,elt 16053800509329014518,elt 7411084271384759019,elt 891803248286454122,elt 16638553990217161713,elt 4851223692897429452]
theorem uAbe:dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide+kernel
theorem uAbf:dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide+kernel
theorem uAbg:dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 2))=1:=by rw[eqc2];decide+kernel
theorem uAbh:dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide+kernel
theorem uAbi:dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide+kernel
theorem uAbj:dot 3 d2 (labels 5 2 low7 high7 (Sum.inl 5))=0:=by rw[eqc5];decide+kernel
theorem uAbk:dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 0))=elt 3075520479859117194:=by rw[eqc6];decide+kernel
theorem uAbl:dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 1))=elt 9116415853257201863:=by rw[eqc7];decide+kernel
theorem uBg6:dot 3 d2 (labels 5 2 low7 high7 (Sum.inr 2))=elt 4826219093100286082:=by rw[eqc8];decide+kernel
def d3:List BF64:=[elt 2663646386786808592,elt 3191301254807640848,elt 8004030357071917926,elt 6499275423658556158,elt 11598233845934866017,elt 9553794931217901415]
theorem uAbm:dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide+kernel
theorem uAbn:dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide+kernel
theorem uAbo:dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide+kernel
theorem uAbp:dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 3))=1:=by rw[eqc3];decide+kernel
theorem uAbq:dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide+kernel
theorem uAbr:dot 3 d3 (labels 5 2 low7 high7 (Sum.inl 5))=0:=by rw[eqc5];decide+kernel
theorem uAbs:dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 0))=elt 17722049729336737113:=by rw[eqc6];decide+kernel
theorem uAbt:dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 1))=elt 4149211038770109193:=by rw[eqc7];decide+kernel
theorem uBg7:dot 3 d3 (labels 5 2 low7 high7 (Sum.inr 2))=elt 4679455265279132497:=by rw[eqc8];decide+kernel
def d4:List BF64:=[elt 18433290188736443679,elt 7467104880084782803,elt 7773839434506300972,elt 14007524289050543001,elt 1091723733646717255,elt 16036725530377268220]
theorem uAbu:dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide+kernel
theorem uAbv:dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide+kernel
theorem uAbw:dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide+kernel
theorem uAbx:dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide+kernel
theorem uAby:dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 4))=1:=by rw[eqc4];decide+kernel
theorem uAbz:dot 3 d4 (labels 5 2 low7 high7 (Sum.inl 5))=0:=by rw[eqc5];decide+kernel
theorem uAb0:dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 0))=elt 9152781441111352397:=by rw[eqc6];decide+kernel
theorem uAb1:dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 1))=elt 5843246549007903139:=by rw[eqc7];decide+kernel
theorem uBg8:dot 3 d4 (labels 5 2 low7 high7 (Sum.inr 2))=elt 5183357211619902678:=by rw[eqc8];decide+kernel
def d5:List BF64:=[elt 7158511831708217029,elt 13428079325118279368,elt 18178919634472161459,elt 107321920677606897,elt 9237920825127084512,elt 17878807732042717854]
theorem uAb2:dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 0))=0:=by rw[eqc0];decide+kernel
theorem uAb3:dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 1))=0:=by rw[eqc1];decide+kernel
theorem uAb4:dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 2))=0:=by rw[eqc2];decide+kernel
theorem uAb5:dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 3))=0:=by rw[eqc3];decide+kernel
theorem uAb6:dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 4))=0:=by rw[eqc4];decide+kernel
theorem uAb7:dot 3 d5 (labels 5 2 low7 high7 (Sum.inl 5))=1:=by rw[eqc5];decide+kernel
theorem uAb8:dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 0))=elt 15160021135821277531:=by rw[eqc6];decide+kernel
theorem uAb9:dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 1))=elt 861329631678935818:=by rw[eqc7];decide+kernel
theorem uBg9:dot 3 d5 (labels 5 2 low7 high7 (Sum.inr 2))=elt 13094298359622854814:=by rw[eqc8];decide+kernel
def d6:List BF64:=[elt 4309449264596855063,elt 10675649042813792712,elt 3652530907629055638,elt 1001496405665736394,elt 16020256046263603324,elt 2450876924697797187]
theorem uAcA:fixTerm 0 d6 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide+kernel
theorem uAcB:fixTerm 0 d6 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide+kernel
theorem uAcC:fixTerm 0 d6 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide+kernel
theorem uAcD:fixTerm 0 d6 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide+kernel
theorem uAcE:fixTerm 0 d6 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide+kernel
theorem uAcF:fixTerm 0 d6 (Sum.inl 5)=0:=by rw[fixTerm,eqc5];decide+kernel
theorem uAcG:fixTerm 0 d6 (Sum.inr 0)=elt 4800830744747395550:=by rw[fixTerm,eqc6];decide+kernel
theorem uAcH:fixTerm 0 d6 (Sum.inr 1)=elt 17791334446332098663:=by rw[fixTerm,eqc7];decide+kernel
theorem uBhA:fixTerm 0 d6 (Sum.inr 2)=elt 17519912406079907498:=by rw[fixTerm,eqc8];decide+kernel
def d7:List BF64:=[elt 470043548571963408,elt 9704161005004829447,elt 1209131835296808402,elt 8485975395765220888,elt 8792520966285485396,elt 713910408505443653]
theorem uAcI:fixTerm 1 d7 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide+kernel
theorem uAcJ:fixTerm 1 d7 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide+kernel
theorem uAcK:fixTerm 1 d7 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide+kernel
theorem uAcL:fixTerm 1 d7 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide+kernel
theorem uAcM:fixTerm 1 d7 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide+kernel
theorem uAcN:fixTerm 1 d7 (Sum.inl 5)=0:=by rw[fixTerm,eqc5];decide+kernel
theorem uAcO:fixTerm 1 d7 (Sum.inr 0)=elt 10614108507646113532:=by rw[fixTerm,eqc6];decide+kernel
theorem uAcP:fixTerm 1 d7 (Sum.inr 1)=elt 257664181066501583:=by rw[fixTerm,eqc7];decide+kernel
theorem uBhB:fixTerm 1 d7 (Sum.inr 2)=elt 12353974386161777738:=by rw[fixTerm,eqc8];decide+kernel
def d8:List BF64:=[elt 15835095961199897150,elt 5201313257572121917,elt 873523613788284846,elt 9658673316515833877,elt 502415423415302054,elt 15100082952535280231]
theorem uAcQ:fixTerm 2 d8 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide+kernel
theorem uAcR:fixTerm 2 d8 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide+kernel
theorem uAcS:fixTerm 2 d8 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide+kernel
theorem uAcT:fixTerm 2 d8 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide+kernel
theorem uAcU:fixTerm 2 d8 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide+kernel
theorem uAcV:fixTerm 2 d8 (Sum.inl 5)=0:=by rw[fixTerm,eqc5];decide+kernel
theorem uAcW:fixTerm 2 d8 (Sum.inr 0)=elt 13581380411741142073:=by rw[fixTerm,eqc6];decide+kernel
theorem uAcX:fixTerm 2 d8 (Sum.inr 1)=elt 12713593476838091707:=by rw[fixTerm,eqc7];decide+kernel
theorem uBhC:fixTerm 2 d8 (Sum.inr 2)=elt 10466590573335080916:=by rw[fixTerm,eqc8];decide+kernel
def d9:List BF64:=[elt 17178644252490750391,elt 12519017192447851054,elt 16658918910122819280,elt 2726835337288773885,elt 8348271505711220163,elt 12686985803795184806]
theorem uAcY:fixTerm 3 d9 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide+kernel
theorem uAcZ:fixTerm 3 d9 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide+kernel
theorem uAca:fixTerm 3 d9 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide+kernel
theorem uAcb:fixTerm 3 d9 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide+kernel
theorem uAcc:fixTerm 3 d9 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide+kernel
theorem uAcd:fixTerm 3 d9 (Sum.inl 5)=0:=by rw[fixTerm,eqc5];decide+kernel
theorem uAce:fixTerm 3 d9 (Sum.inr 0)=elt 3473336957705789380:=by rw[fixTerm,eqc6];decide+kernel
theorem uAcf:fixTerm 3 d9 (Sum.inr 1)=elt 4116110844096889555:=by rw[fixTerm,eqc7];decide+kernel
theorem uBhD:fixTerm 3 d9 (Sum.inr 2)=elt 16275509821378468936:=by rw[fixTerm,eqc8];decide+kernel
def d10:List BF64:=[elt 9001112312016831617,elt 18095556835379389068,elt 3730309563080605026,elt 1687112271908188230,elt 354631342254838786,elt 11633084729287173]
theorem uAbO:fixTerm 4 d10 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide+kernel
theorem uAbP:fixTerm 4 d10 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide+kernel
theorem uAbQ:fixTerm 4 d10 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide+kernel
theorem uAbR:fixTerm 4 d10 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide+kernel
theorem uAbS:fixTerm 4 d10 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide+kernel
theorem uAbT:fixTerm 4 d10 (Sum.inl 5)=0:=by rw[fixTerm,eqc5];decide+kernel
theorem uAbU:fixTerm 4 d10 (Sum.inr 0)=elt 7998894775474008379:=by rw[fixTerm,eqc6];decide+kernel
theorem uAbV:fixTerm 4 d10 (Sum.inr 1)=elt 17557531421723745544:=by rw[fixTerm,eqc7];decide+kernel
theorem uBgv:fixTerm 4 d10 (Sum.inr 2)=elt 16799278633626733949:=by rw[fixTerm,eqc8];decide+kernel
def d11:List BF64:=[0,0,0,0,0,0]
theorem uBgw:fixTerm 5 d11 (Sum.inl 0)=0:=by rw[fixTerm,eqc0];decide+kernel
theorem uBgx:fixTerm 5 d11 (Sum.inl 1)=0:=by rw[fixTerm,eqc1];decide+kernel
theorem uBgy:fixTerm 5 d11 (Sum.inl 2)=0:=by rw[fixTerm,eqc2];decide+kernel
theorem uBgz:fixTerm 5 d11 (Sum.inl 3)=0:=by rw[fixTerm,eqc3];decide+kernel
theorem uBg0:fixTerm 5 d11 (Sum.inl 4)=0:=by rw[fixTerm,eqc4];decide+kernel
theorem uBg1:fixTerm 5 d11 (Sum.inl 5)=0:=by rw[fixTerm,eqc5];decide+kernel
theorem uBg2:fixTerm 5 d11 (Sum.inr 0)=0:=by rw[fixTerm,eqc6];decide+kernel
theorem uBg3:fixTerm 5 d11 (Sum.inr 1)=0:=by rw[fixTerm,eqc7];decide+kernel
theorem uBg4:fixTerm 5 d11 (Sum.inr 2)=1:=by rw[fixTerm,eqc8];decide+kernel
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
