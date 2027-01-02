import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
section _Merged_SlotTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.uzx
open Fq Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
abbrev I:=Fin 6 ⊕ Fin 3
noncomputable def orb (q:F[X]):I->F[X]:=
 orbit 5 2 (linear η Qm+q^(2^9)) (linear η Os+q)
def err(i j:ℕ):F:=
 (if i=j then x^(2^j) else 0)+(if i=j+1 then y^(2^j) else 0)
lemma extract(q:F[X])(c:q.natDegree<=2)(i j:ℕ):
 ((q^(2^9))^(2^j)).coeff (2^(9+i))=
 err (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) i j:=by
 unfold err
 rw[<-pow_mul,<-pow_add]
 have a (n:ℕ):(q^(2^(9+j))).coeff (n*2^(9+j))=q.coeff n^(2^(9+j)):=by
  rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),
   iterateFrobenius_def]
 by_cases h:i=j
 ·subst i
  simpa only[one_mul,ite_true,ite_false,Nat.left_eq_add,one_ne_zero,
   add_zero,pow_add,pow_mul] using a 1
 rw[if_neg h]
 by_cases g:i=j+1
 ·subst i
  rw[if_pos rfl,zero_add,<-Nat.add_assoc,pow_succ',a 2,pow_add,pow_mul]
 rw[if_neg g,zero_add]
 rcases lt_or_gt_of_ne h with l|l
 ·by_contra e
  obtain⟨r,hr,_⟩:=uiL _ _ _ e
  have f:r≠0:=by intro d;rw[d,zero_mul] at hr;exact(by positivity:0<(2:ℕ)^(9+i)).ne' hr
  have k:2^(9+i)<2^(9+j):=Nat.pow_lt_pow_right (by decide) (by omega)
  have:=Nat.le_mul_of_pos_left (2^(9+j)) (Nat.pos_of_ne_zero f)
  omega
 ·apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  have b:q.natDegree*2^(9+j)<=2*2^(9+j):=Nat.mul_le_mul_right _ c
  rw[<-pow_succ'] at b
  rw[Nat.mul_comm]
  exact b.trans_lt (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show 9+j+1<9+i by omega))
lemma quiet(q:F[X])(c:q.natDegree<=1)(j:Fin 3)(k:ℕ)(d:3<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) d
 have:=Nat.mul_le_mul a c
 omega
lemma base(q:F[X])(c:q.natDegree<=1)(v:I->F)
 (a:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64)(d:w.length=6):
 ∑ j,v j*η (dot 3 w (KT 5 2 Qm Os j))=0:=by
 have h:=congrArg (acv η 3 w) a
 rw[aJP,esD] at h
 refine Eq.trans (Finset.sum_congr rfl ?_) h
 intro j _
 rw[auM,<-ui0]
 congr 1
 apply aLq
 intro k e l
 symm
 rcases j with j|j
 ·rw[orb,orbit,KT,<-ujc,add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
  by_contra b
  rw[<-pow_mul,Nat.mul_comm,pow_mul] at b
  obtain⟨r,hr,_⟩:=uiL _ _ _ b
  have g:r≠0:=by intro a;rw[a,zero_mul] at hr;exact(by positivity:0<(2:ℕ)^k).ne' hr
  have:=Nat.le_mul_of_pos_left (2^9) (Nat.pos_of_ne_zero g)
  have f:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show k<9 by omega)
  omega
 ·rw[orb,orbit,KT,<-ujc,add_pow_char_pow _ _ 2,coeff_add,quiet q c j k e,add_zero]
def offset:I->ℕ->F
 | .inl j,k=>err x y k j.val
 | .inr _,_=>0
def VF(k:ℕ)(w:List BF64)(j:I):BF64:=
 dot 3 w (KT 5 2 Qm Os j)+Gg (KT 5 2 Qm Os j) (9+k)
lemma a4F(q:F[X])(b:q.natDegree<=1)(v:I->F)
 (d:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64)(a:w.length=6)(k:ℕ):
 ∑ j,v j*(η (VF k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X]=>p.coeff (2^(9+k))) d
 rw[coeff_zero,finsetSum_coeff] at h
 have e:=base η q b v d w a
 have c:=congrArg₂ (·+·) e h
 rw[zero_add,<-Finset.sum_add_distrib] at c
 refine Eq.trans (Finset.sum_congr rfl ?_) c
 intro j _
 rw[coeff_C_mul,<-mul_add,VF,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,KT,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q (show q.natDegree<=2 by omega),offset]
 ·rw[orb,orbit,KT,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q b j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.DE.uzx
end _Merged_SlotTiny73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.uzx
open Fq Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
private def c0:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983]
private lemma aQd:KT 5 2 Qm Os (Sum.inl 0)=c0:=by decide+kernel
private def c1:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592]
private lemma aQe:KT 5 2 Qm Os (Sum.inl 1)=c1:=by decide+kernel
private def c2:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235]
private lemma aQf:KT 5 2 Qm Os (Sum.inl 2)=c2:=by decide+kernel
private def c3:List BF64:=[0,0,0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329,iU 6907510793186970840]
private lemma aQg:KT 5 2 Qm Os (Sum.inl 3)=c3:=by decide+kernel
private def c4:List BF64:=[0,0,0,0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425,iU 8574937998528191147,iU 12399655958283915419]
private lemma aQh:KT 5 2 Qm Os (Sum.inl 4)=c4:=by decide+kernel
private def c5:List BF64:=[0,0,0,0,0,iU 7754372533180802193,iU 13264873530831956743,iU 3101026369605225883,iU 13021247369752489007,iU 13592192480479955076,iU 15684627645196249669,iU 6369380413215208448,iU 15246391253545447221,iU 18029136022333988020]
private lemma aQi:KT 5 2 Qm Os (Sum.inl 5)=c5:=by decide+kernel
private def c6:List BF64:=[iU 7749400760350612682,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private lemma aQj:KT 5 2 Qm Os (Sum.inr 0)=c6:=by decide+kernel
private def c7:List BF64:=[0,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,1]
private lemma aQk:KT 5 2 Qm Os (Sum.inr 1)=c7:=by decide+kernel
private def c8:List BF64:=[0,0,iU 10831700162888645672,iU 12520946048692256141,iU 6499741950313146293,iU 3163616784797158899,iU 8108592117424070881,iU 16764069514853605424,iU 15602645750351760181,iU 10193398186043413672,iU 11578650651619446560,iU 11082109901165224450,iU 644677884509234062,iU 4824954489184847634,1]
private lemma bwa:KT 5 2 Qm Os (Sum.inr 2)=c8:=by decide+kernel
def d0:List BF64:=[iU 2817061605449980996,iU 17722141895798107560,iU 11039098411760585525,iU 17885305454856927762,iU 993004297884358695,iU 2476045340598209967]
lemma foc:dot 3 d0 (KT 5 2 Qm Os (Sum.inl 0))=1:=by rw[aQd];decide+kernel
lemma fod:dot 3 d0 (KT 5 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foe:dot 3 d0 (KT 5 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma fof:dot 3 d0 (KT 5 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma fog:dot 3 d0 (KT 5 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foh:dot 3 d0 (KT 5 2 Qm Os (Sum.inl 5))=0:=by rw[aQi];decide+kernel
lemma foi:dot 3 d0 (KT 5 2 Qm Os (Sum.inr 0))=iU 5284873151058028868:=by rw[aQj];decide+kernel
lemma foj:dot 3 d0 (KT 5 2 Qm Os (Sum.inr 1))=iU 9661241923344332626:=by rw[aQk];decide+kernel
lemma lrm:dot 3 d0 (KT 5 2 Qm Os (Sum.inr 2))=iU 3111936117581452816:=by rw[bwa];decide+kernel
def d1:List BF64:=[iU 11495960054171013403,iU 2926246750283172080,iU 9584419636225239491,iU 5887166232216646059,iU 755729082980717301,iU 17215948568925636656]
lemma fot:dot 3 d1 (KT 5 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma fov:dot 3 d1 (KT 5 2 Qm Os (Sum.inl 1))=1:=by rw[aQe];decide+kernel
lemma fow:dot 3 d1 (KT 5 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma fox:dot 3 d1 (KT 5 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma foy:dot 3 d1 (KT 5 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foz:dot 3 d1 (KT 5 2 Qm Os (Sum.inl 5))=0:=by rw[aQi];decide+kernel
lemma foA:dot 3 d1 (KT 5 2 Qm Os (Sum.inr 0))=iU 4525450624038210117:=by rw[aQj];decide+kernel
lemma foB:dot 3 d1 (KT 5 2 Qm Os (Sum.inr 1))=iU 11295569835831173907:=by rw[aQk];decide+kernel
lemma lqG:dot 3 d1 (KT 5 2 Qm Os (Sum.inr 2))=iU 16286818541440127772:=by rw[bwa];decide+kernel
def d2:List BF64:=[iU 18094521896772793523,iU 16053800509329014518,iU 7411084271384759019,iU 891803248286454122,iU 16638553990217161713,iU 4851223692897429452]
lemma foC:dot 3 d2 (KT 5 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma foD:dot 3 d2 (KT 5 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foE:dot 3 d2 (KT 5 2 Qm Os (Sum.inl 2))=1:=by rw[aQf];decide+kernel
lemma foF:dot 3 d2 (KT 5 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma foG:dot 3 d2 (KT 5 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foH:dot 3 d2 (KT 5 2 Qm Os (Sum.inl 5))=0:=by rw[aQi];decide+kernel
lemma foI:dot 3 d2 (KT 5 2 Qm Os (Sum.inr 0))=iU 3075520479859117194:=by rw[aQj];decide+kernel
lemma foJ:dot 3 d2 (KT 5 2 Qm Os (Sum.inr 1))=iU 9116415853257201863:=by rw[aQk];decide+kernel
lemma lqH:dot 3 d2 (KT 5 2 Qm Os (Sum.inr 2))=iU 4826219093100286082:=by rw[bwa];decide+kernel
def d3:List BF64:=[iU 2663646386786808592,iU 3191301254807640848,iU 8004030357071917926,iU 6499275423658556158,iU 11598233845934866017,iU 9553794931217901415]
lemma foK:dot 3 d3 (KT 5 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma foL:dot 3 d3 (KT 5 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foM:dot 3 d3 (KT 5 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma foN:dot 3 d3 (KT 5 2 Qm Os (Sum.inl 3))=1:=by rw[aQg];decide+kernel
lemma foO:dot 3 d3 (KT 5 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foP:dot 3 d3 (KT 5 2 Qm Os (Sum.inl 5))=0:=by rw[aQi];decide+kernel
lemma foQ:dot 3 d3 (KT 5 2 Qm Os (Sum.inr 0))=iU 17722049729336737113:=by rw[aQj];decide+kernel
lemma foR:dot 3 d3 (KT 5 2 Qm Os (Sum.inr 1))=iU 4149211038770109193:=by rw[aQk];decide+kernel
lemma lqI:dot 3 d3 (KT 5 2 Qm Os (Sum.inr 2))=iU 4679455265279132497:=by rw[bwa];decide+kernel
def d4:List BF64:=[iU 18433290188736443679,iU 7467104880084782803,iU 7773839434506300972,iU 14007524289050543001,iU 1091723733646717255,iU 16036725530377268220]
lemma foS:dot 3 d4 (KT 5 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma foT:dot 3 d4 (KT 5 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foU:dot 3 d4 (KT 5 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma foV:dot 3 d4 (KT 5 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma foW:dot 3 d4 (KT 5 2 Qm Os (Sum.inl 4))=1:=by rw[aQh];decide+kernel
lemma foX:dot 3 d4 (KT 5 2 Qm Os (Sum.inl 5))=0:=by rw[aQi];decide+kernel
lemma fnZ:dot 3 d4 (KT 5 2 Qm Os (Sum.inr 0))=iU 9152781441111352397:=by rw[aQj];decide+kernel
lemma fn0:dot 3 d4 (KT 5 2 Qm Os (Sum.inr 1))=iU 5843246549007903139:=by rw[aQk];decide+kernel
lemma lqJ:dot 3 d4 (KT 5 2 Qm Os (Sum.inr 2))=iU 5183357211619902678:=by rw[bwa];decide+kernel
def d5:List BF64:=[iU 7158511831708217029,iU 13428079325118279368,iU 18178919634472161459,iU 107321920677606897,iU 9237920825127084512,iU 17878807732042717854]
lemma fn1:dot 3 d5 (KT 5 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma fn2:dot 3 d5 (KT 5 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma fn3:dot 3 d5 (KT 5 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma fn4:dot 3 d5 (KT 5 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma fn5:dot 3 d5 (KT 5 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma fn6:dot 3 d5 (KT 5 2 Qm Os (Sum.inl 5))=1:=by rw[aQi];decide+kernel
lemma fn7:dot 3 d5 (KT 5 2 Qm Os (Sum.inr 0))=iU 15160021135821277531:=by rw[aQj];decide+kernel
lemma fn8:dot 3 d5 (KT 5 2 Qm Os (Sum.inr 1))=iU 861329631678935818:=by rw[aQk];decide+kernel
lemma lqK:dot 3 d5 (KT 5 2 Qm Os (Sum.inr 2))=iU 13094298359622854814:=by rw[bwa];decide+kernel
def d6:List BF64:=[iU 4309449264596855063,iU 10675649042813792712,iU 3652530907629055638,iU 1001496405665736394,iU 16020256046263603324,iU 2450876924697797187]
lemma fo6:VF 0 d6 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fo7:VF 0 d6 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fo8:VF 0 d6 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fo9:VF 0 d6 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpa:VF 0 d6 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpb:VF 0 d6 (Sum.inl 5)=0:=by rw[VF,aQi];decide+kernel
lemma fpc:VF 0 d6 (Sum.inr 0)=iU 4800830744747395550:=by rw[VF,aQj];decide+kernel
lemma fpd:VF 0 d6 (Sum.inr 1)=iU 17791334446332098663:=by rw[VF,aQk];decide+kernel
lemma lry:VF 0 d6 (Sum.inr 2)=iU 17519912406079907498:=by rw[VF,bwa];decide+kernel
def d7:List BF64:=[iU 470043548571963408,iU 9704161005004829447,iU 1209131835296808402,iU 8485975395765220888,iU 8792520966285485396,iU 713910408505443653]
lemma fpe:VF 1 d7 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fpf:VF 1 d7 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fpg:VF 1 d7 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fph:VF 1 d7 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpi:VF 1 d7 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpj:VF 1 d7 (Sum.inl 5)=0:=by rw[VF,aQi];decide+kernel
lemma fpk:VF 1 d7 (Sum.inr 0)=iU 10614108507646113532:=by rw[VF,aQj];decide+kernel
lemma fpl:VF 1 d7 (Sum.inr 1)=iU 257664181066501583:=by rw[VF,aQk];decide+kernel
lemma lrz:VF 1 d7 (Sum.inr 2)=iU 12353974386161777738:=by rw[VF,bwa];decide+kernel
def d8:List BF64:=[iU 15835095961199897150,iU 5201313257572121917,iU 873523613788284846,iU 9658673316515833877,iU 502415423415302054,iU 15100082952535280231]
lemma fpm:VF 2 d8 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fpn:VF 2 d8 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fpo:VF 2 d8 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fpp:VF 2 d8 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpq:VF 2 d8 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpr:VF 2 d8 (Sum.inl 5)=0:=by rw[VF,aQi];decide+kernel
lemma fps:VF 2 d8 (Sum.inr 0)=iU 13581380411741142073:=by rw[VF,aQj];decide+kernel
lemma fpt:VF 2 d8 (Sum.inr 1)=iU 12713593476838091707:=by rw[VF,aQk];decide+kernel
lemma lrA:VF 2 d8 (Sum.inr 2)=iU 10466590573335080916:=by rw[VF,bwa];decide+kernel
def d9:List BF64:=[iU 17178644252490750391,iU 12519017192447851054,iU 16658918910122819280,iU 2726835337288773885,iU 8348271505711220163,iU 12686985803795184806]
lemma fpv:VF 3 d9 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fpw:VF 3 d9 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fpx:VF 3 d9 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fpy:VF 3 d9 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpz:VF 3 d9 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpA:VF 3 d9 (Sum.inl 5)=0:=by rw[VF,aQi];decide+kernel
lemma fpB:VF 3 d9 (Sum.inr 0)=iU 3473336957705789380:=by rw[VF,aQj];decide+kernel
lemma fpC:VF 3 d9 (Sum.inr 1)=iU 4116110844096889555:=by rw[VF,aQk];decide+kernel
lemma lrB:VF 3 d9 (Sum.inr 2)=iU 16275509821378468936:=by rw[VF,bwa];decide+kernel
def d10:List BF64:=[iU 9001112312016831617,iU 18095556835379389068,iU 3730309563080605026,iU 1687112271908188230,iU 354631342254838786,iU 11633084729287173]
lemma fok:VF 4 d10 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fol:VF 4 d10 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fom:VF 4 d10 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fon:VF 4 d10 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma foo:VF 4 d10 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fop:VF 4 d10 (Sum.inl 5)=0:=by rw[VF,aQi];decide+kernel
lemma foq:VF 4 d10 (Sum.inr 0)=iU 7998894775474008379:=by rw[VF,aQj];decide+kernel
lemma fos:VF 4 d10 (Sum.inr 1)=iU 17557531421723745544:=by rw[VF,aQk];decide+kernel
lemma lrn:VF 4 d10 (Sum.inr 2)=iU 16799278633626733949:=by rw[VF,bwa];decide+kernel
def d11:List BF64:=[0,0,0,0,0,0]
lemma lro:VF 5 d11 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma lrp:VF 5 d11 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma lrq:VF 5 d11 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma lrr:VF 5 d11 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma lqB:VF 5 d11 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma lqC:VF 5 d11 (Sum.inl 5)=0:=by rw[VF,aQi];decide+kernel
lemma lqD:VF 5 d11 (Sum.inr 0)=0:=by rw[VF,aQj];decide+kernel
lemma lqE:VF 5 d11 (Sum.inr 1)=0:=by rw[VF,aQk];decide+kernel
lemma lqF:VF 5 d11 (Sum.inr 2)=1:=by rw[VF,bwa];decide+kernel
