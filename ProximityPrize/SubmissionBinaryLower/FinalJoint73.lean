import ProximityPrize.SubmissionBinaryLower.JAffine53
import ProximityPrize.SubmissionBinaryLower.CombJoint73
set_option Elab.async false
set_option linter.all false
section _Merged_ConstJoint73
section _Merged_SlotJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.utT
open Fq Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
abbrev I:=Fin 5 ⊕ Fin 3
noncomputable def orb (q:F[X]):I->F[X]:=
 orbit 4 2 (linear η Qm+q^(2^9)) (linear η Os+q)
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
lemma quiet(q:F[X])(c:q.natDegree<=2)(j:Fin 3)(k:ℕ)(d:4<=k):
 (q^(2^j.val)).coeff (2^k)=0:=by
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_pow]
 have a:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j.val<=2 by omega)
 have b:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) d
 have:=Nat.mul_le_mul a c
 omega
lemma base(q:F[X])(c:q.natDegree<=2)(v:I->F)
 (a:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64)(d:w.length=5):
 ∑ j,v j*η (dot 4 w (KT 4 2 Qm Os j))=0:=by
 have h:=congrArg (acv η 4 w) a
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
 dot 4 w (KT 4 2 Qm Os j)+Gg (KT 4 2 Qm Os j) (9+k)
lemma a4F(q:F[X])(a:q.natDegree<=2)(v:I->F)
 (d:(∑ j,C (v j)*orb η q j)=0)
 (w:List BF64)(b:w.length=5)(k:ℕ):
 ∑ j,v j*(η (VF k w j)+offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) j k)=0:=by
 have h:=congrArg (fun p:F[X]=>p.coeff (2^(9+k))) d
 rw[coeff_zero,finsetSum_coeff] at h
 have e:=base η q a v d w b
 have c:=congrArg₂ (·+·) e h
 rw[zero_add,<-Finset.sum_add_distrib] at c
 refine Eq.trans (Finset.sum_congr rfl ?_) c
 intro j _
 rw[coeff_C_mul,<-mul_add,VF,map_add,add_assoc]
 congr 2
 rcases j with j|j
 ·rw[orb,orbit,KT,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    extract q a,offset]
 ·rw[orb,orbit,KT,add_pow_char_pow _ _ 2,coeff_add,ujc,uek,
    quiet q a j (9+k) (by omega),offset]
end ProximityPrize.SubmissionBinaryLower.DE.utT
end _Merged_SlotJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.utT
open Fq Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
private def c0:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983]
private lemma aQd:KT 4 2 Qm Os (Sum.inl 0)=c0:=by decide+kernel
private def c1:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592]
private lemma aQe:KT 4 2 Qm Os (Sum.inl 1)=c1:=by decide+kernel
private def c2:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235]
private lemma aQf:KT 4 2 Qm Os (Sum.inl 2)=c2:=by decide+kernel
private def c3:List BF64:=[0,0,0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329,iU 6907510793186970840]
private lemma aQg:KT 4 2 Qm Os (Sum.inl 3)=c3:=by decide+kernel
private def c4:List BF64:=[0,0,0,0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425,iU 8574937998528191147,iU 12399655958283915419]
private lemma aQh:KT 4 2 Qm Os (Sum.inl 4)=c4:=by decide+kernel
private def c5:List BF64:=[iU 7749400760350612682,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private lemma aQi:KT 4 2 Qm Os (Sum.inr 0)=c5:=by decide+kernel
private def c6:List BF64:=[0,iU 10350846048616532803,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,1]
private lemma aQj:KT 4 2 Qm Os (Sum.inr 1)=c6:=by decide+kernel
private def c7:List BF64:=[0,0,iU 10831700162888645672,iU 12520946048692256141,iU 6499741950313146293,iU 3163616784797158899,iU 8108592117424070881,iU 16764069514853605424,iU 15602645750351760181,iU 10193398186043413672,iU 11578650651619446560,iU 11082109901165224450,iU 644677884509234062,iU 4824954489184847634,1]
private lemma aQk:KT 4 2 Qm Os (Sum.inr 2)=c7:=by decide+kernel
def d0:List BF64:=[iU 7508109156321067418,iU 11505206715342241041,iU 8902598769501723326,iU 1991618987265968931,iU 12474675494218680404]
lemma foc:dot 4 d0 (KT 4 2 Qm Os (Sum.inl 0))=1:=by rw[aQd];decide+kernel
lemma fod:dot 4 d0 (KT 4 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foe:dot 4 d0 (KT 4 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma fof:dot 4 d0 (KT 4 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma fog:dot 4 d0 (KT 4 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foh:dot 4 d0 (KT 4 2 Qm Os (Sum.inr 0))=iU 1074522060908590840:=by rw[aQi];decide+kernel
lemma foi:dot 4 d0 (KT 4 2 Qm Os (Sum.inr 1))=iU 387041488522666014:=by rw[aQj];decide+kernel
lemma foj:dot 4 d0 (KT 4 2 Qm Os (Sum.inr 2))=iU 5045339243370053203:=by rw[aQk];decide+kernel
def d1:List BF64:=[iU 6977944686524177409,iU 11703199559019040049,iU 6387695519829104994,iU 10360993591024852846,iU 15042874990945583187]
lemma fot:dot 4 d1 (KT 4 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma fov:dot 4 d1 (KT 4 2 Qm Os (Sum.inl 1))=1:=by rw[aQe];decide+kernel
lemma fow:dot 4 d1 (KT 4 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma fox:dot 4 d1 (KT 4 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma foy:dot 4 d1 (KT 4 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foz:dot 4 d1 (KT 4 2 Qm Os (Sum.inr 0))=iU 9171667138452022502:=by rw[aQi];decide+kernel
lemma foA:dot 4 d1 (KT 4 2 Qm Os (Sum.inr 1))=iU 8337153309588274670:=by rw[aQj];decide+kernel
lemma foB:dot 4 d1 (KT 4 2 Qm Os (Sum.inr 2))=iU 8339226412449236583:=by rw[aQk];decide+kernel
def d2:List BF64:=[iU 605471377524013018,iU 11375532132604797410,iU 723527083175008823,iU 10460689228164451209,iU 14139411946956898405]
lemma foC:dot 4 d2 (KT 4 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma foD:dot 4 d2 (KT 4 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foE:dot 4 d2 (KT 4 2 Qm Os (Sum.inl 2))=1:=by rw[aQf];decide+kernel
lemma foF:dot 4 d2 (KT 4 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma foG:dot 4 d2 (KT 4 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foH:dot 4 d2 (KT 4 2 Qm Os (Sum.inr 0))=iU 7881991909562764362:=by rw[aQi];decide+kernel
lemma foI:dot 4 d2 (KT 4 2 Qm Os (Sum.inr 1))=iU 622622259724323154:=by rw[aQj];decide+kernel
lemma foJ:dot 4 d2 (KT 4 2 Qm Os (Sum.inr 2))=iU 12458551827283060433:=by rw[aQk];decide+kernel
def d3:List BF64:=[iU 16584818996523594752,iU 4648404642227552345,iU 16710182663629237937,iU 18190095229412298150,iU 14261429130019414993]
lemma foK:dot 4 d3 (KT 4 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma foL:dot 4 d3 (KT 4 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foM:dot 4 d3 (KT 4 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma foN:dot 4 d3 (KT 4 2 Qm Os (Sum.inl 3))=1:=by rw[aQg];decide+kernel
lemma foO:dot 4 d3 (KT 4 2 Qm Os (Sum.inl 4))=0:=by rw[aQh];decide+kernel
lemma foP:dot 4 d3 (KT 4 2 Qm Os (Sum.inr 0))=iU 17853402738240792278:=by rw[aQi];decide+kernel
lemma foQ:dot 4 d3 (KT 4 2 Qm Os (Sum.inr 1))=iU 7174997710184244808:=by rw[aQj];decide+kernel
lemma foR:dot 4 d3 (KT 4 2 Qm Os (Sum.inr 2))=iU 2434451355739278868:=by rw[aQk];decide+kernel
def d4:List BF64:=[iU 4400534302390314104,iU 10994365004793167553,iU 16092258961304662632,iU 16782488621550602170,iU 15071013929665536704]
lemma foS:dot 4 d4 (KT 4 2 Qm Os (Sum.inl 0))=0:=by rw[aQd];decide+kernel
lemma foT:dot 4 d4 (KT 4 2 Qm Os (Sum.inl 1))=0:=by rw[aQe];decide+kernel
lemma foU:dot 4 d4 (KT 4 2 Qm Os (Sum.inl 2))=0:=by rw[aQf];decide+kernel
lemma foV:dot 4 d4 (KT 4 2 Qm Os (Sum.inl 3))=0:=by rw[aQg];decide+kernel
lemma foW:dot 4 d4 (KT 4 2 Qm Os (Sum.inl 4))=1:=by rw[aQh];decide+kernel
lemma foX:dot 4 d4 (KT 4 2 Qm Os (Sum.inr 0))=iU 12691879768217242245:=by rw[aQi];decide+kernel
lemma fnZ:dot 4 d4 (KT 4 2 Qm Os (Sum.inr 1))=iU 15050033436942468185:=by rw[aQj];decide+kernel
lemma fn0:dot 4 d4 (KT 4 2 Qm Os (Sum.inr 2))=iU 2548378003630840658:=by rw[aQk];decide+kernel
def d5:List BF64:=[iU 13089480659253527323,iU 6407557320309844142,iU 6262018643908607594,iU 3467115133137777598,iU 1919878330248036810]
lemma fn1:VF 0 d5 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fn2:VF 0 d5 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fn3:VF 0 d5 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fn4:VF 0 d5 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fn5:VF 0 d5 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fn6:VF 0 d5 (Sum.inr 0)=iU 4276081777483313158:=by rw[VF,aQi];decide+kernel
lemma fn7:VF 0 d5 (Sum.inr 1)=iU 11631685921788281887:=by rw[VF,aQj];decide+kernel
lemma fn8:VF 0 d5 (Sum.inr 2)=iU 6749146947720827536:=by rw[VF,aQk];decide+kernel
def d6:List BF64:=[iU 9527236712639112750,iU 14382000947623307367,iU 12811585959477159604,iU 3307063009952941559,iU 17184614032135523694]
lemma fo6:VF 1 d6 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fo7:VF 1 d6 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fo8:VF 1 d6 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fo9:VF 1 d6 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpa:VF 1 d6 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpb:VF 1 d6 (Sum.inr 0)=iU 13765756526496780116:=by rw[VF,aQi];decide+kernel
lemma fpc:VF 1 d6 (Sum.inr 1)=iU 6141881015745780695:=by rw[VF,aQj];decide+kernel
lemma fpd:VF 1 d6 (Sum.inr 2)=iU 8237651819292886876:=by rw[VF,aQk];decide+kernel
def d7:List BF64:=[iU 2154201674943553927,iU 17684801807154415740,iU 10534009611197322754,iU 648053369219133917,iU 3596142494551758754]
lemma fpe:VF 2 d7 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fpf:VF 2 d7 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fpg:VF 2 d7 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fph:VF 2 d7 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpi:VF 2 d7 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpj:VF 2 d7 (Sum.inr 0)=iU 278913601479106957:=by rw[VF,aQi];decide+kernel
lemma fpk:VF 2 d7 (Sum.inr 1)=iU 10703953886579992834:=by rw[VF,aQj];decide+kernel
lemma fpl:VF 2 d7 (Sum.inr 2)=iU 13711180820464102358:=by rw[VF,aQk];decide+kernel
def d8:List BF64:=[iU 10163571610037929207,iU 11386574414442164955,iU 15001636223876290464,iU 12733602035519159617,iU 545695027621180344]
lemma fpm:VF 3 d8 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fpn:VF 3 d8 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fpo:VF 3 d8 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fpp:VF 3 d8 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpq:VF 3 d8 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpr:VF 3 d8 (Sum.inr 0)=iU 2767132655175459316:=by rw[VF,aQi];decide+kernel
lemma fps:VF 3 d8 (Sum.inr 1)=iU 335114514466586329:=by rw[VF,aQj];decide+kernel
lemma fpt:VF 3 d8 (Sum.inr 2)=iU 2275674601716742599:=by rw[VF,aQk];decide+kernel
def d9:List BF64:=[0,0,0,0,0]
lemma fpv:VF 4 d9 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fpw:VF 4 d9 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fpx:VF 4 d9 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fpy:VF 4 d9 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma fpz:VF 4 d9 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fpA:VF 4 d9 (Sum.inr 0)=0:=by rw[VF,aQi];decide+kernel
lemma fpB:VF 4 d9 (Sum.inr 1)=1:=by rw[VF,aQj];decide+kernel
lemma fpC:VF 4 d9 (Sum.inr 2)=iU 4824954489184847634:=by rw[VF,aQk];decide+kernel
def d10:List BF64:=[0,0,0,0,0]
lemma fok:VF 5 d10 (Sum.inl 0)=0:=by rw[VF,aQd];decide+kernel
lemma fol:VF 5 d10 (Sum.inl 1)=0:=by rw[VF,aQe];decide+kernel
lemma fom:VF 5 d10 (Sum.inl 2)=0:=by rw[VF,aQf];decide+kernel
lemma fon:VF 5 d10 (Sum.inl 3)=0:=by rw[VF,aQg];decide+kernel
lemma foo:VF 5 d10 (Sum.inl 4)=0:=by rw[VF,aQh];decide+kernel
lemma fop:VF 5 d10 (Sum.inr 0)=0:=by rw[VF,aQi];decide+kernel
lemma foq:VF 5 d10 (Sum.inr 1)=0:=by rw[VF,aQj];decide+kernel
lemma fos:VF 5 d10 (Sum.inr 2)=1:=by rw[VF,aQk];decide+kernel
end ProximityPrize.SubmissionBinaryLower.DE.utT
end _Merged_ConstJoint73
section _Merged_MinorJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.utT
open Fq Polynomial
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
def aWn:Row:=⟨[(0,0,iU 4276081777483313158),(1,0,iU 1074522060908590840)],
 [(0,0,iU 11631685921788281887),(1,0,iU 387041488522666014)],
 [(0,0,iU 6749146947720827536),(1,0,iU 5045339243370053203)]⟩
def aFW:Row:=⟨[(0,0,iU 13765756526496780116),(0,1,iU 1074522060908590840),(2,0,iU 9171667138452022502)],
 [(0,0,iU 6141881015745780695),(0,1,iU 387041488522666014),(2,0,iU 8337153309588274670)],
 [(0,0,iU 8237651819292886876),(0,1,iU 5045339243370053203),(2,0,iU 8339226412449236583)]⟩
def aML:Row:=⟨[(0,0,iU 278913601479106957),(0,2,iU 9171667138452022502),(4,0,iU 7881991909562764362)],
 [(0,0,iU 10703953886579992834),(0,2,iU 8337153309588274670),(4,0,iU 622622259724323154)],
 [(0,0,iU 13711180820464102358),(0,2,iU 8339226412449236583),(4,0,iU 12458551827283060433)]⟩
def aFX:Row:=⟨[(0,0,iU 2767132655175459316),(0,4,iU 7881991909562764362),(8,0,iU 17853402738240792278)],
 [(0,0,iU 335114514466586329),(0,4,iU 622622259724323154),(8,0,iU 7174997710184244808)],
 [(0,0,iU 2275674601716742599),(0,4,iU 12458551827283060433),(8,0,iU 2434451355739278868)]⟩
def aJz:Row:=⟨[(0,8,iU 17853402738240792278),(16,0,iU 12691879768217242245)],
 [(0,0,1),(0,8,iU 7174997710184244808),(16,0,iU 15050033436942468185)],
 [(0,0,iU 4824954489184847634),(0,8,iU 2434451355739278868),(16,0,iU 2548378003630840658)]⟩
def aCo:Row:=⟨[(0,16,iU 12691879768217242245)],
 [(0,16,iU 15050033436942468185)],
 [(0,0,1),(0,16,iU 2548378003630840658)]⟩
private lemma eCj:minor aWn aFW aML=coJ:=by decide+kernel
private lemma i98:minor aWn aFW aFX=fjn:=by decide+kernel
private lemma i99:minor aWn aML aFX=fjo:=by decide+kernel
private lemma l7r:minor aML aFX aCo=(bow eLq):=by decide+kernel
private lemma l7s:minor aML aJz aCo=(bow eLr):=by decide+kernel
private lemma l7t:minor aFX aJz aCo=(bow (bow eCb)):=by decide+kernel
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
 ·have t:=btI η x y a h0 h1 h3
  rw[i98] at t
  exact t
 ·have t:=btI η x y a h0 h2 h3
  rw[i99] at t
  exact t
 ·have t:=btI η x y a h2 h3 h5
  rw[l7r,bGy,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=btI η x y a h2 h4 h5
  rw[l7s,bGy,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=btI η x y a h3 h4 h5
  rw[l7t,bGy,pow_eq_zero_iff (by decide),bGy,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.DE.utT
end _Merged_MinorJoint73
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.DE.utT
open Fq Polynomial
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(x y:F)
variable (q:F[X])(dq:q.natDegree<=2)(v:I->F)
 (hz:(∑ j,C (v j)*orb η q j)=0)
include dq hz
private lemma cLC:v (Sum.inl 0)=v (Sum.inr 0)*η (iU 1074522060908590840)+v (Sum.inr 1)*η (iU 387041488522666014)+v (Sum.inr 2)*η (iU 5045339243370053203):=by
 have h:=base η q dq v hz d0 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,foc,fod,foe,fof,fog,foh,foi,foj] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cLD:v (Sum.inl 1)=v (Sum.inr 0)*η (iU 9171667138452022502)+v (Sum.inr 1)*η (iU 8337153309588274670)+v (Sum.inr 2)*η (iU 8339226412449236583):=by
 have h:=base η q dq v hz d1 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fot,fov,fow,fox,foy,foz,foA,foB] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cMe:v (Sum.inl 2)=v (Sum.inr 0)*η (iU 7881991909562764362)+v (Sum.inr 1)*η (iU 622622259724323154)+v (Sum.inr 2)*η (iU 12458551827283060433):=by
 have h:=base η q dq v hz d2 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,foC,foD,foE,foF,foG,foH,foI,foJ] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cMf:v (Sum.inl 3)=v (Sum.inr 0)*η (iU 17853402738240792278)+v (Sum.inr 1)*η (iU 7174997710184244808)+v (Sum.inr 2)*η (iU 2434451355739278868):=by
 have h:=base η q dq v hz d3 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,foK,foL,foM,foN,foO,foP,foQ,foR] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma cMg:v (Sum.inl 4)=v (Sum.inr 0)*η (iU 12691879768217242245)+v (Sum.inr 1)*η (iU 15050033436942468185)+v (Sum.inr 2)*η (iU 2548378003630840658):=by
 have h:=base η q dq v hz d4 rfl
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,foS,foT,foU,foV,foW,foX,fnZ,fn0] at h
 simp only[map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
private lemma eA5:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aWn:=by
 have h:=a4F η q dq v hz d5 rfl 0
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fn1,fn2,fn3,fn4,fn5,fn6,fn7,fn8] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 0=(q.coeff 1^(2^9))^1:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 0=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 0=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cLC η q dq v hz] at h
 simp only[cond,aWn,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA6:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aFW:=by
 have h:=a4F η q dq v hz d6 rfl 1
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fo6,fo7,fo8,fo9,fpa,fpb,fpc,fpd] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 1=(q.coeff 2^(2^9))^1:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 1=(q.coeff 1^(2^9))^2:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 1=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 1=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cLC η q dq v hz,cLD η q dq v hz] at h
 simp only[cond,aFW,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma aW7:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aML:=by
 have h:=a4F η q dq v hz d7 rfl 2
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fpe,fpf,fpg,fph,fpi,fpj,fpk,fpl] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 2=(q.coeff 2^(2^9))^2:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 2=(q.coeff 1^(2^9))^4:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 2=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 2=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cLD η q dq v hz,cMe η q dq v hz] at h
 simp only[cond,aML,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA7:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aFX:=by
 have h:=a4F η q dq v hz d8 rfl 3
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fpm,fpn,fpo,fpp,fpq,fpr,fps,fpt] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 3=(q.coeff 2^(2^9))^4:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 3=(q.coeff 1^(2^9))^8:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 3=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 3=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cMe η q dq v hz,cMf η q dq v hz] at h
 simp only[cond,aFX,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA8:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aJz:=by
 have h:=a4F η q dq v hz d9 rfl 4
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fpv,fpw,fpx,fpy,fpz,fpA,fpB,fpC] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 4=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 4=(q.coeff 2^(2^9))^8:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 4=(q.coeff 1^(2^9))^16:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 4=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cMf η q dq v hz,cMg η q dq v hz] at h
 simp only[cond,aJz,amk,pow_zero,map_one,mul_one,add_zero]
 convert h using 1<;>ring
private lemma eA9:cond η (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) aCo:=by
 have h:=a4F η q dq v hz d10 rfl 5
 rw[Fintype.sum_sum_type,Fin.sum_univ_five,Fin.sum_univ_three,fok,fol,fom,fon,foo,fop,foq,fos] at h
 have a:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 0) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have b:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 1) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have c:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 2) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have d:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 3) 5=0:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 have e:offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inl 4) 5=(q.coeff 2^(2^9))^16:=by simp[offset,err,Fin.val_zero,Fin.val_one]
 simp only[a,b,c,d,e,show ∀ j:Fin 3,offset (q.coeff 1^(2^9)) (q.coeff 2^(2^9)) (Sum.inr j) 5=0 from fun _=>rfl,map_zero,map_one,mul_zero,mul_one,add_zero,zero_add] at h
 rw[cMg η q dq v hz] at h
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
 ·fin_cases j
  ·exact g0
  ·exact g1
  ·exact g2
omit dq hz in
lemma miu{S:Source F}{p:F[X]}
 (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
 (g:S.e.natDegree=0)(c:p.natDegree<=2):Pb S 128:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 have a:2^4*S.U.natDegree<=2^(7+7):=by omega
 have b:2^2*S.J.natDegree<=2^(7+7):=by omega
 change Frame S (2^9) 4096 _ _ _ at f
 obtain⟨q,dq,dv,du,zv,zu⟩:=normalize f g
 let u:=linear η Qm+q^(2^9)
 let v:=linear η Os+q
 apply cQh S (orbit 4 2 u v) 7 7
 ·rintro(i|i)
  ·exact((ueW η Qm).add ((u1C (dq.trans c)).ad4 9)).ad4 _
  ·exact((ueW η Os).add (u1C (dq.trans c))).ad4 _
 ·rintro(i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val<=4 by omega))).trans a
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
