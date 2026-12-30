import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.ExtraTilted71Part0
import ProximityPrize.SubmissionBinaryLower.TiltedRows69Part0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace win76
def cost76 (k:ℕ):ℕ:=
 uun (mult 16 7 12 k) 19-uun (mult 16 7 12 k-k) 17
lemma cost76_eq (k:ℕ):
  cost76 k=rankKerD (mult 16 7 12 k) 19-rankKerD (mult 16 7 12 k-k) 17:=by
 simp only[cost76,u8M]
lemma bound76 (k:ℕ):cost76 k<=15230:=by
 by_cases h:k<16
 .have b:(List.range 16).all (fun i=> decide (cost76 i<=15230))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp b k (List.mem_range.mpr h))
 .have e:mult 16 7 12 k=9:=by unfold mult;rw[if_neg (by decide),Nat.min_eq_right (by omega)]
  unfold cost76;rw[e,show 9-k=0 by omega]
  decide +kernel
private lemma fee76 (k T H:ℕ)(g:H<=T)(j:H<=197):
  localSize (mult 16 7 12 k) 19 1 T-localSize (mult 16 7 12 k-k) 17 1 (T-H) <=
   (cost76 k:ℤ)*(T+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
 let μ:=mult 16 7 12 k;let a:=rankKerD (μ-k) 17;have μmax:μ<=93:=mult_le 16 7 12 k (by decide)
 have f:a<=rankKerD 93 17:=
  u04 17 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 17
 have e:localMoment (μ-k) 17+a*H<=rankKerD 93 17*(197+19+2*93):=by
  have d:17+2*(μ-k)+H<=197+19+2*93:=by omega
  have b:=Nat.mul_le_mul f d;rw[Nat.mul_add] at b;exact (Nat.add_le_add_right L _).trans b
 have i:(cost76 k:ℤ)=(rankKerD μ 19:ℤ)-a:=by
  rw[cost76_eq];exact Nat.cast_sub ((u04 17 (Nat.sub_le μ k)).trans (uAHZ μ (by decide)))
 have c:(localMoment (μ-k) 17:ℤ)+a*H<=(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
  exact_mod_cast e
 have h:(0:ℤ)<=localMoment μ 19:=Int.natCast_nonneg _;change localSize μ 19 1 T-localSize (μ-k) 17 1 (T-H)<=_;unfold localSize;rw[i,Nat.cast_sub g];dsimp only[a] at c ⊢;simp only[Nat.cast_one,one_mul];nlinarith only[c,h]
lemma cover760 {u₀ u₁:I->K}(f:Model u₀ u₁)(a:mixed 1 f.F<=197)(t:(512:ℚ)/100<=(f.WF:ℚ)/wY)(b:(f.WF:ℚ)/wY<=519/100)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(e: ∀ z∈S,A<=(Az z).card)(c: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(o: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(h: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(m: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 have w:f.WF<=5442105:=by norm_num[wY] at b;exact_mod_cast (show (f.WF:ℚ)<=5442105 by linarith)
 have wl:5368704<=f.WF:=by norm_num[wY] at t;exact_mod_cast (show (5368704:ℚ)<=f.WF by linarith)
 let H:=mixed 1 f.F;have g:H<=350000000:=a.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have j:
   (∑ i,(localSize (mult 16 7 12 (f.k i)) 19 1 350000000 -
    localSize (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H))) <
   sourceSize wY 233567422 19 1 350000000-sourceSize wY (233567422-f.WF) 17 1 (350000000-H):=by
  have d:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (fee76 (f.k i) 350000000 H g a).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (bound76 (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at d;apply lt_of_le_of_lt d
  have v:udw wY (233567422-f.WF) 17<=udw wY (233567422-5368704) 17:=
   u9M.uACd wY 17 (by decide) (Nat.sub_le_sub_left wl _)
  have q:(0:ℤ)<=gMoment wY (233567422-f.WF) 17:=by positivity
  have p:((udw wY (233567422-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)<=
    (udw wY (233567422-5368704) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have r:(gMoment wY 233567422 19:ℤ)<=(udw wY 233567422 19:ℤ)*↑(233567422/(wY-1)):=by
   exact_mod_cast uAUF _ _
  have l:(N:ℤ)*(15230*((350000000:ℤ)+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233567422 19:ℤ)*(350000000+1)-(udw wY 233567422 19:ℤ)*↑(233567422/(wY-1))-
    (udw wY (233567422-5368704) 17:ℤ)*(350000000+1):=by
   rw[ubt.fmE_eq,ubt.fmE_eq,ubt.fmR_eq];decide +kernel
  unfold sourceSize;simp only[Nat.cast_one,one_mul,Nat.cast_ofNat];linarith only[l,q,p,r]
 obtain ⟨R,ne,rb,cap,zero⟩:=ukM.uBEr f 16 19 7 12 233567422 350000000 5442105
   (by decide) (by decide) w (by decide) a g
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left a _));decide)
   (by omega) j (by decide)
 refine le_trans (urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (e z hz) (c z hz) (o z hz) (h z hz))
  e (fun z hz i b=> by simpa only[pow_one] using c z hz i b) m) ?_
 decide +kernel
lemma cover761 {u₀ u₁:I->K}(f:Model u₀ u₁)(a:mixed 1 f.F<=197)(t:(519:ℚ)/100<=(f.WF:ℚ)/wY)(b:(f.WF:ℚ)/wY<=526/100)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(e: ∀ z∈S,A<=(Az z).card)(c: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(o: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(h: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(m: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 have w:f.WF<=5515505:=by norm_num[wY] at b;exact_mod_cast (show (f.WF:ℚ)<=5515505 by linarith)
 have wl:5442104<=f.WF:=by norm_num[wY] at t;exact_mod_cast (show (5442104:ℚ)<=f.WF by linarith)
 let H:=mixed 1 f.F;have g:H<=350000000:=a.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have j:
   (∑ i,(localSize (mult 16 7 12 (f.k i)) 19 1 350000000 -
    localSize (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H))) <
   sourceSize wY 233053622 19 1 350000000-sourceSize wY (233053622-f.WF) 17 1 (350000000-H):=by
  have d:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (fee76 (f.k i) 350000000 H g a).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (bound76 (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at d;apply lt_of_le_of_lt d
  have v:udw wY (233053622-f.WF) 17<=udw wY (233053622-5442104) 17:=
   u9M.uACd wY 17 (by decide) (Nat.sub_le_sub_left wl _)
  have q:(0:ℤ)<=gMoment wY (233053622-f.WF) 17:=by positivity
  have p:((udw wY (233053622-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)<=
    (udw wY (233053622-5442104) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have r:(gMoment wY 233053622 19:ℤ)<=(udw wY 233053622 19:ℤ)*↑(233053622/(wY-1)):=by
   exact_mod_cast uAUF _ _
  have l:(N:ℤ)*(15230*((350000000:ℤ)+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233053622 19:ℤ)*(350000000+1)-(udw wY 233053622 19:ℤ)*↑(233053622/(wY-1))-
    (udw wY (233053622-5442104) 17:ℤ)*(350000000+1):=by
   rw[ubt.fmE_eq,ubt.fmE_eq,ubt.fmR_eq];decide +kernel
  unfold sourceSize;simp only[Nat.cast_one,one_mul,Nat.cast_ofNat];linarith only[l,q,p,r]
 obtain ⟨R,ne,rb,cap,zero⟩:=ukM.uBEr f 16 19 7 12 233053622 350000000 5515505
   (by decide) (by decide) w (by decide) a g
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left a _));decide)
   (by omega) j (by decide)
 refine le_trans (urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (e z hz) (c z hz) (o z hz) (h z hz))
  e (fun z hz i b=> by simpa only[pow_one] using c z hz i b) m) ?_
 decide +kernel
lemma cover76 {u₀ u₁:I->K}(f:Model u₀ u₁)(e:mixed 1 f.F<=197)(k:(512:ℚ)/100<=(f.WF:ℚ)/wY)(j:(f.WF:ℚ)/wY<=526/100)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(d: ∀ z∈S,A<=(Az z).card)(b: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(h: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(a: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(g: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by rcases le_total ((f.WF:ℚ)/wY) (519/100) with c|c;{exact cover760 f e k c S P Az deg d b h a g};{exact cover761 f e c j S P Az deg d b h a g}
end win76
def recover77 (c:T2Cert):Bool:=
 window76 c || (
 c.d1 == 1 && c.d2 == 0 &&
  c.cLoNum == 2097148 && c.cLoDen == 1048575 && c.cHiNum == 300 && c.cHiDen == 100)
def Recovery {E:Type*} [Fintype E](WF:ℕ)(k:E->ℕ)(a:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u /\
  ∃ r:E->ℕ,∃ g:ℚ,l<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=u /\
  (dg:ℚ)<=g/\g<=top d2 dg d1 ((WF:ℚ)/wY)/\Profile d2 dg d1 ds mode k r a ((WF:ℚ)/wY) g) \/
 ((512:ℚ)/100<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=526/100) \/
 ((2097148:ℚ)/1048575<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=300/100/\T2Profile k a ((WF:ℚ)/wY))
lemma uDhZ {E:Type*} [Fintype E](c:T2Cert)(W_F d1 v:ℕ)(k:E->ℕ)(Az:Finset E)(f:recover77 c=true)(t:c.d1=d1)(j:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)(h:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)(n:A<=Az.card)(l:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1)(g:(∑ i:E,((2*k i-1-c.d1:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1):
  Recovery W_F k Az:=by
 simp only[recover77,Bool.or_eq_true_iff,window76,Bool.and_eq_true,beq_iff_eq] at f;rcases f with ⟨⟨⟨a,b⟩,d⟩,e⟩|f
 .refine Or.inr (Or.inl ⟨?_,?_⟩)
  .simpa only[a,b,Nat.cast_ofNat] using j
  .simpa only[d,e,Nat.cast_ofNat] using h
 have s:c.d1=1:=by clear*-f;tauto
 have r:c.cLoNum=2097148:=by clear*-f;tauto
 have q:c.cLoDen=1048575:=by clear*-f;tauto
 have p:c.cHiNum=300:=by clear*-f;tauto
 have o:c.cHiDen=100:=by clear*-f;tauto
 refine Or.inr (Or.inr ⟨?_,?_,⟨n,l,?_⟩⟩)
 .simpa only[r,q,Nat.cast_ofNat] using j
 .simpa only[p,o,Nat.cast_ofNat] using h
 .rw[s] at g
  have m:((W_F:ℚ)/(wY:ℚ)-1-((1:ℕ):ℚ))=(W_F:ℚ)/(wY:ℚ)-2:=by norm_num;ring
  simpa only[m] using g
lemma uDGk {E:Type*} [Fintype E](c:T3Cert)(W_F d2 dg d1:ℕ)(k v:E->ℕ)(Az:Finset E)(t:ℚ)(aj:recoveryRow c=true)(m:c.d2=d2)(g:c.dg=dg)(l:c.d1=d1)(x:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)(w:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)(ae:(dg:ℚ)<=t)(ad:t<=max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)))(ag: ∀ i,v i<=2*k i)(ai:A<=Az.card)(af:(∑ i∈Az,(v i:ℚ))<=t*(wY:ℚ))(ab:(∑ i∈Az,((2*k i-1-v i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-t)*(wY:ℚ)+1)(ac:(∑ i∈Az,((2*k i-2-v i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-t)*(wY:ℚ)+2)(aa:(∑ i:E,((ul8.charge d2 dg d1 (v i)):ℚ))<=(t-(dg:ℚ))*(wY:ℚ))(y:(∑ i:E,((2*k i-1-v i-(d1-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-t-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1)(z:(∑ i:E,((2*k i-2-v i-(d2-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-t-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2)(ah:c.hasDStar=true ->
   let ak:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:E,(uja c.mode c.dg ak (k i) (v i):ℚ)) <=
    ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(ak:ℚ))+(ak:ℚ)*t)*(wY:ℚ)):
  Recovery W_F k Az:=by
 simp only[recoveryRow,Bool.or_eq_true_iff] at aj;rcases aj with wi|aj
 .simp only[win3,Bool.and_eq_true,beq_iff_eq] at wi
  rcases wi with ⟨⟨⟨a,b⟩,d⟩,e⟩;refine Or.inr (Or.inl ⟨?_,?_⟩)
  .simpa only[a,b,Nat.cast_ofNat] using x
  .simpa only[d,e,Nat.cast_ofNat] using w
 rcases aj with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
 .simp only[uBDk,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=8388598:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=89:=by clear*-tag;tauto
  have p:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover0,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDl,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=11534323:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=11508:=by clear*-tag;tauto
  have p:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover1,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .exact w.trans (by norm_num[q,p])
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDw,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=10485748:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=74448821:=by clear*-tag;tauto
  have p:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover2,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD7,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=8:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=9:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=9437173:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=19:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover3,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEI,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=8:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=10485748:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=21:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover4,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBET,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=10485748:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=1075:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover5,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEX,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=8:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=9:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=9437173:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=9508:=by clear*-tag;tauto
  have p:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover6,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .exact w.trans (by norm_num[q,p])
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEY,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=6:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=8388598:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=17:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover7,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEZ,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=8388598:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=854:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover8,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEa,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,cover9,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDm,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=1254:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiK,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDn,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiL,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDo,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiM,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDp,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiN,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDq,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=8:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=10485748:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=21:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiO,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDr,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=10485748:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=10510:=by clear*-tag;tauto
  have p:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiP,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .exact w.trans (by norm_num[q,p])
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDs,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=4:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=5:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=6:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=6291448:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=151:=by clear*-tag;tauto
  have p:c.cHiDen=16:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiQ,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDt,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiR,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDu,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiS,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDv,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=25:=by clear*-tag;tauto
  have p:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiT,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDx,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=4:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=6:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=7:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=7340023:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=71:=by clear*-tag;tauto
  have p:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiW,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDy,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=11534323:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=577:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiX,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBDz,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=13631473:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=13200:=by clear*-tag;tauto
  have p:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiY,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .exact w.trans (by norm_num[q,p])
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD0,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=25:=by clear*-tag;tauto
  have r:c.cLoDen=2:=by clear*-tag;tauto
  have q:c.cHiNum=1261:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiZ,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD1,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=12582898:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=601:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBia,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD2,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=2:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=8388598:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=202:=by clear*-tag;tauto
  have p:c.cHiDen=25:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBib,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD3,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=10510:=by clear*-tag;tauto
  have r:c.cLoDen=1000:=by clear*-tag;tauto
  have q:c.cHiNum=263:=by clear*-tag;tauto
  have p:c.cHiDen=25:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBic,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD4,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=13200:=by clear*-tag;tauto
  have r:c.cLoDen=1000:=by clear*-tag;tauto
  have q:c.cHiNum=1321:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBid,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD5,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=2:=by clear*-tag;tauto
  have h:c.d1=6:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=8388598:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=403:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBie,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD6,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=2:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=202:=by clear*-tag;tauto
  have r:c.cLoDen=25:=by clear*-tag;tauto
  have q:c.cHiNum=809:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBif,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD8,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=12:=by clear*-tag;tauto
  have f:c.dg=12:=by clear*-tag;tauto
  have h:c.d1=13:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=14680048:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=701:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBig,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBD9,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=263:=by clear*-tag;tauto
  have r:c.cLoDen=25:=by clear*-tag;tauto
  have q:c.cHiNum=527:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBih,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEA,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=2:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=809:=by clear*-tag;tauto
  have r:c.cLoDen=100:=by clear*-tag;tauto
  have q:c.cHiNum=81:=by clear*-tag;tauto
  have p:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBii,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEB,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=601:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=1203:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBij,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEC,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=1321:=by clear*-tag;tauto
  have r:c.cLoDen=100:=by clear*-tag;tauto
  have q:c.cHiNum=661:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBik,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBED,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=1261:=by clear*-tag;tauto
  have r:c.cLoDen=100:=by clear*-tag;tauto
  have q:c.cHiNum=631:=by clear*-tag;tauto
  have p:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBil,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEE,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=2:=by clear*-tag;tauto
  have h:c.d1=6:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=403:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=812:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBim,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEF,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=6:=by clear*-tag;tauto
  have f:c.dg=2:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=81:=by clear*-tag;tauto
  have r:c.cLoDen=10:=by clear*-tag;tauto
  have q:c.cHiNum=1979:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBin,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEG,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=7:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=10485748:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=1979:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBio,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEH,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=527:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=74448821:=by clear*-tag;tauto
  have p:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBip,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEJ,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=13631473:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=80740271:=by clear*-tag;tauto
  have p:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiq,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEK,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=661:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=45088721:=by clear*-tag;tauto
  have p:c.cHiDen=2796200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBir,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEL,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=12:=by clear*-tag;tauto
  have f:c.dg=12:=by clear*-tag;tauto
  have h:c.d1=13:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=701:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=141:=by clear*-tag;tauto
  have p:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBis,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEM,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=12:=by clear*-tag;tauto
  have f:c.dg=12:=by clear*-tag;tauto
  have h:c.d1=13:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=141:=by clear*-tag;tauto
  have r:c.cLoDen=10:=by clear*-tag;tauto
  have q:c.cHiNum=47185871:=by clear*-tag;tauto
  have p:c.cHiDen=2796200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBit,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEN,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=577:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=26633801:=by clear*-tag;tauto
  have p:c.cHiDen=2236960:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiu,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEO,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=11:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=631:=by clear*-tag;tauto
  have r:c.cLoDen=50:=by clear*-tag;tauto
  have q:c.cHiNum=229637897:=by clear*-tag;tauto
  have p:c.cHiDen=16777200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiv,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEP,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=12:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=13:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=14680048:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=82837421:=by clear*-tag;tauto
  have p:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiw,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEQ,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=4:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=6:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=7:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=71:=by clear*-tag;tauto
  have r:c.cLoDen=10:=by clear*-tag;tauto
  have q:c.cHiNum=1979:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBix,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBER,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=4:=by clear*-tag;tauto
  have h:c.d1=8:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=21:=by clear*-tag;tauto
  have r:c.cLoDen=2:=by clear*-tag;tauto
  have q:c.cHiNum=1979:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiy,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBES,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=6:=by clear*-tag;tauto
  have h:c.d1=9:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have s:c.cLoNum=1203:=by clear*-tag;tauto
  have r:c.cLoDen=100:=by clear*-tag;tauto
  have q:c.cHiNum=1979:=by clear*-tag;tauto
  have p:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiz,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEU,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=10:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=13631473:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=45088721:=by clear*-tag;tauto
  have p:c.cHiDen=2796200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBi0,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEV,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=12:=by clear*-tag;tauto
  have f:c.dg=10:=by clear*-tag;tauto
  have h:c.d1=12:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=14680048:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=29569811:=by clear*-tag;tauto
  have p:c.cHiDen=2097150:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBi1,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 .simp only[uBEW,Bool.and_eq_true,beq_iff_eq] at tag
  have j:c.d2=8:=by clear*-tag;tauto
  have f:c.dg=8:=by clear*-tag;tauto
  have h:c.d1=10:=by clear*-tag;tauto
  have n:c.hasDStar=true:=by clear*-tag;tauto
  have o:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have s:c.cLoNum=11534323:=by clear*-tag;tauto
  have r:c.cLoDen=1048575:=by clear*-tag;tauto
  have q:c.cHiNum=23278361:=by clear*-tag;tauto
  have p:c.cHiDen=2097150:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBi2,v,t,?_,?_,?_,?_,?_⟩
  .simpa only[s,r,Nat.cast_ofNat] using x
  .simpa only[q,p,Nat.cast_ofNat] using w
  .simpa only[<-g,f,Nat.cast_ofNat] using ae
  .simpa only[<-m,<-g,<-l,j,f,h,top,Nat.cast_ofNat] using ad
  .refine ⟨ag,ai,af,ab,ac,?_,?_,?_,?_⟩
   .simpa only[<-m,<-g,<-l,j,f,h,Nat.cast_ofNat] using aa
   .simpa only[<-l,<-g,h,f] using y
   .simpa only[<-m,<-g,j,f] using z
   .have b:=ah n
    rw[f,o,mode] at b;simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace uhs
structure Window where
 lo : ℚ
 hi : ℚ
 W : ℕ
 T : ℕ
 cap : ℕ
 delta : ℚ
def usZ (k:ℕ):ℕ:=
 uun (mult 21 3 9 k) 8-uun (mult 21 3 9 k-k) 6
lemma uBOx (k:ℕ):
  usZ k=rankKerD (mult 21 3 9 k) 8-rankKerD (mult 21 3 9 k-k) 6:=by
 simp only[usZ,u8M]
private lemma uBOy (k:ℕ)(h:21<=k):usZ k=rankKerD 18 8:=by
 rw[uBOx];unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3<=k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def t2Rhs (k:ℕ)(a:Bool):ℕ:=
 2*fit a (2*k-1)+2*(2*k-1-1)
def uACL (k:ℕ)(a:Bool):Prop:=
 10000000000*usZ k+441*fit a 2<=35560000000000+441*t2Rhs k a
instance (k:ℕ) (hit:Bool):Decidable (uACL k hit):=
 inferInstanceAs (Decidable (_<=_))
def uBc0:Bool:=
 (List.range 22).all fun k=> decide (uACL k false) && decide (uACL k true)
private lemma uDhX:uBc0=true:=by decide +kernel
private lemma uDhY (k:ℕ)(c:Bool):uACL k c:=by
 have d (a:ℕ) (ha:a<=21):uACL a c:=by
  have h:=(List.all_eq_true.mp uDhX) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases c
  .exact of_decide_eq_true e.1
  .exact of_decide_eq_true e.2
 by_cases j:k<=21
 .exact d k j
 .have i:2*21-1<=2*k-1:=by omega
  have l:2*21-1-1<=2*k-1-1:=by omega
  have f {a b:ℕ} (h:a<=b):fit c a<=fit c b:=by cases c<;>simp[fit,h]
  have g:t2Rhs 21 c<=t2Rhs k c:=by
   unfold t2Rhs
   gcongr
   exact f i
  have h:=d 21 le_rfl;unfold uACL at h ⊢;rw[uBOy k (by omega),<- uBOy 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _)
def u8z (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def u5c (v:Window)(c:ℚ):ℚ:=
 v.delta+(35560000000000:ℚ)/(441*10000000000) +
  u8z c/((N:ℚ)*10000000000)
def u8y (v:Window)(c:ℚ):ℚ:=uwN.vquotLbQ v.W 2 21 8 c
private def t2Loss (v:Window) :ℕ:=
 udw wY v.W 8*(v.W/(wY-1))+N*rankKerD 45 6*(197+8+2*45)
def ul5 (v:Window) :ℕ:=(2*v.W+8*(v.cap-2*(wY-1)))/wY
def ukn (v:Window) :ℕ:=2*v.T+8*197
structure Checks (v : Window) : Prop where
 span : v.lo < v.hi
 positive : 0 < v.delta
 upper : v.hi*wY <= v.cap
 space : v.cap <= v.W
 globalCap : 197 + v.W/(wY-1) <= v.T
 localCap : 197 + (8+2*(21+(9-1)*3)) <= v.T
 load : v.W + 3*(v.cap-(wY-1)) < (2*21+(2*9-3)*3)*A
 cost : (t2Loss v:ℚ) <= v.delta*N*441*v.T
 endpoints : u5c v v.lo < u8y v v.lo /\ u5c v v.hi < u8y v v.hi
 price : max (ukn v:ℚ) (urM.uhQ 1 (ul5 v) (ukn v)) <= 5000000000000000000
 degree : ul5 v <= 99950
 height : ukn v < 2^192
private lemma uDha (v:Window)(a:Checks v) {E:Type*} [Fintype E] [DecidableEq E](n:Fintype.card E=N)(k:E->ℕ)(S:Finset E)(c:ℚ)(lo:v.lo<=c)(hi:c<=v.hi)(h:T2Profile k S c):
  v.delta+(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<u8y v c:=by
 classical
 let u (i:E):=t2Rhs (k i) (decide (i∈S));have d:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=> uDhY (k i) (decide (i∈S)))
 change (∑ i,(10000000000*usZ (k i)+441*fit (decide (i∈S)) 2)) <=
  (∑ i,(35560000000000+441*u i)) at d
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,sum_fit_eq,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at d
 have p:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))+441*(S.card:ℚ)*2 <=
   (N:ℚ)*35560000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,usZ (k i))+441*S.card*2 <=
   N*35560000000000+441*(∑ i,u i) by simpa only[mul_assoc] using d)
 have j:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,t2Rhs];simp only[Finset.sum_add_distrib,<- Finset.mul_sum,sum_fit_eq]
 have eq:=congrArg (fun m:ℕ=> (m:ℚ)) j
 push_cast at eq
 have o:(∑ i,(u i:ℚ))-(S.card:ℚ)*2<=u8z c:=by
  rw[eq];unfold u8z
  have g:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right g (by positivity:(0:ℚ)<=2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)<=2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)<=2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441) <=
   (35560000000000:ℚ)/(441*10000000000)+u8z c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ)) <=
    (N:ℚ)*35560000000000+441*u8z c:=by linarith only[p,o]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have f:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(usZ (k i):ℚ))*10000000000<=(N:ℚ)*35560000000000+441*u8z c)
  exact f.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-v.lo)/(v.hi-v.lo);have b:(0:ℚ)<v.hi-v.lo:=sub_pos.mpr a.span;have q:0<=t:=div_nonneg (sub_nonneg.mpr lo) b.le;have r:t<=1:=(div_le_one b).mpr (sub_le_sub_right hi _);have cl:c=(1-t)*(v.lo)+t*(v.hi):=by dsimp[t];field_simp[b.ne'];ring
 have l:u5c v c=(1-t)*u5c v (v.lo)+t*u5c v (v.hi):=by
  rw[cl];unfold u5c u8z;ring
 have sec:(1-t)*u8y v (v.lo)+t*u8y v (v.hi)<=u8y v c:=
  uwN.u9G v.W 2 21 8 (by decide) lo hi a.span
 have e:u5c v c<u8y v c:=by
  rw[l];exact (between q r a.endpoints.1 a.endpoints.2).trans_le sec
 unfold u5c at e;linarith only[e,un]
private lemma t2_fee (k T H:ℕ)(g:H<=T)(j:H<=197):
  localSize (mult 21 3 9 k) 8 1 T-localSize (mult 21 3 9 k-k) 6 1 (T-H) <=
   (usZ k:ℤ)*(T+1)+(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
 let μ:=mult 21 3 9 k;let a:=rankKerD (μ-k) 6;have μmax:μ<=45:=mult_le 21 3 9 k (by decide)
 have f:a<=rankKerD 45 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=local_cost (μ-k) 6
 have e:localMoment (μ-k) 6+a*H<=rankKerD 45 6*(197+8+2*45):=by
  have d:6+2*(μ-k)+H<=197+8+2*45:=by omega
  have b:=Nat.mul_le_mul f d;rw[Nat.mul_add] at b;exact (Nat.add_le_add_right L _).trans b
 have i:(usZ k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[uBOx];exact Nat.cast_sub ((u04 6 (Nat.sub_le μ k)).trans (uAHZ μ (by decide)))
 have c:(localMoment (μ-k) 6:ℤ)+a*H<=(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
  exact_mod_cast e
 have h:(0:ℤ)<=localMoment μ 8:=Int.natCast_nonneg _;change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)<=_;unfold localSize;rw[i,Nat.cast_sub g];dsimp only[a] at c ⊢;simp only[Nat.cast_one,one_mul];nlinarith only[c,h]
lemma uqv (v:Window)(b:Checks v) {u₀ u₁:I->K}(f:Model u₀ u₁)(d:mixed 1 f.F<=197)(S:Finset I)(lo:v.lo<=(f.WF:ℚ)/wY)(hi:(f.WF:ℚ)/wY<=v.hi)(y:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 v /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn v) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 have e:(0:ℚ)<wY:=by decide
 have ae:(f.WF:ℚ)<=v.cap:=by
  have h:=mul_le_mul_of_nonneg_right hi e.le;rw[div_mul_cancel₀ _ e.ne'] at h;exact h.trans b.upper
 have wf:f.WF<=v.cap:=by exact_mod_cast ae
 have ww:f.WF<=v.W:=wf.trans b.space;have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have ab:=uDha v b n f.k S ((f.WF:ℚ)/wY) lo hi y
 have g:=uwN.uAQA v.W 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ e.ne'])
 have hs:v.delta+(∑ i,(usZ (f.k i):ℚ))/((N:ℚ)*441) <
   ((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*441):=by
  change _<=((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*21*21) at g;rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at g
  exact ab.trans_le g
 have ht:mixed 1 f.F<=v.T:=d.trans ((Nat.le_add_right _ _).trans b.globalCap)
 have t:
   (∑ i,(localSize (mult 21 3 9 (f.k i)) 8 1 v.T -
    localSize (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-mixed 1 f.F))) <
   sourceSize wY v.W 8 1 v.T-sourceSize wY (v.W-f.WF) 6 1 (v.T-mixed 1 f.F):=by
  let H:=mixed 1 f.F;let V:ℤ:=(udw wY v.W 8:ℤ)-udw wY (v.W-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 9 (f.k i)) 8 1 v.T -
    localSize (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H))) <=
    (∑ i,(usZ (f.k i):ℤ))*((v.T:ℤ)+1)+(N:ℤ)*(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
   have o:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> t2_fee (f.k i) v.T H ht d)
   simp only[Finset.sum_add_distrib,<- Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at o;exact o
  have m:(∑ i,((localSize (mult 21 3 9 (f.k i)) 8 1 v.T -
    localSize (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H):ℤ):ℚ)) <=
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1) +
    (N:ℚ)*(rankKerD 45 6:ℚ)*((197+8+2*45:ℕ):ℚ):=by
   have r:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at r ⊢;nlinarith only[r]
  have gc:(gMoment wY v.W 8:ℚ)<=(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ):=by
   exact_mod_cast uAUF v.W 8
  have ac:(udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) <=
    (udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)<=H:=by positivity
   linarith
  have cm:(0:ℚ)<=(gMoment wY (v.W-f.WF) 6:ℚ):=by positivity
  have x:(t2Loss v:ℚ)<(v.delta)*N*441*((v.T:ℚ)+1):=by
   have aa:(0:ℚ)<(v.delta)*N*441:=by have:=b.positive;unfold N;positivity
   linarith only[b.cost,aa]
  have w:(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 45 6:ℚ)*((197+8+2*45:ℕ):ℚ)=(t2Loss v:ℚ):=by
   unfold t2Loss;push_cast;rfl
  have c:(v.delta)*N*441*((v.T:ℚ)+1) +
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1)<(V:ℚ)*((v.T:ℚ)+1):=by
   have l:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have p:=mul_lt_mul_of_pos_left hs l;rw[mul_add,mul_div_cancel₀ _ l.ne',mul_div_cancel₀ _ l.ne'] at p;have tp:(0:ℚ)<(v.T:ℚ)+1:=by positivity
   have q:=mul_lt_mul_of_pos_right p tp;dsimp only[V];push_cast at q ⊢;nlinarith only[q]
  have sc:((sourceSize wY v.W 8 1 v.T -
    sourceSize wY (v.W-f.WF) 6 1 (v.T-H):ℤ):ℚ) =
    (udw wY v.W 8:ℚ)*((v.T:ℚ)+1)-gMoment wY v.W 8 -
    ((udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) -
     gMoment wY (v.W-f.WF) 6):=by
   unfold sourceSize;have ad:H<=v.T:=ht
   push_cast [Nat.cast_sub ad]
   ring
  apply (Int.cast_lt (R:=ℚ)).mp;rw[sc]
  push_cast at m ⊢
  dsimp only[V] at c;push_cast at c
  nlinarith only[c,x,w,m,gc,ac,cm]
 have cg:v.W/(wY-1)<=v.T-mixed 1 f.F+1:=by
  have af:=b.globalCap;omega
 have cl:8+2*(21+(9-1)*3)<=v.T-mixed 1 f.F+1:=by have:=b.localCap;omega
 exact ukM.uBEr f 21 8 3 9 v.W v.T v.cap (by decide) (by decide)
  wf b.space d ht cg cl t b.load
lemma u4h (v:Window)(d:Checks v) {u₀ u₁:I->K}(f:Model u₀ u₁)(h:mixed 1 f.F<=197)(b:Finset I)(lo:v.lo<=(f.WF:ℚ)/wY)(hi:(f.WF:ℚ)/wY<=v.hi)(g:T2Profile f.k b ((f.WF:ℚ)/wY))(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(c: ∀ z∈S,A<=(Az z).card)(a: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(l: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(e: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(j: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=uqv v d f h b lo hi g;apply le_trans _ d.price
 exact urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=> zero z _ _ (deg z hz) (c z hz) (a z hz) (l z hz) (e z hz))
  c (fun z hz i hi=> by simpa only[pow_one] using a z hz i hi) j
def t78w0:Window:=⟨2097148/1048575,208/100,125072033,1020285241,2181036,5666612386789/0x68c2dbeb3100000⟩
private lemma t78k0:Checks t78w0:=by constructor <;> decide +kernel
def t78w1:Window:=⟨208/100,216/100,124820375,1020285241,2264922,5659215403195/0x68c2dbeb3100000⟩
private lemma t78k1:Checks t78w1:=by constructor <;> decide +kernel
def t78w2:Window:=⟨216/100,224/100,124568717,1020285241,2348808,2818491860615/0x34616df59880000⟩
private lemma t78k2:Checks t78w2:=by constructor <;> decide +kernel
def t78w3:Window:=⟨224/100,232/100,124317059,1020285241,2432694,2814854144225/0x34616df59880000⟩
private lemma t78k3:Checks t78w3:=by constructor <;> decide +kernel
def t78w4:Window:=⟨232/100,240/100,124065401,1020285241,2516580,2811216427835/0x34616df59880000⟩
private lemma t78k4:Checks t78w4:=by constructor <;> decide +kernel
def t78w5:Window:=⟨240/100,248/100,123813743,1020285241,2600466,2807578711445/0x34616df59880000⟩
private lemma t78k5:Checks t78w5:=by constructor <;> decide +kernel
def t78w6:Window:=⟨248/100,256/100,123562085,1016025174,2684352,1398322055117/0x1a14b8590980000⟩
private lemma t78k6:Checks t78w6:=by constructor <;> decide +kernel
def t78w7:Window:=⟨256/100,264/100,123310427,1016025174,2768238,0xa293fdd0305/0xd0a5c2c84c00000⟩
private lemma t78k7:Checks t78w7:=by constructor <;> decide +kernel
def t78w8:Window:=⟨264/100,272/100,123058769,1016025174,2852124,5578993165265/0x6852e1642600000⟩
private lemma t78k8:Checks t78w8:=by constructor <;> decide +kernel
def t78w9:Window:=⟨272/100,280/100,122807111,1016025174,2936010,0xa2297c28c3f/0xd0a5c2c84c00000⟩
private lemma t78k9:Checks t78w9:=by constructor <;> decide +kernel
def t78w10:Window:=⟨280/100,288/100,122555453,1016025174,3019896,2141332285/0xa4db77230000⟩
private lemma t78k10:Checks t78w10:=by constructor <;> decide +kernel
def t78w11:Window:=⟨288/100,296/100,122303795,1016025174,3103782,11405977839/966733352402944⟩
private lemma t78k11:Checks t78w11:=by constructor <;> decide +kernel
def t78w12:Window:=⟨296/100,300/100,122177966,1011800534,3145725,45408124631/0xd9ffa64f00000⟩
private lemma t78k12:Checks t78w12:=by constructor <;> decide +kernel
end uhs
namespace T78P0
def ul5:=uhs.ul5 uhs.t78w0
def ukn:=uhs.ukn uhs.t78w0
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k0.price,uhs.t78k0.degree,uhs.t78k0.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(2097148:ℚ)/1048575<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=208/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k0 f c S e d b
end T78P0
namespace T78P1
def ul5:=uhs.ul5 uhs.t78w1
def ukn:=uhs.ukn uhs.t78w1
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k1.price,uhs.t78k1.degree,uhs.t78k1.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(208:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=216/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k1 f c S e d b
end T78P1
namespace T78P2
def ul5:=uhs.ul5 uhs.t78w2
def ukn:=uhs.ukn uhs.t78w2
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k2.price,uhs.t78k2.degree,uhs.t78k2.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(216:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=224/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k2 f c S e d b
end T78P2
namespace T78P3
def ul5:=uhs.ul5 uhs.t78w3
def ukn:=uhs.ukn uhs.t78w3
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k3.price,uhs.t78k3.degree,uhs.t78k3.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(224:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=232/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k3 f c S e d b
end T78P3
namespace T78P4
def ul5:=uhs.ul5 uhs.t78w4
def ukn:=uhs.ukn uhs.t78w4
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k4.price,uhs.t78k4.degree,uhs.t78k4.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(232:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=240/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k4 f c S e d b
end T78P4
namespace T78P5
def ul5:=uhs.ul5 uhs.t78w5
def ukn:=uhs.ukn uhs.t78w5
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k5.price,uhs.t78k5.degree,uhs.t78k5.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(240:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=248/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k5 f c S e d b
end T78P5
namespace T78P6
def ul5:=uhs.ul5 uhs.t78w6
def ukn:=uhs.ukn uhs.t78w6
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k6.price,uhs.t78k6.degree,uhs.t78k6.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(248:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=256/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k6 f c S e d b
end T78P6
namespace T78P7
def ul5:=uhs.ul5 uhs.t78w7
def ukn:=uhs.ukn uhs.t78w7
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k7.price,uhs.t78k7.degree,uhs.t78k7.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(256:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=264/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k7 f c S e d b
end T78P7
namespace T78P8
def ul5:=uhs.ul5 uhs.t78w8
def ukn:=uhs.ukn uhs.t78w8
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k8.price,uhs.t78k8.degree,uhs.t78k8.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(264:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=272/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k8 f c S e d b
end T78P8
namespace T78P9
def ul5:=uhs.ul5 uhs.t78w9
def ukn:=uhs.ukn uhs.t78w9
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k9.price,uhs.t78k9.degree,uhs.t78k9.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(272:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=280/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k9 f c S e d b
end T78P9
namespace T78P10
def ul5:=uhs.ul5 uhs.t78w10
def ukn:=uhs.ukn uhs.t78w10
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k10.price,uhs.t78k10.degree,uhs.t78k10.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(280:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=288/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k10 f c S e d b
end T78P10
namespace T78P11
def ul5:=uhs.ul5 uhs.t78w11
def ukn:=uhs.ukn uhs.t78w11
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k11.price,uhs.t78k11.degree,uhs.t78k11.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(288:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=296/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k11 f c S e d b
end T78P11
namespace T78P12
def ul5:=uhs.ul5 uhs.t78w12
def ukn:=uhs.ukn uhs.t78w12
lemma usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000 /\
  ul5<=99950/\ukn<2^192 :=
 ⟨uhs.t78k12.price,uhs.t78k12.degree,uhs.t78k12.height⟩
lemma uqv {u₀ u₁:I->K}(f:Model u₀ u₁)(c:mixed 1 f.F<=197)(S:Finset I)(e:(296:ℚ)/100<=(f.WF:ℚ)/wY)(d:(f.WF:ℚ)/wY<=300/100)(b:T2Profile f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY→A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.t78k12 f c S e d b
end T78P12
lemma u4h {u₀ u₁:I->K}(f:Model u₀ u₁)(g:mixed 1 f.F<=197)(a:Finset I)(m:(2097148:ℚ)/1048575<=(f.WF:ℚ)/wY)(l:(f.WF:ℚ)/wY<=300/100)(d:T2Profile f.k a ((f.WF:ℚ)/wY))(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(e: ∀ z∈S,A<=(Az z).card)(c: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(j: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(b: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(h: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by rcases le_total ((f.WF:ℚ)/wY) (208/100) with cut0 | cut0;{exact uhs.u4h _ uhs.t78k0 f g a m cut0 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (216/100) with cut1 | cut1;{exact uhs.u4h _ uhs.t78k1 f g a cut0 cut1 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (224/100) with cut2 | cut2;{exact uhs.u4h _ uhs.t78k2 f g a cut1 cut2 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (232/100) with cut3 | cut3;{exact uhs.u4h _ uhs.t78k3 f g a cut2 cut3 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (240/100) with cut4 | cut4;{exact uhs.u4h _ uhs.t78k4 f g a cut3 cut4 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (248/100) with cut5 | cut5;{exact uhs.u4h _ uhs.t78k5 f g a cut4 cut5 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (256/100) with cut6 | cut6;{exact uhs.u4h _ uhs.t78k6 f g a cut5 cut6 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (264/100) with cut7 | cut7;{exact uhs.u4h _ uhs.t78k7 f g a cut6 cut7 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (272/100) with cut8 | cut8;{exact uhs.u4h _ uhs.t78k8 f g a cut7 cut8 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (280/100) with cut9 | cut9;{exact uhs.u4h _ uhs.t78k9 f g a cut8 cut9 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (288/100) with cut10 | cut10;{exact uhs.u4h _ uhs.t78k10 f g a cut9 cut10 d S P Az deg e c j b h};rcases le_total ((f.WF:ℚ)/wY) (296/100) with cut11 | cut11;{exact uhs.u4h _ uhs.t78k11 f g a cut10 cut11 d S P Az deg e c j b h};exact uhs.u4h _ uhs.t78k12 f g a cut11 l d S P Az deg e c j b h
