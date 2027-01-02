import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
import ProximityPrize.SubmissionBinaryLower.ExtraTilted71Part0
import ProximityPrize.SubmissionBinaryLower.TiltedRows69Part0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult azh)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK unw Sf uck ucK
open ukq (akE)
open up4 (Model)
open ukM (A mult azh)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace c1r
def a5R(k:ℕ):ℕ:=
 uun (mult 16 7 12 k) 19-uun (mult 16 7 12 k-k) 17
lemma fQn(k:ℕ):
  a5R k=rankKerD (mult 16 7 12 k) 19-rankKerD (mult 16 7 12 k-k) 17:=by
 simp only[a5R,u8M]
lemma cvu(k:ℕ):a5R k<=15230:=by
 by_cases h:k<16
 ·have b:(List.range 16).all (fun i=>decide (a5R i<=15230))=true:=by decide+kernel
  exact of_decide_eq_true (List.all_eq_true.mp b k (List.mem_range.mpr h))
 ·have e:mult 16 7 12 k=9:=by unfold mult;rw[if_neg (by decide),Nat.min_eq_right (by omega)]
  unfold a5R
  rw[e,show 9-k=0 by omega]
  decide+kernel
private lemma dLP(k T H:ℕ)(g:H<=T)(l:H<=197):
  acu (mult 16 7 12 k) 19 1 T-acu (mult 16 7 12 k-k) 17 1 (T-H) <=
   (a5R k:ℤ)*(T+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
 let μ:=mult 16 7 12 k
 let a:=rankKerD (μ-k) 17
 have μmax:μ<=93:=azh 16 7 12 k (by decide)
 have f:a<=rankKerD 93 17:=
  u04 17 ((Nat.sub_le μ k).trans μmax)
 have L:=ctK (μ-k) 17
 have e:tH (μ-k) 17+a*H<=rankKerD 93 17*(197+19+2*93):=by
  have c:17+2*(μ-k)+H<=197+19+2*93:=by omega
  have b:=Nat.mul_le_mul f c
  rw[Nat.mul_add] at b
  exact(Nat.add_le_add_right L _).trans b
 have j:(a5R k:ℤ)=(rankKerD μ 19:ℤ)-a:=by
  rw[fQn]
  exact Nat.cast_sub ((u04 17 (Nat.sub_le μ k)).trans (cpu μ (by decide)))
 have d:(tH (μ-k) 17:ℤ)+a*H<=(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
  exact_mod_cast e
 have h:(0:ℤ)<=tH μ 19:=Int.natCast_nonneg _
 change acu μ 19 1 T-acu (μ-k) 17 1 (T-H)<=_
 unfold acu
 rw[j,Nat.cast_sub g]
 dsimp only[a] at d ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[d,h]
private lemma in9{c d:I->K}(f:Model c d)(b:mixed 1 f.F<=197)
  (x:(5015:ℚ)/1000<=(f.WF:ℚ)/wY)(p:(f.WF:ℚ)/wY<=513/100)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)(j: ∀ z∈S,A<=(Az z).card)
  (a: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=c i+z*d i)
  (q: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (e: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(o: ∀ z∈S,ufs c d (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 have y:f.WF<=5379190:=by norm_num[wY] at p;exact_mod_cast (show (f.WF:ℚ)<=5379190 by linarith)
 have B:5258603<=f.WF:=by norm_num[wY] at x;exact_mod_cast (show (5258603:ℚ)<=f.WF by linarith)
 let H:=mixed 1 f.F
 have r:H<=350000000:=b.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have g:
   (∑ i,(acu (mult 16 7 12 (f.k i)) 19 1 350000000 -
    acu (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H))) <
   agu wY 233965046 19 1 350000000-agu wY (233965046-f.WF) 17 1 (350000000-H):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (dLP (f.k i) 350000000 H r b).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (cvu (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at h
  apply lt_of_le_of_lt h
  have v:udw wY (233965046-f.WF) 17<=udw wY (233965046-5258603) 17:=
   u9M.bNf wY 17 (by decide) (Nat.sub_le_sub_left B _)
  have u:(0:ℤ)<=aoK wY (233965046-f.WF) 17:=by positivity
  have t:((udw wY (233965046-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)<=
    (udw wY (233965046-5258603) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have w:(aoK wY 233965046 19:ℤ)<=(udw wY 233965046 19:ℤ)*↑(233965046/(wY-1)):=by
   exact_mod_cast b92 _ _
  have m:(N:ℤ)*(15230*((350000000:ℤ)+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233965046 19:ℤ)*(350000000+1)-(udw wY 233965046 19:ℤ)*↑(233965046/(wY-1))-
    (udw wY (233965046-5258603) 17:ℤ)*(350000000+1):=by
   rw[lK.aue,lK.aue,lK.bAF]
   decide+kernel
  unfold agu
  simp only[Nat.cast_one,one_mul,Nat.cast_ofNat]
  linarith only[m,u,t,w]
 obtain⟨R,ne,rb,cap,zero⟩:=ukM.cNu f 16 19 7 12 233965046 350000000 5379190
   (by decide) (by decide) y (by decide) b r
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left b _));decide)
   (by omega) g (by decide)
 refine le_trans (urM.un4 c d 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z l=>zero z _ _ (deg z l) (j z l) (a z l) (q z l) (e z l))
  j (fun z l i p=>by simpa only[pow_one] using a z l i p) o) ?_
 decide+kernel
private lemma ikG{c d:I->K}(f:Model c d)(b:mixed 1 f.F<=197)
  (x:(513:ℚ)/100<=(f.WF:ℚ)/wY)(p:(f.WF:ℚ)/wY<=526/100)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)(j: ∀ z∈S,A<=(Az z).card)
  (a: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=c i+z*d i)
  (q: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (e: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(o: ∀ z∈S,ufs c d (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 have y:f.WF<=5515505:=by norm_num[wY] at p;exact_mod_cast (show (f.WF:ℚ)<=5515505 by linarith)
 have B:5379189<=f.WF:=by norm_num[wY] at x;exact_mod_cast (show (5379189:ℚ)<=f.WF by linarith)
 let H:=mixed 1 f.F
 have r:H<=350000000:=b.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have g:
   (∑ i,(acu (mult 16 7 12 (f.k i)) 19 1 350000000 -
    acu (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H))) <
   agu wY 233010841 19 1 350000000-agu wY (233010841-f.WF) 17 1 (350000000-H):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (dLP (f.k i) 350000000 H r b).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (cvu (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at h
  apply lt_of_le_of_lt h
  have v:udw wY (233010841-f.WF) 17<=udw wY (233010841-5379189) 17:=
   u9M.bNf wY 17 (by decide) (Nat.sub_le_sub_left B _)
  have u:(0:ℤ)<=aoK wY (233010841-f.WF) 17:=by positivity
  have t:((udw wY (233010841-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)<=
    (udw wY (233010841-5379189) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have w:(aoK wY 233010841 19:ℤ)<=(udw wY 233010841 19:ℤ)*↑(233010841/(wY-1)):=by
   exact_mod_cast b92 _ _
  have m:(N:ℤ)*(15230*((350000000:ℤ)+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233010841 19:ℤ)*(350000000+1)-(udw wY 233010841 19:ℤ)*↑(233010841/(wY-1))-
    (udw wY (233010841-5379189) 17:ℤ)*(350000000+1):=by
   rw[lK.aue,lK.aue,lK.bAF]
   decide+kernel
  unfold agu
  simp only[Nat.cast_one,one_mul,Nat.cast_ofNat]
  linarith only[m,u,t,w]
 obtain⟨R,ne,rb,cap,zero⟩:=ukM.cNu f 16 19 7 12 233010841 350000000 5515505
   (by decide) (by decide) y (by decide) b r
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left b _));decide)
   (by omega) g (by decide)
 refine le_trans (urM.un4 c d 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z l=>zero z _ _ (deg z l) (j z l) (a z l) (q z l) (e z l))
  j (fun z l i p=>by simpa only[pow_one] using a z l i p) o) ?_
 decide+kernel
lemma iVK{c d:I->K}(f:Model c d)(g:mixed 1 f.F<=197)
  (m:(5015:ℚ)/1000<=(f.WF:ℚ)/wY)(l:(f.WF:ℚ)/wY<=526/100)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)(e: ∀ z∈S,A<=(Az z).card)
  (b: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=c i+z*d i)
  (k: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (a: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(j: ∀ z∈S,ufs c d (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 rcases le_total ((f.WF:ℚ)/wY) (513/100) with h|h
 ·exact in9 f g m h S P Az deg e b k a j
 ·exact ikG f g h l S P Az deg e b k a j
end c1r
def dyT(c:avh):Bool:=
 fUE c || (
 c.d1 == 1 && c.d2 == 0 &&
  c.cLoNum == 2097148 && c.cLoDen == 1048575 && c.cHiNum == 3 && c.cHiDen == 1)
def dy7{E:Type*} [Fintype E](WF:ℕ)(k:E->ℕ)(a:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ)(l u:ℚ),sV d2 dg d1 ds mode l u /\
  ∃ r:E->ℕ,∃ g:ℚ,l<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=u /\
  (dg:ℚ)<=g/\g<=top d2 dg d1 ((WF:ℚ)/wY)/\Profile d2 dg d1 ds mode k r a ((WF:ℚ)/wY) g) \/
 ((5015:ℚ)/1000<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=526/100) \/
 ((2097148:ℚ)/1048575<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=3/1/\cQw k a ((WF:ℚ)/wY))
lemma mKN{E:Type*} [Fintype E](c:avh)(W_F d1 d2:ℕ)
  (k:E->ℕ)(Az:Finset E)
  (f:dyT c=true)
  (s:c.d1=d1)
  (j:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)
  (h:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)
  (n:A<=Az.card)
  (l:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1)
  (g:(∑ i:E,((2*k i-1-c.d1:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1):
  dy7 W_F k Az:=by
 simp only[dyT,Bool.or_eq_true_iff,fUE,Bool.and_eq_true,beq_iff_eq] at f
 rcases f with ⟨⟨⟨a,b⟩,d⟩,e⟩|f
 ·refine Or.inr (Or.inl ⟨?_,?_⟩)
  ·simpa only[a,b,Nat.cast_ofNat] using j
  ·simpa only[d,e,Nat.cast_ofNat] using h
 have t:c.d1=1:=by clear*-f;tauto
 have r:c.cLoNum=2097148:=by clear*-f;tauto
 have q:c.cLoDen=1048575:=by clear*-f;tauto
 have p:c.cHiNum=3:=by clear*-f;tauto
 have o:c.cHiDen=1:=by clear*-f;tauto
 refine Or.inr (Or.inr ⟨?_, ?_,⟨n,l, ?_⟩⟩)
 ·simpa only[r,q,Nat.cast_ofNat] using j
 ·simpa only[p,o,Nat.cast_ofNat,Nat.cast_one] using h
 ·rw[t] at g
  have m:((W_F:ℚ)/(wY:ℚ)-1-((1:ℕ):ℚ))=(W_F:ℚ)/(wY:ℚ)-2:=by norm_num;ring
  simpa only[m] using g
lemma mjM{E:Type*} [Fintype E](c:aej)(W_F d2 dg d1:ℕ)
  (k N:E->ℕ)(Az:Finset E)(x:ℚ)
  (O:dxh c=true)
  (l:c.d2=d2)(g:c.dg=dg)(j:c.d1=d1)
  (z:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)
  (y:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)
  (u:(dg:ℚ)<=x)
  (t:x<=max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (w: ∀ i,N i<=2*k i)(M:A<=Az.card)
  (v:(∑ i∈Az,(N i:ℚ))<=x*(wY:ℚ))
  (q:(∑ i∈Az,((2*k i-1-N i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-x)*(wY:ℚ)+1)
  (r:(∑ i∈Az,((2*k i-2-N i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-x)*(wY:ℚ)+2)
  (o:(∑ i:E,((ul8.charge d2 dg d1 (N i)):ℚ))<=(x-(dg:ℚ))*(wY:ℚ))
  (m:(∑ i:E,((2*k i-1-N i-(d1-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-x-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1)
  (n:(∑ i:E,((2*k i-2-N i-(d2-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-x-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2)
  (L:c.hasDStar=true ->
   let P:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:E,(uja c.mode c.dg P (k i) (N i):ℚ)) <=
    ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(P:ℚ))+(P:ℚ)*x)*(wY:ℚ)):
  dy7 W_F k Az:=by
 simp only[dxh,Bool.or_eq_true_iff] at O
 rcases O with Q|O
 ·simp only[hWP,Bool.and_eq_true,beq_iff_eq] at Q
  rcases Q with ⟨⟨⟨a,b⟩,d⟩,e⟩
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  ·simpa only[a,b,Nat.cast_ofNat] using z
  ·simpa only[d,e,Nat.cast_ofNat] using y
 rcases O with f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f | f
 ·simp only[hPS,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=8388598:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=89:=by clear*-f;tauto
  have D:c.cHiDen=10:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i5Y,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPV,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=11:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=11534323:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=11508:=by clear*-f;tauto
  have D:c.cHiDen=1000:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i5Z,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·exact y.trans (by norm_num[G,D])
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQb,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=10485748:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=74448821:=by clear*-f;tauto
  have D:c.cHiDen=4194300:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i50,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPG,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=8:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=9:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=9437173:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=19:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i51,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQy,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=8:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=10485748:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=21:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i52,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQK,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=10485748:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=268:=by clear*-f;tauto
  have D:c.cHiDen=25:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i53,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQO,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=8:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=9:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=9437173:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=9508:=by clear*-f;tauto
  have D:c.cHiDen=1000:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i54,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·exact y.trans (by norm_num[G,D])
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQP,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=6:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=8388598:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=17:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i55,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQQ,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=8388598:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=8519:=by clear*-f;tauto
  have D:c.cHiDen=1000:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i56,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQR,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,i57,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPW,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=1253:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsC,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPX,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsD,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPY,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsE,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPZ,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsF,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hP4,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=8:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=10485748:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=21:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsG,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hP5,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=10485748:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=10510:=by clear*-f;tauto
  have D:c.cHiDen=1000:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsH,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·exact y.trans (by norm_num[G,D])
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hP6,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=4:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=5:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=6:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=6291448:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=151:=by clear*-f;tauto
  have D:c.cHiDen=16:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsI,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hP8,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsJ,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hP9,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsK,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQa,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=25:=by clear*-f;tauto
  have D:c.cHiDen=2:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsL,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQc,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=4:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=6:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=7:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=7340023:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=71:=by clear*-f;tauto
  have D:c.cHiDen=10:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsO,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQd,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=11:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=11534323:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=577:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsP,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQf,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=13:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=13631473:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=13200:=by clear*-f;tauto
  have D:c.cHiDen=1000:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsQ,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·exact y.trans (by norm_num[G,D])
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPz,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=25:=by clear*-f;tauto
  have H:c.cLoDen=2:=by clear*-f;tauto
  have G:c.cHiNum=1261:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsR,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPA,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=12582898:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=601:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsS,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPB,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=2:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=8388598:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=202:=by clear*-f;tauto
  have D:c.cHiDen=25:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsT,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPC,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=10510:=by clear*-f;tauto
  have H:c.cLoDen=1000:=by clear*-f;tauto
  have G:c.cHiNum=263:=by clear*-f;tauto
  have D:c.cHiDen=25:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsU,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPD,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=13:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=13200:=by clear*-f;tauto
  have H:c.cLoDen=1000:=by clear*-f;tauto
  have G:c.cHiNum=1321:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsV,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPE,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=2:=by clear*-f;tauto
  have B:c.d1=6:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=8388598:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=403:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsW,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPF,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=2:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=202:=by clear*-f;tauto
  have H:c.cLoDen=25:=by clear*-f;tauto
  have G:c.cHiNum=809:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsX,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPH,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=12:=by clear*-f;tauto
  have p:c.dg=12:=by clear*-f;tauto
  have B:c.d1=13:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=14:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=14680048:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=701:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsY,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hPI,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=263:=by clear*-f;tauto
  have H:c.cLoDen=25:=by clear*-f;tauto
  have G:c.cHiNum=527:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsZ,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQq,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=2:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=809:=by clear*-f;tauto
  have H:c.cLoDen=100:=by clear*-f;tauto
  have G:c.cHiNum=81:=by clear*-f;tauto
  have D:c.cHiDen=10:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls0,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQr,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=601:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=1203:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls1,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQs,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=13:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=1321:=by clear*-f;tauto
  have H:c.cLoDen=100:=by clear*-f;tauto
  have G:c.cHiNum=661:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls2,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQt,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=1261:=by clear*-f;tauto
  have H:c.cLoDen=100:=by clear*-f;tauto
  have G:c.cHiNum=631:=by clear*-f;tauto
  have D:c.cHiDen=50:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls3,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQu,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=2:=by clear*-f;tauto
  have B:c.d1=6:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=403:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=8138:=by clear*-f;tauto
  have D:c.cHiDen=1000:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls4,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQv,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=6:=by clear*-f;tauto
  have p:c.dg=2:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=8:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=81:=by clear*-f;tauto
  have H:c.cLoDen=10:=by clear*-f;tauto
  have G:c.cHiNum=1979:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls5,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQw,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=7:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=10485748:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=1979:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls6,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQx,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=527:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=74448821:=by clear*-f;tauto
  have D:c.cHiDen=4194300:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls7,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQz,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=13:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=13631473:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=80740271:=by clear*-f;tauto
  have D:c.cHiDen=4194300:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls8,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQA,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=13:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=661:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=45088721:=by clear*-f;tauto
  have D:c.cHiDen=2796200:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ls9,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQC,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=12:=by clear*-f;tauto
  have p:c.dg=12:=by clear*-f;tauto
  have B:c.d1=13:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=14:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=701:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=141:=by clear*-f;tauto
  have D:c.cHiDen=10:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lta,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQD,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=12:=by clear*-f;tauto
  have p:c.dg=12:=by clear*-f;tauto
  have B:c.d1=13:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=14:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=141:=by clear*-f;tauto
  have H:c.cLoDen=10:=by clear*-f;tauto
  have G:c.cHiNum=47185871:=by clear*-f;tauto
  have D:c.cHiDen=2796200:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ltb,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQE,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=11:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=577:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=26633801:=by clear*-f;tauto
  have D:c.cHiDen=2236960:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ltc,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQF,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=11:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=631:=by clear*-f;tauto
  have H:c.cLoDen=50:=by clear*-f;tauto
  have G:c.cHiNum=229637897:=by clear*-f;tauto
  have D:c.cHiDen=16777200:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ltd,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQG,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=12:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=13:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=14:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=14680048:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=82837421:=by clear*-f;tauto
  have D:c.cHiDen=4194300:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lte,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQH,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=4:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=6:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=7:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=71:=by clear*-f;tauto
  have H:c.cLoDen=10:=by clear*-f;tauto
  have G:c.cHiNum=1979:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ltf,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQI,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=4:=by clear*-f;tauto
  have B:c.d1=8:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=10:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=21:=by clear*-f;tauto
  have H:c.cLoDen=2:=by clear*-f;tauto
  have G:c.cHiNum=1979:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,ltg,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQJ,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=6:=by clear*-f;tauto
  have B:c.d1=9:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=12:=by clear*-f;tauto
  have mode:c.mode=0:=by clear*-f;tauto
  have J:c.cLoNum=1203:=by clear*-f;tauto
  have H:c.cLoDen=100:=by clear*-f;tauto
  have G:c.cHiNum=1979:=by clear*-f;tauto
  have D:c.cHiDen=100:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lth,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQL,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=10:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=13:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=13631473:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=45088721:=by clear*-f;tauto
  have D:c.cHiDen=2796200:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsj,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQM,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=12:=by clear*-f;tauto
  have p:c.dg=10:=by clear*-f;tauto
  have B:c.d1=12:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=14:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=14680048:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=29569811:=by clear*-f;tauto
  have D:c.cHiDen=2097150:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsk,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[hQN,Bool.and_eq_true,beq_iff_eq] at f
  have C:c.d2=8:=by clear*-f;tauto
  have p:c.dg=8:=by clear*-f;tauto
  have B:c.d1=10:=by clear*-f;tauto
  have h:c.hasDStar=true:=by clear*-f;tauto
  have s:c.dStar=11:=by clear*-f;tauto
  have mode:c.mode=1:=by clear*-f;tauto
  have J:c.cLoNum=11534323:=by clear*-f;tauto
  have H:c.cLoDen=1048575:=by clear*-f;tauto
  have G:c.cHiNum=23278361:=by clear*-f;tauto
  have D:c.cHiDen=2097150:=by clear*-f;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,lsl,N,x,?_,?_,?_,?_,?_⟩
  ·simpa only[J,H,Nat.cast_ofNat] using z
  ·simpa only[G,D,Nat.cast_ofNat] using y
  ·simpa only[<-g,p,Nat.cast_ofNat] using u
  ·simpa only[<-l,<-g,<-j,C,p,B,top,Nat.cast_ofNat] using t
  ·refine⟨w,M,v,q,r,?_,?_,?_,?_⟩
   ·simpa only[<-l,<-g,<-j,C,p,B,Nat.cast_ofNat] using o
   ·simpa only[<-j,<-g,B,p] using m
   ·simpa only[<-l,<-g,C,p] using n
   ·have b:=L h
    rw[p,s,mode] at b
    simpa only[Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace uhs
structure asN where
 lo:ℚ
 hi:ℚ
 W:ℕ
 T:ℕ
 cap:ℕ
 delta:ℚ
def usZ(k:ℕ):ℕ:=
 uun (mult 21 3 9 k) 8-uun (mult 21 3 9 k-k) 6
lemma hTu(k:ℕ):
  usZ k=rankKerD (mult 21 3 9 k) 8-rankKerD (mult 21 3 9 k-k) 6:=by
 simp only[usZ,u8M]
private lemma hTv(k:ℕ)(h:21<=k):usZ k=rankKerD 18 8:=by
 rw[hTu]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3<=k)]
 have a:rankKerD 0 6=0:=by decide
 rw[a,Nat.sub_zero]
def cBR(k:ℕ)(a:Bool):ℕ:=
 2*fit a (2*k-1)+2*(2*k-1-1)
def cMl(k:ℕ)(a:Bool):Prop:=
 10000000000*usZ k+441*fit a 2<=35560000000000+441*cBR k a
instance (k:ℕ)(hit:Bool):Decidable (cMl k hit):=
 inferInstanceAs (Decidable (_<=_))
def ln3:Bool:=
 (List.range 22).all fun k=>decide (cMl k false) && decide (cMl k true)
private lemma mKL:ln3=true:=by decide+kernel
private lemma mKM(k:ℕ)(d:Bool):cMl k d:=by
 have c (a:ℕ)(ha:a<=21):cMl a d:=by
  have h:=(List.all_eq_true.mp mKL) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases d
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases l:k<=21
 ·exact c k l
 ·have j:2*21-1<=2*k-1:=by omega
  have m:2*21-1-1<=2*k-1-1:=by omega
  have f {a b:ℕ}(h:a<=b):fit d a<=fit d b:=by cases d<;>simp[fit,h]
  have g:cBR 21 d<=cBR k d:=by
   unfold cBR
   gcongr
   exact f j
  have h:=c 21 le_rfl
  unfold cMl at h ⊢
  rw[hTv k (by omega),<- hTv 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _)
def u8z(c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def u5c(v:asN)(c:ℚ):ℚ:=
 v.delta+(35560000000000:ℚ)/(441*10000000000) +
  u8z c/((N:ℚ)*10000000000)
def u8y(v:asN)(c:ℚ):ℚ:=uwN.aqM v.W 2 21 8 c
private def dH4(v:asN):ℕ:=
 udw wY v.W 8*(v.W/(wY-1))+N*rankKerD 45 6*(197+8+2*45)
def ul5(v:asN):ℕ:=(2*v.W+8*(v.cap-2*(wY-1)))/wY
def ukn(v:asN):ℕ:=2*v.T+8*197
structure a2p (v:asN):Prop where
 span:v.lo < v.hi
 positive:0 < v.delta
 upper:v.hi*wY<=v.cap
 space:v.cap<=v.W
 globalCap:197+v.W/(wY-1)<=v.T
 localCap:197+(8+2*(21+(9-1)*3))<=v.T
 load:v.W+3*(v.cap-(wY-1)) < (2*21+(2*9-3)*3)*A
 cost:(dH4 v:ℚ)<=v.delta*N*441*v.T
 endpoints:u5c v v.lo < u8y v v.lo/\u5c v v.hi < u8y v v.hi
 MS:max (ukn v:ℚ) (urM.uhQ 1 (ul5 v) (ukn v))<=5000000000000000000
 degree:ul5 v<=99950
 height:ukn v < 2^192
private lemma mKO(v:asN)(g:a2p v){E:Type*} [Fintype E] [DecidableEq E](n:Fintype.card E=N)
  (k:E->ℕ)(S:Finset E)(c:ℚ)(lo:v.lo<=c)(hi:c<=v.hi)
  (h:cQw k S c):
  v.delta+(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<u8y v c:=by
 classical
 let u (i:E):=cBR (k i) (decide (i∈S))
 have o:=Finset.sum_le_sum (s:=Finset.univ) (fun(i:E) _=>mKM (k i) (decide (i∈S)))
 change (∑ i,(10000000000*usZ (k i)+441*fit (decide (i∈S)) 2)) <=
  (∑ i,(35560000000000+441*u i)) at o
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,dx4,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at o
 have C:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))+441*(S.card:ℚ)*2 <=
   (N:ℚ)*35560000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,usZ (k i))+441*S.card*2 <=
   N*35560000000000+441*(∑ i,u i) by simpa only[mul_assoc] using o)
 have f:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,cBR]
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,dx4]
 have r:=congrArg (fun m:ℕ=>(m:ℚ)) f
 push_cast at r
 have l:(∑ i,(u i:ℚ))-(S.card:ℚ)*2<=u8z c:=by
  rw[r];unfold u8z
  have d:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have x:=mul_le_mul_of_nonneg_right d (by positivity:(0:ℚ)<=2)
  have y:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)<=2)
  have z:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)<=2)
  linarith only[x,y,z]
 have H:(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441) <=
   (35560000000000:ℚ)/(441*10000000000)+u8z c/((N:ℚ)*10000000000):=by
  have p:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ)) <=
    (N:ℚ)*35560000000000+441*u8z c:=by linarith only[C,l]
  have B:(0:ℚ)<N:=by decide
  apply(div_le_iff₀ (by positivity)).mpr
  have b:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[p]:
   (∑ i,(usZ (k i):ℚ))*10000000000<=(N:ℚ)*35560000000000+441*u8z c)
  exact b.trans (by field_simp[B.ne'];ring_nf;exact le_rfl)
 let t:=(c-v.lo)/(v.hi-v.lo)
 have e:(0:ℚ)<v.hi-v.lo:=sub_pos.mpr g.span
 have D:0<=t:=div_nonneg (sub_nonneg.mpr lo) e.le
 have G:t<=1:=(div_le_one e).mpr (sub_le_sub_right hi _)
 have w:c=(1-t)*(v.lo)+t*(v.hi):=by dsimp[t];field_simp[e.ne'];ring
 have j:u5c v c=(1-t)*u5c v (v.lo)+t*u5c v (v.hi):=by
  rw[w];unfold u5c u8z;ring
 have q:(1-t)*u8y v (v.lo)+t*u8y v (v.hi)<=u8y v c:=
  uwN.u9G v.W 2 21 8 (by decide) lo hi g.span
 have a:u5c v c<u8y v c:=by
  rw[j]
  exact(dCS D G g.endpoints.1 g.endpoints.2).trans_le q
 unfold u5c at a
 linarith only[a,H]
private lemma jcY(k T H:ℕ)(g:H<=T)(l:H<=197):
  acu (mult 21 3 9 k) 8 1 T-acu (mult 21 3 9 k-k) 6 1 (T-H) <=
   (usZ k:ℤ)*(T+1)+(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
 let μ:=mult 21 3 9 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ<=45:=azh 21 3 9 k (by decide)
 have f:a<=rankKerD 45 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=ctK (μ-k) 6
 have e:tH (μ-k) 6+a*H<=rankKerD 45 6*(197+8+2*45):=by
  have c:6+2*(μ-k)+H<=197+8+2*45:=by omega
  have b:=Nat.mul_le_mul f c
  rw[Nat.mul_add] at b
  exact(Nat.add_le_add_right L _).trans b
 have j:(usZ k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[hTu]
  exact Nat.cast_sub ((u04 6 (Nat.sub_le μ k)).trans (cpu μ (by decide)))
 have d:(tH (μ-k) 6:ℤ)+a*H<=(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
  exact_mod_cast e
 have h:(0:ℤ)<=tH μ 8:=Int.natCast_nonneg _
 change acu μ 8 1 T-acu (μ-k) 6 1 (T-H)<=_
 unfold acu
 rw[j,Nat.cast_sub g]
 dsimp only[a] at d ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[d,h]
lemma uqv(v:asN)(e:a2p v){p q:I->K}(f:Model p q)(d:mixed 1 f.F<=197)
  (S:Finset I)(lo:v.lo<=(f.WF:ℚ)/wY)(hi:(f.WF:ℚ)/wY<=v.hi)
  (w:cQw f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 v /\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn v) /\
   ∀ (z:K)(P:K[X])(U:Finset I),P.natDegree<=wY->A<=U.card ->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=p i+z*q i) ->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0 ->
    triEval R z P=0:=by
 have r:(0:ℚ)<wY:=by decide
 have J:(f.WF:ℚ)<=v.cap:=by
  have h:=mul_le_mul_of_nonneg_right hi r.le
  rw[div_mul_cancel₀ _ r.ne'] at h
  exact h.trans e.upper
 have O:f.WF<=v.cap:=by exact_mod_cast J
 have ww:f.WF<=v.W:=O.trans e.space
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have y:=mKO v e n f.k S ((f.WF:ℚ)/wY) lo hi w
 have C:=uwN.drG v.W 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ r.ne'])
 have hs:v.delta+(∑ i,(usZ (f.k i):ℚ))/((N:ℚ)*441) <
   ((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*441):=by
  change _<=((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*21*21) at C
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at C
  exact y.trans_le C
 have D:mixed 1 f.F<=v.T:=d.trans ((Nat.le_add_right _ _).trans e.globalCap)
 have g:
   (∑ i,(acu (mult 21 3 9 (f.k i)) 8 1 v.T -
    acu (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-mixed 1 f.F))) <
   agu wY v.W 8 1 v.T-agu wY (v.W-f.WF) 6 1 (v.T-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(udw wY v.W 8:ℤ)-udw wY (v.W-f.WF) 6
  have lc:(∑ i,(acu (mult 21 3 9 (f.k i)) 8 1 v.T -
    acu (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H))) <=
    (∑ i,(usZ (f.k i):ℤ))*((v.T:ℤ)+1)+(N:ℤ)*(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
   have m:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>jcY (f.k i) v.T H D d)
   simp only[Finset.sum_add_distrib,<- Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at m
   exact m
  have c:(∑ i,((acu (mult 21 3 9 (f.k i)) 8 1 v.T -
    acu (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H):ℤ):ℚ)) <=
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1) +
    (N:ℚ)*(rankKerD 45 6:ℚ)*((197+8+2*45:ℕ):ℚ):=by
   have M:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at M ⊢;nlinarith only[M]
  have gc:(aoK wY v.W 8:ℚ)<=(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ):=by
   exact_mod_cast b92 v.W 8
  have B:(udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) <=
    (udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)<=H:=by positivity
   linarith
  have cm:(0:ℚ)<=(aoK wY (v.W-f.WF) 6:ℚ):=by positivity
  have t:(dH4 v:ℚ)<(v.delta)*N*441*((v.T:ℚ)+1):=by
   have x:(0:ℚ)<(v.delta)*N*441:=by have:=e.positive;unfold N;positivity
   linarith only[e.cost,x]
  have l:(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 45 6:ℚ)*((197+8+2*45:ℕ):ℚ)=(dH4 v:ℚ):=by
   unfold dH4;push_cast;rfl
  have b:(v.delta)*N*441*((v.T:ℚ)+1) +
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1)<(V:ℚ)*((v.T:ℚ)+1):=by
   have G:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have o:=mul_lt_mul_of_pos_left hs G
   rw[mul_add,mul_div_cancel₀ _ G.ne',mul_div_cancel₀ _ G.ne'] at o
   have tp:(0:ℚ)<(v.T:ℚ)+1:=by positivity
   have u:=mul_lt_mul_of_pos_right o tp
   dsimp only[V];push_cast at u ⊢;nlinarith only[u]
  have sc:((agu wY v.W 8 1 v.T -
    agu wY (v.W-f.WF) 6 1 (v.T-H):ℤ):ℚ) =
    (udw wY v.W 8:ℚ)*((v.T:ℚ)+1)-aoK wY v.W 8 -
    ((udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) -
     aoK wY (v.W-f.WF) 6):=by
   unfold agu
   have E:H<=v.T:=D
   push_cast [Nat.cast_sub E]
   ring
  apply(Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at c ⊢
  dsimp only[V] at b;push_cast at b
  nlinarith only[b,t,l,c,gc,B,cm]
 have Q:v.W/(wY-1)<=v.T-mixed 1 f.F+1:=by
  have L:=e.globalCap
  omega
 have cl:8+2*(21+(9-1)*3)<=v.T-mixed 1 f.F+1:=by have:=e.localCap;omega
 exact ukM.cNu f 21 8 3 9 v.W v.T v.cap (by decide) (by decide)
  O e.space d D Q cl g e.load
lemma u4h(v:asN)(o:a2p v){b c:I->K}(f:Model b c)(l:mixed 1 f.F<=197)
  (e:Finset I)(lo:v.lo<=(f.WF:ℚ)/wY)(hi:(f.WF:ℚ)/wY<=v.hi)
  (j:cQw f.k e ((f.WF:ℚ)/wY))
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)(g: ∀ z∈S,A<=(Az z).card)
  (a: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=b i+z*c i)
  (n: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (d: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(m: ∀ z∈S,ufs b c (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 obtain⟨R,ne,rb,cap,zero⟩:=uqv v o f l e lo hi j
 apply le_trans _ o.MS
 exact urM.un4 b c 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z h=>zero z _ _ (deg z h) (g z h) (a z h) (n z h) (d z h))
  g (fun z h i hi=>by simpa only[pow_one] using a z h i hi) m
def iCO:asN:=⟨2097148/1048575,207/100,125082695,1019715615,2170551,1133385154991/94307790086995968⟩
lemma ok0:a2p iCO:=by
 constructor<;>decide+kernel
def iCP:asN:=⟨207/100,214/100,124862495,1019715615,2243951,1132090687271/94307790086995968⟩
lemma ok1:a2p iCP:=by
 constructor<;>decide+kernel
def iCQ:asN:=⟨214/100,221/100,124642295,1019715615,2317351,563911086121/47153895043497984⟩
lemma ok2:a2p iCQ:=by
 constructor<;>decide+kernel
def iCR:asN:=⟨221/100,228/100,124422095,1019715615,2390751,563274487921/47153895043497984⟩
lemma ok3:a2p iCR:=by
 constructor<;>decide+kernel
def iCS:asN:=⟨228/100,235/100,124201892,1019715615,2464152,80376840175/6736270720499712⟩
lemma ok4:a2p iCS:=by
 constructor<;>decide+kernel
def iCT:asN:=⟨235/100,242/100,123981692,1019715615,2537552,80285897575/6736270720499712⟩
lemma ok5:a2p iCT:=by
 constructor<;>decide+kernel
def iCU:asN:=⟨242/100,249/100,123761492,1019715615,2610952,80194954975/6736270720499712⟩
lemma ok6:a2p iCU:=by
 constructor<;>decide+kernel
def iCV:asN:=⟨249/100,256/100,123541292,1015457927,2684352,2796348832303/234785050883260416⟩
lemma ok7:a2p iCV:=by
 constructor<;>decide+kernel
def iCW:asN:=⟨256/100,263/100,123321089,1015457927,2757753,5586443512325/469570101766520832⟩
lemma ok8:a2p iCW:=by
 constructor<;>decide+kernel
def iCX:asN:=⟨263/100,270/100,123100889,1015457927,2831153,507289949725/42688191069683712⟩
lemma ok9:a2p iCX:=by
 constructor<;>decide+kernel
def ius:asN:=⟨270/100,277/100,122880689,1015457927,2904553,5573935381625/469570101766520832⟩
lemma eaI:a2p ius:=by
 constructor<;>decide+kernel
def iut:asN:=⟨277/100,284/100,122660489,1015457927,2977953,154257406197/13043613937958912⟩
lemma eaJ:a2p iut:=by
 constructor<;>decide+kernel
def iuu:asN:=⟨284/100,291/100,122440286,1015457927,3051354,396222643973/33540721554751488⟩
lemma eaK:a2p iuu:=by
 constructor<;>decide+kernel
def iuv:asN:=⟨291/100,298/100,122220086,1015457927,3124754,2770483745111/234785050883260416⟩
lemma eaL:a2p iuv:=by
 constructor<;>decide+kernel
def iuw:asN:=⟨298/100,3/1,122157173,1015457927,3145725,76933479405/6521806968979456⟩
lemma cKE:a2p iuw:=by
 constructor<;>decide+kernel
end uhs
lemma u4h{B C:I->K}(f:Model B C)(g:mixed 1 f.F<=197)
  (c:Finset I)(E:(2097148:ℚ)/1048575<=(f.WF:ℚ)/wY)(D:(f.WF:ℚ)/wY<=3/1)
  (d:cQw f.k c ((f.WF:ℚ)/wY))
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)(e: ∀ z∈S,A<=(Az z).card)
  (b: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=B i+z*C i)
  (j: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (a: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0)(h: ∀ z∈S,ufs B C (Az z)):
  (S.card:ℚ)<=5000000000000000000:=by
 rcases le_total ((f.WF:ℚ)/wY) (207/100) with p | p
 ·exact uhs.u4h _ uhs.ok0 f g c E p d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (214/100) with q | q
 ·exact uhs.u4h _ uhs.ok1 f g c p q d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (221/100) with r | r
 ·exact uhs.u4h _ uhs.ok2 f g c q r d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (228/100) with s | s
 ·exact uhs.u4h _ uhs.ok3 f g c r s d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (235/100) with t | t
 ·exact uhs.u4h _ uhs.ok4 f g c s t d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (242/100) with u | u
 ·exact uhs.u4h _ uhs.ok5 f g c t u d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (249/100) with v | v
 ·exact uhs.u4h _ uhs.ok6 f g c u v d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (256/100) with w | w
 ·exact uhs.u4h _ uhs.ok7 f g c v w d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (263/100) with x | x
 ·exact uhs.u4h _ uhs.ok8 f g c w x d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (270/100) with y | y
 ·exact uhs.u4h _ uhs.ok9 f g c x y d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (277/100) with l | l
 ·exact uhs.u4h _ uhs.eaI f g c y l d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (284/100) with m | m
 ·exact uhs.u4h _ uhs.eaJ f g c l m d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (291/100) with n | n
 ·exact uhs.u4h _ uhs.eaK f g c m n d S P Az deg e b j a h
 rcases le_total ((f.WF:ℚ)/wY) (298/100) with o | o
 ·exact uhs.u4h _ uhs.eaL f g c n o d S P Az deg e b j a h
 exact uhs.u4h _ uhs.cKE f g c o D d S P Az deg e b j a h
