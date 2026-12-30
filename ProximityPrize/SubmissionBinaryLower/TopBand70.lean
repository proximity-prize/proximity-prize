import ProximityPrize.SubmissionBinaryLower.BandPrice70
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open uia (BQv pad Idr JsF)
noncomputable def top {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
  if i∈oX f then 952 else 4352
theorem Jt2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (hH:H<=42*q):
   ((∑i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)):ℕ):ℤ)<=
   ((∑i,Fintype.card (sS (lH f i) 4352 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (sS (lH f i-f.k i) 4351 q (T-H)):ℕ):ℤ)+
     ((oX f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q):=by
  have pt (i:I):
     (Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T):ℤ)-
     Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H))<=
     (Fintype.card (sS (lH f i) 4352 q T):ℤ)-
     Fintype.card (sS (lH f i-f.k i) 4351 q (T-H))+
     (if i∈oX f then 3052350*((T:ℤ)+1)+5000000000000*q else 0):=by
    by_cases h:i∈oX f
    . have hk:=(BK2 f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (BK2 f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:lH f i=12162:=by simp[lH,nr,nt,h,extra]
      have et:top f i=952:=if_pos h
      rw[et,em,hk,if_pos h,uia.uo0,if_pos (by decide)]
      exact JsF q T H hH
    have lim:lH f i<=12200:=by
      by_cases h1:i∈ones f
      . rw[(u7m f i h1).2.2.2.2.1];decide
      . simp only[lH,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs<;>omega
    have et:top f i=4352:=if_neg h
    rw[et,if_neg h,add_zero,uia.uo0,if_neg (by decide),Idr _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 4352 29718 q (T-H))=
        Fintype.card (sS (lH f i-f.k i) 4351 q (T-H)):=by
      refine uia.oY (uia.ImQ _ _ _ _ _ _ _) (uia.Gec _ _ _ _) ?_
      rintro ⟨⟨k,j,a,b⟩,i'⟩
      simp only[uia.Cell,uia.depth,uia.Ciu,uia.Cc0,ukq.A1d,pad]
      omega
    rw[extra]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at h
  simp only[ugg] at h
  exact h
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open uia (BQv pad Idr JsF)
private theorem K7 {r n e d:ℕ} (hr:r+n<=2097152) (hn:n<=96471) (hc:7296*e+320*d<=450000000):
  2*(8514*1476660+378*r+1996*n+3648*e)-1+320*d+(25371-4)*428676<2*19224000000:=by
 have hs:=Nat.sub_le (2*(8514*1476660+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
private theorem K6 {r n e d:ℕ} (hr:r+n<=2097152) (hn:n<=96471) (hc:7296*e+600*d<=450000000):
  2*(8514*1476660+378*r+1996*n+3648*e)-1+600*d+(25371-4)*428676<2*19224000000:=by
 have hs:=Nat.sub_le (2*(8514*1476660+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(extra f).card<=51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (Cyd:7296*(extra f).card+320*hE.natDegree<=450000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card (ones f).card (uo7 f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=195064032*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have K4:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) ((oX f).card+(ones f).card):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,DZX,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+320*hE.natDegree
 have A1n:(W:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f)
    ((oX f).card+(ones f).card)+320*hE.natDegree:=by
  unfold W;push_cast;rw[K4]
 have BXQ:1048575*25371<=W:=by
  have t:=pass.1;rw[<-A1n,zero_mul,add_zero] at t;exact_mod_cast t
 have BSF:f.WF<=W:=by
  clear * - BXQ hi;omega
 have Bfk:1048575*25366<=W-f.WF:=by
  have t:=pass.2.1;rw[<-A1n,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[t]
 have sr:q*25371<=T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25366<=T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have A15:(AUh 1048575 (W) 4352 q T 25371 1:ℤ)<=
   2*(Fintype.card (AMF wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) BXQ).1
 have ByK:2*(Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366):ℤ)<=
   (AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) Bfk).2
 have se:(AUh 1048575 (W) 4352 q T 25371 1:ℤ)=AgX q h (W) d.natDegree:=by
  rw[un8 _ _ _ BXQ sr]
  unfold AgX T;push_cast;ring
 have ce:(AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=AgV q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ BSF hT Bfk cr]
  unfold AgV T;push_cast;ring
 have pos:=ugr q H h hq hlo height AYG _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 4352 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 4351 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(4352+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(4351+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 4352 q T r1
  have b:=udb (lH f i-f.k i) 4351 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:(AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)+
   2*FlZ q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1))+
    ((regular f).card:ℤ)*((AEF 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
    ((oX f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H) -((uo7 f).card:ℤ)*16780800*((T:ℤ)+1))<
   (AUh 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,ugm f T H US]
  unfold ACW Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H)):ℤ)=
   (AEF 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)<=T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=1022952013902:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have K5:(Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)):ℤ)=
    55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=Bcj f (uo7 f) (Jt5 f) T H hT
 have K3:=Jt2 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 160 19224000000 (197052956*q+1) H)<=
   4672*5*(160*hE.natDegree*(197052956*q+1)+19224000000*(320*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 320 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 160 19224000000 (197052956*q+1) H):ℤ)<=FlZ q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold FlZ;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T))+
    ((regular f).card*Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))+
      (ones f).card*Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)))+
    Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648))+
    Module.finrank K (uiU.Batch hE 4352 160 19224000000 (197052956*q+1) H)+
    Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366)<
   Fintype.card (AMF wY (W) 4352 q T 25371)+
    (∑ i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,K5];push_cast at budget td K3 ⊢;linarith only[A15,ByK,budget,td,K3,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (uty (uo7 f) i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  by_cases p:i.val∈uo7 f
  .rw[uty,if_pos p]
   exact Jt4 f le_rfl _ p
  .rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let K2:Fin (regular f).card ⊕ Fin (ones f).card ->I:=Sum.elim r o
 let Ow:Fin (regular f).card ⊕ Fin (ones f).card ->ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have Bcn:
   (∑ i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T))+
    (∑ j,Fintype.card (uom.CDE (f.k (K2 j)) (lH f (K2 j)) 4352 (Ow j) 25371 q (T+4352*H)))+
    Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648))+
    Module.finrank K (uiU.Batch hE 4352 160 19224000000 (197052956*q+1) H)+
    Fintype.card (AMF wY (W-AAE wY f.F) 4351 q (T-UT q f.F) 25366)<
   Fintype.card (AMF wY (W) 4352 q T 25371)+
    (∑ i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.CDE (f.k (K2 j)) (lH f (K2 j)) 4352 (Ow j) 25371 q (T+4352*H)))=
     (regular f).card*Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (·+·)
   . have hh (j:Fin (regular f).card):f.k (K2 (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):lH f (K2 (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.Idi,Ow,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   . have hh (j:Fin (ones f).card):f.k (K2 (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):lH f (K2 (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.Idh,Ow,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (AMF wY (W-AAE wY f.F) 4351 q (T-UT q f.F) 25366)=
    Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,K2 j=i/\Ow j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,K2 j=i/\Ow j=AOV f i)\/(∃ j,e j=i/\3648=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  .obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  .simp[AOV,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card+(ones f).card<=2097152:=by
  have hs:=EGg f;clear * - hs part;omega
 have lm:W+(25371-4)*428676<2*19224000000:=by
  unfold W weight
  have hA:A=1476660:=rfl
  rw[hA];exact K7 (by rw[h3];clear * - part;omega) n3 Cyd
 have ln:T+(25371-4)*H<197052956*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt₀,A0b,BRB⟩:=udj.Jtc
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (Tg Kc Kl q) K2 e (regular f) 378 f.k (lH f) (AOV f)
  Ow (fun _=>3648) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  (urD f.F f.slope (f.degree 0) f.Uu) (by
   rintro (j|j)
   .exact Or.inl (facts j).1
   .exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(B09 f i).trans (by decide)) (fun i=>by decide) gate DFl lm ln Bcn
 have wt:Vi Q wY+2*378*(regular f).card<=weight f+320*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have ByS:(regular f).card+(ones f).card<=2097152:=by
  have hs:=EGg f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=195246816*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:7296*(extra f).card+320*hE.natDegree<=450000000/\ (three f).card<=96471:=⟨Cyd,n3⟩
 have qw:Vi Q wY<=46098870263:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by unfold W;have hh:=ugs f (Az z) many (ACC z hzS);clear * - hh;omega)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(8514:ℤ)*((Az z).card-(A:ℤ))<=811189888:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) Cyd wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 8514 42779 (195246816*q) 46098870263 811189888
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
theorem HhB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(extra f).card<=51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (Cyd:7296*(extra f).card+600*hE.natDegree<=450000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:FLv q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card (ones f).card (uo7 f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=195064032*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have K4:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) ((oX f).card+(ones f).card):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,DZX,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+600*hE.natDegree
 have A1n:(W:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f)
    ((oX f).card+(ones f).card)+600*hE.natDegree:=by
  unfold W;push_cast;rw[K4]
 have BXQ:1048575*25371<=W:=by
  have t:=pass.1;rw[<-A1n,zero_mul,add_zero] at t;exact_mod_cast t
 have BSF:f.WF<=W:=by
  clear * - BXQ hi;omega
 have Bfk:1048575*25366<=W-f.WF:=by
  have t:=pass.2.1;rw[<-A1n,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[t]
 have sr:q*25371<=T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25366<=T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have A15:(AUh 1048575 (W) 4352 q T 25371 1:ℤ)<=
   2*(Fintype.card (AMF wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) BXQ).1
 have ByK:2*(Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366):ℤ)<=
   (AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) Bfk).2
 have se:(AUh 1048575 (W) 4352 q T 25371 1:ℤ)=AgX q h (W) d.natDegree:=by
  rw[un8 _ _ _ BXQ sr]
  unfold AgX T;push_cast;ring
 have ce:(AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=AgV q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ BSF hT Bfk cr]
  unfold AgV T;push_cast;ring
 have pos:=IzK q H h hq hlo height AYG _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 4352 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 4351 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(4352+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(4351+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 4352 q T r1
  have b:=udb (lH f i-f.k i) 4351 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:(AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)+
   2*DZM q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1))+
    ((regular f).card:ℤ)*((AEF 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
    ((oX f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H) -((uo7 f).card:ℤ)*16780800*((T:ℤ)+1))<
   (AUh 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,ugm f T H US]
  unfold Bxt Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H)):ℤ)=
   (AEF 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)<=T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=1022952013902:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have K5:(Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)):ℤ)=
    55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=Bcj f (uo7 f) (Jt5 f) T H hT
 have K3:=Jt2 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 300 19224000000 (197052956*q+1) H)<=
   4952*5*(300*hE.natDegree*(197052956*q+1)+19224000000*(600*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 600 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 300 19224000000 (197052956*q+1) H):ℤ)<=DZM q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold DZM;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T))+
    ((regular f).card*Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))+
      (ones f).card*Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)))+
    Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648))+
    Module.finrank K (uiU.Batch hE 4352 300 19224000000 (197052956*q+1) H)+
    Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366)<
   Fintype.card (AMF wY (W) 4352 q T 25371)+
    (∑ i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,K5];push_cast at budget td K3 ⊢;linarith only[A15,ByK,budget,td,K3,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (uty (uo7 f) i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  by_cases p:i.val∈uo7 f
  .rw[uty,if_pos p]
   exact Jt4 f le_rfl _ p
  .rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let K2:Fin (regular f).card ⊕ Fin (ones f).card ->I:=Sum.elim r o
 let Ow:Fin (regular f).card ⊕ Fin (ones f).card ->ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have Bcn:
   (∑ i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T))+
    (∑ j,Fintype.card (uom.CDE (f.k (K2 j)) (lH f (K2 j)) 4352 (Ow j) 25371 q (T+4352*H)))+
    Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648))+
    Module.finrank K (uiU.Batch hE 4352 300 19224000000 (197052956*q+1) H)+
    Fintype.card (AMF wY (W-AAE wY f.F) 4351 q (T-UT q f.F) 25366)<
   Fintype.card (AMF wY (W) 4352 q T 25371)+
    (∑ i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.CDE (f.k (K2 j)) (lH f (K2 j)) 4352 (Ow j) 25371 q (T+4352*H)))=
     (regular f).card*Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (·+·)
   . have hh (j:Fin (regular f).card):f.k (K2 (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):lH f (K2 (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.Idi,Ow,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   . have hh (j:Fin (ones f).card):f.k (K2 (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):lH f (K2 (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.Idh,Ow,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (AMF wY (W-AAE wY f.F) 4351 q (T-UT q f.F) 25366)=
    Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,K2 j=i/\Ow j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,K2 j=i/\Ow j=AOV f i)\/(∃ j,e j=i/\3648=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  .obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  .simp[AOV,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card+(ones f).card<=2097152:=by
  have hs:=EGg f;clear * - hs part;omega
 have lm:W+(25371-4)*428676<2*19224000000:=by
  unfold W weight
  have hA:A=1476660:=rfl
  rw[hA];exact K6 (by rw[h3];clear * - part;omega) n3 Cyd
 have ln:T+(25371-4)*H<197052956*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt₀,A0b,BRB⟩:=udj.Jtc
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (Tg Kc Kl q) K2 e (regular f) 378 f.k (lH f) (AOV f)
  Ow (fun _=>3648) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  (urD f.F f.slope (f.degree 0) f.Uu) (by
   rintro (j|j)
   .exact Or.inl (facts j).1
   .exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(B09 f i).trans (by decide)) (fun i=>by decide) gate DFl lm ln Bcn
 have wt:Vi Q wY+2*378*(regular f).card<=weight f+600*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have ByS:(regular f).card+(ones f).card<=2097152:=by
  have hs:=EGg f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=195246816*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:7296*(extra f).card+600*hE.natDegree<=450000000/\ (three f).card<=96471:=⟨Cyd,n3⟩
 have qw:Vi Q wY<=46098870263:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by unfold W;have hh:=ugs f (Az z) many (ACC z hzS);clear * - hh;omega)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(8514:ℤ)*((Az z).card-(A:ℤ))<=811189888:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) Cyd wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 8514 42779 (195246816*q) 46098870263 811189888
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
namespace LowCost77
private theorem K6 {r n e d:ℕ} (hr:r+n<=2097152) (hn:n<=96471) (hc:7296*e+600*d<=170000000):
  2*(8514*1476660+378*r+1996*n+3648*e)-1+600*d+(25371-4)*428676<2*19043208821:=by
 have hs:=Nat.sub_le (2*(8514*1476660+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
theorem HhB {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (BBB:(extra f).card<=51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (UT q f.F))
  (deg:hE.natDegree<=428676) (Cyd:7296*(extra f).card+600*hE.natDegree<=170000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:FLv q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree (oX f).card (ones f).card (uo7 f).card hE.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=UT q f.F
 let h:=AND d
 let T:=297918223*q
 have height:H<=42*q:=Wv.height
 have hT:H<=T:=DPz hq height
 have AYG:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
 obtain ⟨part,h3⟩:=ugn f US
 have K4:(weight f:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f) ((oX f).card+(ones f).card):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,DZX,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+600*hE.natDegree
 have A1n:(W:ℤ)=AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f)
    ((oX f).card+(ones f).card)+600*hE.natDegree:=by
  unfold W;push_cast;rw[K4]
 have BXQ:1048575*25371<=W:=by
  have t:=pass.1;rw[<-A1n,zero_mul,add_zero] at t;exact_mod_cast t
 have BSF:f.WF<=W:=by
  clear * - BXQ hi;omega
 have Bfk:1048575*25366<=W-f.WF:=by
  have t:=pass.2.1;rw[<-A1n,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub BSF];linarith only[t]
 have sr:q*25371<=T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25366<=T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have A15:(AUh 1048575 (W) 4352 q T 25371 1:ℤ)<=
   2*(Fintype.card (AMF wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25371 (by decide) BXQ).1
 have ByK:2*(Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366):ℤ)<=
   (AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25366 (by decide) Bfk).2
 have se:(AUh 1048575 (W) 4352 q T 25371 1:ℤ)=AgX q h (W) d.natDegree:=by
  rw[un8 _ _ _ BXQ sr]
  unfold AgX T;push_cast;ring
 have ce:(AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=AgV q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ BSF hT Bfk cr]
  unfold AgV T;push_cast;ring
 have pos:=IzK q H h hq hlo height AYG _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(VF f:ℤ):=
  CiO part
 have BXD (i:I):tW q T H (lH f i) (f.k i)=
   (Fintype.card (sS (lH f i) 4352 q T):ℤ) -
    Fintype.card (sS (lH f i-f.k i) 4351 q (T-H)):=by
  have hd:=B09 f i
  have r1:q*(4352+2*lH f i)<=T+1:=ugp hq hd
  have r2:q*(4351+2*(lH f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (lH f i) 4352 q T r1
  have b:=udb (lH f i-f.k i) 4351 q (T-H) r2
  unfold tW;zify [hT] at a b;linarith only[a,b]
 have budget:(AUh 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)+
   2*DZM q hE.natDegree+
   2*((∑ i,tW q T H (lH f i) (f.k i))+
    ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1))+
    ((regular f).card:ℤ)*((AEF 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
    ((oX f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H) -((uo7 f).card:ℤ)*16780800*((T:ℤ)+1))<
   (AUh 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,ugm f T H US]
  unfold Bxt Baw at pos;rw[<-A1n,<-hnr] at pos
  have Bx6:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[Bx6] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[BXD] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H)):ℤ)=
   (AEF 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)<=T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25371=1022952013902:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [AEF] at ct ⊢
  linarith only[ct]
 have K5:(Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)):ℤ)=
    55531680*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=Bcj f (uo7 f) (Jt5 f) T H hT
 have K3:=Jt2 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 300 19043208821 (301143107*q+1) H)<=
   4952*5*(300*hE.natDegree*(301143107*q+1)+19043208821*(600*(42*q))):=by
  exact (uiU.Epn gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 600 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 300 19043208821 (301143107*q+1) H):ℤ)<=DZM q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold DZM;push_cast at p;linarith only[p]
 have Bco:
   (∑ i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T))+
    ((regular f).card*Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))+
      (ones f).card*Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)))+
    Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648))+
    Module.finrank K (uiU.Batch hE 4352 300 19043208821 (301143107*q+1) H)+
    Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366)<
   Fintype.card (AMF wY (W) 4352 q T 25371)+
    (∑ i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,K5];push_cast at budget td K3 ⊢;linarith only[A15,ByK,budget,td,K3,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(oX f)->I:=Subtype.val
 have emem (i:↥(oX f)):e i∈oX f:=i.property
 have eonto (i:I) (hi:i∈oX f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have B6c (i:↥(oX f)):∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (uty (uo7 f) i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
       (Polynomial.X:AEG K)^r*L:=by
  by_cases p:i.val∈uo7 f
  .rw[uty,if_pos p]
   exact Jt4 f le_rfl _ p
  .rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using B6c
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let K2:Fin (regular f).card ⊕ Fin (ones f).card ->I:=Sum.elim r o
 let Ow:Fin (regular f).card ⊕ Fin (ones f).card ->ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have Bcn:
   (∑ i,Fintype.card (BQv (pad 25371) (lH f i) 4352 (top f i) (uia.uo0 25371 4352 (top f i)) q T))+
    (∑ j,Fintype.card (uom.CDE (f.k (K2 j)) (lH f (K2 j)) 4352 (Ow j) 25371 q (T+4352*H)))+
    Fintype.card (ud2 ↥(oX f) 952 25371 T H (fun _=>3648))+
    Module.finrank K (uiU.Batch hE 4352 300 19043208821 (301143107*q+1) H)+
    Fintype.card (AMF wY (W-AAE wY f.F) 4351 q (T-UT q f.F) 25366)<
   Fintype.card (AMF wY (W) 4352 q T 25371)+
    (∑ i,Fintype.card (BQv (pad 25371-f.k i) (lH f i-f.k i) 4351 (top f i) (uia.uo0 25371 4352 (top f i)-5) q (T-H)))+
    Fintype.card (ud7 ↥(oX f) 952 25371 T H (fun _=>3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.CDE (f.k (K2 j)) (lH f (K2 j)) 4352 (Ow j) 25371 q (T+4352*H)))=
     (regular f).card*Fintype.card (ubo.ARz 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (uom.DEE 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (·+·)
   . have hh (j:Fin (regular f).card):f.k (K2 (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):lH f (K2 (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.Idi,Ow,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   . have hh (j:Fin (ones f).card):f.k (K2 (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):lH f (K2 (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.Idh,Ow,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (AMF wY (W-AAE wY f.F) 4351 q (T-UT q f.F) 25366)=
    Fintype.card (AMF wY (W-f.WF) 4351 q (T-H) 25366):=
   ugk (congrArg (W -·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact Bco
 have cover (i:I) (hi':i∈regular f):∃ j,K2 j=i/\Ow j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have Ya (i:I) (non:AOV f i≠0):
   (∃ j,K2 j=i/\Ow j=AOV f i)\/(∃ j,e j=i/\3648=AOV f i):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈oX f
  .obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  .obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  .simp[AOV,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 have CJh:(regular f).card+(ones f).card<=2097152:=by
  have hs:=EGg f;clear * - hs part;omega
 have lm:W+(25371-4)*428676<2*19043208821:=by
  unfold W weight
  have hA:A=1476660:=rfl
  rw[hA];exact K6 (by rw[h3];clear * - part;omega) n3 Cyd
 have ln:T+(25371-4)*H<301143107*q+1:=by
  unfold T;clear * - height;omega
 have DFl:AAE wY f.F<=428676+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,AjB,ec,sc,wt₀,A0b,BRB⟩:=udj.Jtc
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (Tg Kc Kl q) K2 e (regular f) 378 f.k (lH f) (AOV f)
  Ow (fun _=>3648) er cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  (urD f.F f.slope (f.degree 0) f.Uu) (by
   rintro (j|j)
   .exact Or.inl (facts j).1
   .exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(BK2 f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(B09 f i).trans (by decide)) (fun i=>by decide) gate DFl lm ln Bcn
 have wt:Vi Q wY+2*378*(regular f).card<=weight f+600*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have ByS:(regular f).card+(ones f).card<=2097152:=by
  have hs:=EGg f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=298101007*q:=fun j a=>
  ugt hq height (sc j a)
 have Bc0:7296*(extra f).card+600*hE.natDegree<=170000000/\ (three f).card<=96471:=⟨Cyd,n3⟩
 have qw:Vi Q wY<=45818870263:=ufw hi Bc0 wt
 have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<-dz.ARs];apply dz.BO1 i;rw[dz.orders];exact B89 f hi'
 have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
  have root:ABm (ZG f.F z) (P z)=0:=by
   rw[<-dz.message,<-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-dz.ARs,dz.BR9,dz.message,dz.Atw]
  have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
  exact BRB z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root SP
   (by unfold W;have hh:=ugs f (Az z) many (ACC z hzS);clear * - hh;omega)
 have AsM (z:K) (hz:z∈S \ E):
   (Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(8514:ℤ)*((Az z).card-(A:ℤ))<=531189888:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv US (ACC z hzS) Cyd wt A0b (O1 z hzS)
 let cost:=5936200000000000000*q
 have AOE:AaN Kc Kl q (S \ E) P Az cost:=
  AaN.lineOrder Q 8514 42779 (298101007*q) 45818870263 531189888
   (BL9 q) (B1K q hq) proper AjB upper qw roots AsM
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
end LowCost77
end ProximityPrize.SubmissionBinaryLower.une
