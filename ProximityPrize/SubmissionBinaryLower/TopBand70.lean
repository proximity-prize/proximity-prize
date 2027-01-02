import ProximityPrize.SubmissionBinaryLower.BandPrice70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open uia (aod pad bmv fwt)
noncomputable def top {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈PB f then 476 else 2176
theorem fyp{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(hH:H<=42*q) :
   ((∑i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H)):ℕ):ℤ) <=
   ((∑i,Fintype.card (FC (Ie f i) 2176 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (FC (Ie f i-f.k i) 2175 q (T-H)):ℕ):ℤ) +
     ((PB f).card:ℤ)*(723775*((T:ℤ)+1)+5000000000000*q):=by
  have pt (i:I):
     (Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T):ℤ)-
     Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H)) <=
     (Fintype.card (FC (Ie f i) 2176 q T):ℤ)-
     Fintype.card (FC (Ie f i-f.k i) 2175 q (T-H)) +
     (if i∈PB f then 723775*((T:ℤ)+1)+5000000000000*q else 0):=by
    by_cases h:i∈PB f
    · have hk:=(ax4 f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (ax4 f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:Ie f i=6081:=by simp[Ie,nr,nt,h,extra]
      have et:top f i=476:=if_pos h
      rw[et,em,hk,if_pos h,uia.uo0,if_pos (by decide)]
      exact fwt q T H hH
    have lim:Ie f i<=6100:=by
      by_cases h1:i∈ones f
      ·rw[(u7m f i h1).2.2.2.2.1];decide
      · simp only[Ie,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs<;>omega
    have et:top f i=2176:=if_neg h
    rw[et,if_neg h,add_zero,uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 2176 14810 q (T-H))=
        Fintype.card (FC (Ie f i-f.k i) 2175 q (T-H)):=by
      refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
      rintro⟨⟨k,j,a,b⟩,i'⟩
      simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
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
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open uia (aod pad bmv fwt)
private theorem i4P{r n e d:ℕ}(hr:r+n<=2097152)(hn:n<=99880)(hc:3648*e+160*d<=290000000) :
  2*(4257*1476421+189*r+998*n+1824*e)-1+160*d+(12639-4)*434716<2*9653607176:=by
 have hs:=Nat.sub_le (2*(4257*1476421+189*r+998*n+1824*e)) 1
 linarith only[hr,hn,hc,hs]
private theorem i4Q{r n e d:ℕ}(hr:r+n<=2097152)(hn:n<=99880)(hc:3648*e+476*d<=290000000) :
  2*(4257*1476421+189*r+998*n+1824*e)-1+476*d+(12639-4)*434716<2*9653607176:=by
 have hs:=Nat.sub_le (2*(4257*1476421+189*r+998*n+1824*e)) 1
 linarith only[hr,hn,hc,hs]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hexc:(extra f).card<=60000)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=434716)(mix73:3648*(extra f).card+160*hE.natDegree<=290000000)(safe:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F hE z)
  (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card (ones f).card (uo7 f).card hE.natDegree):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=392700000*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=btD hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f) ((PB f).card+(ones f).card):=by
  unfold weight;have hA:A=1476421:=rfl
  rw[hA,h3,bmf,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+160*hE.natDegree
 have hW_eq:(W:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f)
    ((PB f).card+(ones f).card)+160*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*12639<=W:=by
  have t:=pass.1;rw[<- hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF<=W:=by
  clear*-roomS hi;omega
 have roomC:1048575*12634<=W-f.WF:=by
  have t:=pass.2.1;rw[<- hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*12639<=T+1:=by dsimp only[T];clear*-hq;omega
 have cr:q*12634<=T-H+1:=by dsimp only[T];clear*-hq height;omega
 have lowG:(aay 1048575 (W) 2176 q T 12639 1:ℤ)<=
   2*(Fintype.card (Tg wY (W) 2176 q T 12639):ℤ):=by
  exact_mod_cast (uki wY (W) 2176 q T 12639 (by decide) roomS).1
 have highG:2*(Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634):ℤ)<=
   (aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 2175 q (T-H) 12634 (by decide) roomC).2
 have se:(aay 1048575 (W) 2176 q T 12639 1:ℤ)=afL q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold afL T;push_cast;ring
 have ce:(aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ)=afK q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold afK T;push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):LU q T H (Ie f i) (f.k i) =
   (Fintype.card (FC (Ie f i) 2176 q T):ℤ) -
    Fintype.card (FC (Ie f i-f.k i) 2175 q (T-H)):=by
  have hd:=aZv f i
  have r1:q*(2176+2*Ie f i)<=T+1:=ugp hq hd
  have r2:q*(2175+2*(Ie f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=TB (Ie f i) 2176 q T r1
  have b:=TB (Ie f i-f.k i) 2175 q (T-H) r2
  unfold LU;zify [hT] at a b;linarith only[a,b]
 have budget:(aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ) +
   2*cuf q hE.natDegree +
   2*((∑ i,LU q T H (Ie f i) (f.k i)) +
    ((ones f).card:ℤ)*(13797648*((T:ℤ)+2176*H+1)) +
    ((regular f).card:ℤ)*((MY 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q)+
    ((PB f).card:ℤ)*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-((uo7 f).card:ℤ)*4195200*((T:ℤ)+1)) <
   (aay 1048575 (W) 2176 q T 12639 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold KX aye at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H)):ℤ) =
   (MY 4446 2176 189 12639:ℤ)*((T:ℤ)+2176*H+1)-21124009620*q:=by
  have hc:q*(12639+4*2176)<=T+2176*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 4446 2176 189 12639 q (T+2176*H) (by decide) (by decide) hc
  have tm:DG.usd 4446 2176 189 12639=126744057720:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [MY] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H)):ℤ) =
    13797648*((T:ℤ)+2176*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=aO0 f (uo7 f) (fyv f) T H hT
 have totalRows:=fyp f T H height
 have nr:Module.finrank K (uiU.Batch hE 2176 80 9653607176 (393230670*q+1) H)<=
   2257*5*(80*hE.natDegree*(393230670*q+1)+9653607176*(160*(42*q))):=by
  exact(uiU.bOc gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 160 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2176 80 9653607176 (393230670*q+1) H):ℤ)<=cuf q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold cuf;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T)) +
    ((regular f).card*Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H)) +
      (ones f).card*Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H))) +
    Fintype.card (ud2 ↥(PB f) 476 12639 T H (fun _=>1824)) +
    Module.finrank K (uiU.Batch hE 2176 80 9653607176 (393230670*q+1) H)+
    Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634) <
   Fintype.card (Tg wY (W) 2176 q T 12639) +
    (∑ i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 476 12639 T H (fun _=>1824) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(PB f)->I:=Subtype.val
 have emem (i:↥(PB f)):e i∈PB f:=i.property
 have eonto (i:I)(hi:i∈PB f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(PB f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (uty (uo7 f) i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact fyu f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let lU:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _=>189) (fun _=>1824)
 have num_full:
   (∑ i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (Ie f (hybrid j)) 2176 (lU j) 12639 q (T+2176*H))) +
    Fintype.card (ud2 ↥(PB f) 476 12639 T H (fun _=>1824)) +
    Module.finrank K (uiU.Batch hE 2176 80 9653607176 (393230670*q+1) H)+
    Fintype.card (Tg wY (W-wdeg wY f.F) 2175 q (T-mixed q f.F) 12634) <
   Fintype.card (Tg wY (W) 2176 q T 12639) +
    (∑ i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 476 12639 T H (fun _=>1824) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (Ie f (hybrid j)) 2176 (lU j) 12639 q (T+2176*H))) =
     (regular f).card*Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H))+(ones f).card*Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):Ie f (hybrid (.inl j))=4446:=(facts j).2.2.1
     simp only[hh,pp,uom.b0b,lU,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):Ie f (hybrid (.inr j))=6081:=(onefacts j).2.2.2.2.1
     simp only[hh,pp,uom.erk,lU,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (Tg wY (W-wdeg wY f.F) 2175 q (T-mixed q f.F) 12634) =
    Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,hybrid j=i/\lU j=189:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨.inl j,hj,rfl⟩
 have HO (i:I)(non:abZ f i≠0):
   (∃ j,hybrid j=i/\lU j=abZ f i)\/(∃ j,e j=i/\1824=abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈PB f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(ax4 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[abZ,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 have lm:W+(12639-4)*434716<2*9653607176:=by
  unfold W weight
  have hA:A=1476421:=rfl
  rw[hA];exact i4P (by rw[h3];clear*-part;omega) n3 mix73
 have ln:T+(12639-4)*H<393230670*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=434716+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.caf
  (J:=12639) (JB:=12639) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 189 f.k (Ie f) (abZ f)
  lU (fun _=>1824) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro(j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro(j|j);exact(facts j).2.1;exact(onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(ax4 f (e j) (emem j)).2.1)
  476 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=2176:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(aZv f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:tG Q wY+2*189*(regular f).card<=weight f+160*hE.natDegree+2176*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=392791392*q:=fun j a=>
  ugt hq height (sc j a)
 have dDc:3648*(extra f).card+160*hE.natDegree<=290000000/\(three f).card<=99880:=⟨mix73,n3⟩
 have qw:tG Q wY<=23132347690:=ufw hi dDc wt
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear*-hh;omega)
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4257:ℤ)*((Az z).card-(A:ℤ))<=477135999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 4257 21343 (392791392*q) 23132347690 477135999
   (agV q) (aqQ q hq) proper qcap upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
theorem dN8{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hexc:(extra f).card<=60000)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=434716)(mix73:3648*(extra f).card+476*hE.natDegree<=290000000)(safe:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F hE z)
  (pass:ch8 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card (ones f).card (uo7 f).card hE.natDegree):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=392700000*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=btD hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f) ((PB f).card+(ones f).card):=by
  unfold weight;have hA:A=1476421:=rfl
  rw[hA,h3,bmf,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+476*hE.natDegree
 have hW_eq:(W:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f)
    ((PB f).card+(ones f).card)+476*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*12639<=W:=by
  have t:=pass.1;rw[<- hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF<=W:=by
  clear*-roomS hi;omega
 have roomC:1048575*12634<=W-f.WF:=by
  have t:=pass.2.1;rw[<- hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*12639<=T+1:=by dsimp only[T];clear*-hq;omega
 have cr:q*12634<=T-H+1:=by dsimp only[T];clear*-hq height;omega
 have lowG:(aay 1048575 (W) 2176 q T 12639 1:ℤ)<=
   2*(Fintype.card (Tg wY (W) 2176 q T 12639):ℤ):=by
  exact_mod_cast (uki wY (W) 2176 q T 12639 (by decide) roomS).1
 have highG:2*(Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634):ℤ)<=
   (aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 2175 q (T-H) 12634 (by decide) roomC).2
 have se:(aay 1048575 (W) 2176 q T 12639 1:ℤ)=afL q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold afL T;push_cast;ring
 have ce:(aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ)=afK q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold afK T;push_cast;ring
 have pos:=eOX q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):LU q T H (Ie f i) (f.k i) =
   (Fintype.card (FC (Ie f i) 2176 q T):ℤ) -
    Fintype.card (FC (Ie f i-f.k i) 2175 q (T-H)):=by
  have hd:=aZv f i
  have r1:q*(2176+2*Ie f i)<=T+1:=ugp hq hd
  have r2:q*(2175+2*(Ie f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=TB (Ie f i) 2176 q T r1
  have b:=TB (Ie f i-f.k i) 2175 q (T-H) r2
  unfold LU;zify [hT] at a b;linarith only[a,b]
 have budget:(aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ) +
   2*bmc q hE.natDegree +
   2*((∑ i,LU q T H (Ie f i) (f.k i)) +
    ((ones f).card:ℤ)*(13797648*((T:ℤ)+2176*H+1)) +
    ((regular f).card:ℤ)*((MY 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q)+
    ((PB f).card:ℤ)*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-((uo7 f).card:ℤ)*4195200*((T:ℤ)+1)) <
   (aay 1048575 (W) 2176 q T 12639 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold aHd aye at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H)):ℤ) =
   (MY 4446 2176 189 12639:ℤ)*((T:ℤ)+2176*H+1)-21124009620*q:=by
  have hc:q*(12639+4*2176)<=T+2176*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 4446 2176 189 12639 q (T+2176*H) (by decide) (by decide) hc
  have tm:DG.usd 4446 2176 189 12639=126744057720:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [MY] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H)):ℤ) =
    13797648*((T:ℤ)+2176*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=aO0 f (uo7 f) (fyv f) T H hT
 have totalRows:=fyp f T H height
 have nr:Module.finrank K (uiU.Batch hE 2176 238 9653607176 (393230670*q+1) H)<=
   2415*5*(238*hE.natDegree*(393230670*q+1)+9653607176*(476*(42*q))):=by
  exact(uiU.bOc gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 476 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2176 238 9653607176 (393230670*q+1) H):ℤ)<=bmc q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold bmc;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T)) +
    ((regular f).card*Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H)) +
      (ones f).card*Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H))) +
    Fintype.card (ud2 ↥(PB f) 476 12639 T H (fun _=>1824)) +
    Module.finrank K (uiU.Batch hE 2176 238 9653607176 (393230670*q+1) H)+
    Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634) <
   Fintype.card (Tg wY (W) 2176 q T 12639) +
    (∑ i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 476 12639 T H (fun _=>1824) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(PB f)->I:=Subtype.val
 have emem (i:↥(PB f)):e i∈PB f:=i.property
 have eonto (i:I)(hi:i∈PB f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(PB f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (uty (uo7 f) i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact fyu f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let lU:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _=>189) (fun _=>1824)
 have num_full:
   (∑ i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (Ie f (hybrid j)) 2176 (lU j) 12639 q (T+2176*H))) +
    Fintype.card (ud2 ↥(PB f) 476 12639 T H (fun _=>1824)) +
    Module.finrank K (uiU.Batch hE 2176 238 9653607176 (393230670*q+1) H)+
    Fintype.card (Tg wY (W-wdeg wY f.F) 2175 q (T-mixed q f.F) 12634) <
   Fintype.card (Tg wY (W) 2176 q T 12639) +
    (∑ i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 476 12639 T H (fun _=>1824) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (Ie f (hybrid j)) 2176 (lU j) 12639 q (T+2176*H))) =
     (regular f).card*Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H))+(ones f).card*Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):Ie f (hybrid (.inl j))=4446:=(facts j).2.2.1
     simp only[hh,pp,uom.b0b,lU,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):Ie f (hybrid (.inr j))=6081:=(onefacts j).2.2.2.2.1
     simp only[hh,pp,uom.erk,lU,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (Tg wY (W-wdeg wY f.F) 2175 q (T-mixed q f.F) 12634) =
    Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,hybrid j=i/\lU j=189:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨.inl j,hj,rfl⟩
 have HO (i:I)(non:abZ f i≠0):
   (∃ j,hybrid j=i/\lU j=abZ f i)\/(∃ j,e j=i/\1824=abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈PB f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(ax4 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[abZ,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 have lm:W+(12639-4)*434716<2*9653607176:=by
  unfold W weight
  have hA:A=1476421:=rfl
  rw[hA];exact i4Q (by rw[h3];clear*-part;omega) n3 mix73
 have ln:T+(12639-4)*H<393230670*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=434716+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.caf
  (J:=12639) (JB:=12639) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 189 f.k (Ie f) (abZ f)
  lU (fun _=>1824) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro(j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro(j|j);exact(facts j).2.1;exact(onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(ax4 f (e j) (emem j)).2.1)
  476 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=2176:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(aZv f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:tG Q wY+2*189*(regular f).card<=weight f+476*hE.natDegree+2176*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=392791392*q:=fun j a=>
  ugt hq height (sc j a)
 have dDc:3648*(extra f).card+476*hE.natDegree<=290000000/\(three f).card<=99880:=⟨mix73,n3⟩
 have qw:tG Q wY<=23132347690:=ufw hi dDc wt
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear*-hh;omega)
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4257:ℤ)*((Az z).card-(A:ℤ))<=477135999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 4257 21343 (392791392*q) 23132347690 477135999
   (agV q) (aqQ q hq) proper qcap upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
namespace cQu
private theorem iVd{r n e d:ℕ}(hr:r+n<=2097152)(hn:n<=99880)(hc:3648*e+1350*d<=125000000) :
  2*(4257*1476421+189*r+998*n+1824*e)-1+1350*d+(12639-4)*434716<2*9571107176:=by
 have hs:=Nat.sub_le (2*(4257*1476421+189*r+998*n+1824*e)) 1
 linarith only[hr,hn,hc,hs]
theorem dN8{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hexc:(extra f).card<=60000)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=434716)(mix73:3648*(extra f).card+1350*hE.natDegree<=125000000)(safe:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F hE z)
  (pass:ch8 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card (ones f).card (uo7 f).card hE.natDegree):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=600007041*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=btD hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f) ((PB f).card+(ones f).card):=by
  unfold weight;have hA:A=1476421:=rfl
  rw[hA,h3,bmf,<-Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+1350*hE.natDegree
 have hW_eq:(W:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f)
    ((PB f).card+(ones f).card)+1350*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*12639<=W:=by
  have t:=pass.1;rw[<- hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF<=W:=by
  clear*-roomS hi;omega
 have roomC:1048575*12634<=W-f.WF:=by
  have t:=pass.2.1;rw[<- hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*12639<=T+1:=by dsimp only[T];clear*-hq;omega
 have cr:q*12634<=T-H+1:=by dsimp only[T];clear*-hq height;omega
 have lowG:(aay 1048575 (W) 2176 q T 12639 1:ℤ)<=
   2*(Fintype.card (Tg wY (W) 2176 q T 12639):ℤ):=by
  exact_mod_cast (uki wY (W) 2176 q T 12639 (by decide) roomS).1
 have highG:2*(Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634):ℤ)<=
   (aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 2175 q (T-H) 12634 (by decide) roomC).2
 have se:(aay 1048575 (W) 2176 q T 12639 1:ℤ)=afL q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold afL T;push_cast;ring
 have ce:(aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ)=afK q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold afK T;push_cast;ring
 have pos:=eOX q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):LU q T H (Ie f i) (f.k i) =
   (Fintype.card (FC (Ie f i) 2176 q T):ℤ) -
    Fintype.card (FC (Ie f i-f.k i) 2175 q (T-H)):=by
  have hd:=aZv f i
  have r1:q*(2176+2*Ie f i)<=T+1:=ugp hq hd
  have r2:q*(2175+2*(Ie f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=TB (Ie f i) 2176 q T r1
  have b:=TB (Ie f i-f.k i) 2175 q (T-H) r2
  unfold LU;zify [hT] at a b;linarith only[a,b]
 have budget:(aay 1048575 (W-f.WF) 2175 q (T-H) 12634 2:ℤ) +
   2*bmc q hE.natDegree +
   2*((∑ i,LU q T H (Ie f i) (f.k i)) +
    ((ones f).card:ℤ)*(13797648*((T:ℤ)+2176*H+1)) +
    ((regular f).card:ℤ)*((MY 4446 2176 189 12639)*((T:ℤ)+2176*H+1)-21124009620*q)+
    ((PB f).card:ℤ)*(723775*((T:ℤ)+1)+5000000000000*q+4195200*((T:ℤ)+1)+82039279200*H)-((uo7 f).card:ℤ)*4195200*((T:ℤ)+1)) <
   (aay 1048575 (W) 2176 q T 12639 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold aHd aye at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H)):ℤ) =
   (MY 4446 2176 189 12639:ℤ)*((T:ℤ)+2176*H+1)-21124009620*q:=by
  have hc:q*(12639+4*2176)<=T+2176*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 4446 2176 189 12639 q (T+2176*H) (by decide) (by decide) hc
  have tm:DG.usd 4446 2176 189 12639=126744057720:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [MY] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H)):ℤ) =
    13797648*((T:ℤ)+2176*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=aO0 f (uo7 f) (fyv f) T H hT
 have totalRows:=fyp f T H height
 have nr:Module.finrank K (uiU.Batch hE 2176 675 9571107176 (600537711*q+1) H)<=
   2852*5*(675*hE.natDegree*(600537711*q+1)+9571107176*(1350*(42*q))):=by
  exact(uiU.bOc gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1350 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2176 675 9571107176 (600537711*q+1) H):ℤ)<=bmc q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold bmc;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T)) +
    ((regular f).card*Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H)) +
      (ones f).card*Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H))) +
    Fintype.card (ud2 ↥(PB f) 476 12639 T H (fun _=>1824)) +
    Module.finrank K (uiU.Batch hE 2176 675 9571107176 (600537711*q+1) H)+
    Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634) <
   Fintype.card (Tg wY (W) 2176 q T 12639) +
    (∑ i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 476 12639 T H (fun _=>1824) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(PB f)->I:=Subtype.val
 have emem (i:↥(PB f)):e i∈PB f:=i.property
 have eonto (i:I)(hi:i∈PB f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(PB f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (uty (uo7 f) i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact fyu f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let lU:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _=>189) (fun _=>1824)
 have num_full:
   (∑ i,Fintype.card (aod (pad 12639) (Ie f i) 2176 (top f i) (uia.uo0 12639 2176 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (Ie f (hybrid j)) 2176 (lU j) 12639 q (T+2176*H))) +
    Fintype.card (ud2 ↥(PB f) 476 12639 T H (fun _=>1824)) +
    Module.finrank K (uiU.Batch hE 2176 675 9571107176 (600537711*q+1) H)+
    Fintype.card (Tg wY (W-wdeg wY f.F) 2175 q (T-mixed q f.F) 12634) <
   Fintype.card (Tg wY (W) 2176 q T 12639) +
    (∑ i,Fintype.card (aod (pad 12639-f.k i) (Ie f i-f.k i) 2175 (top f i) (uia.uo0 12639 2176 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 476 12639 T H (fun _=>1824) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (Ie f (hybrid j)) 2176 (lU j) 12639 q (T+2176*H))) =
     (regular f).card*Fintype.card (DG.aap 4446 2176 189 12639 q (T+2176*H))+(ones f).card*Fintype.card (uom.bcY 6081 2176 1824 12639 (T+2176*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):Ie f (hybrid (.inl j))=4446:=(facts j).2.2.1
     simp only[hh,pp,uom.b0b,lU,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):Ie f (hybrid (.inr j))=6081:=(onefacts j).2.2.2.2.1
     simp only[hh,pp,uom.erk,lU,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (Tg wY (W-wdeg wY f.F) 2175 q (T-mixed q f.F) 12634) =
    Fintype.card (Tg wY (W-f.WF) 2175 q (T-H) 12634):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,hybrid j=i/\lU j=189:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨.inl j,hj,rfl⟩
 have HO (i:I)(non:abZ f i≠0):
   (∃ j,hybrid j=i/\lU j=abZ f i)\/(∃ j,e j=i/\1824=abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈PB f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(ax4 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[abZ,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 have lm:W+(12639-4)*434716<2*9571107176:=by
  unfold W weight
  have hA:A=1476421:=rfl
  rw[hA];exact iVd (by rw[h3];clear*-part;omega) n3 mix73
 have ln:T+(12639-4)*H<600537711*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=434716+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.caf
  (J:=12639) (JB:=12639) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 189 f.k (Ie f) (abZ f)
  lU (fun _=>1824) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro(j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro(j|j);exact(facts j).2.1;exact(onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(ax4 f (e j) (emem j)).2.1)
  476 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=2176:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(aZv f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:tG Q wY+2*189*(regular f).card<=weight f+1350*hE.natDegree+2176*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=600098433*q:=fun j a=>
  ugt hq height (sc j a)
 have dDc:3648*(extra f).card+1350*hE.natDegree<=125000000/\(three f).card<=99880:=⟨mix73,n3⟩
 have qw:tG Q wY<=22967347690:=ufw hi dDc wt
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear*-hh;omega)
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4257:ℤ)*((Az z).card-(A:ℤ))<=312135999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 4257 21343 (600098433*q) 22967347690 312135999
   (agV q) (aqQ q hq) proper qcap upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end cQu
end ProximityPrize.SubmissionBinaryLower.une
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX.eAf
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
private theorem uow:
  oN 1048575 823 4571 824 =
   ![339900,186491800,0,195550545939100,120752462117394250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2C:
  oN 1048575 823 4571 4570 =
   ![3424731,8504739528,0,8917855888689483,27423005536225322470,0,0,0]:=by
 apply Iq 1048575 823 4571 824 1873 0 823 0 824 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uox:
  oN 1048575 823 4571 4571 =
   ![3425554,8508500638,0,8921799694269480,27441028727725908760,0,0,0]:=by
 rw[show (4571:ℕ)=4570+1 by decide,Xp,u2C]
 decide+kernel
private theorem uoy:
  ae3 1048575 823 4571 =
   (3425554,8508500638,8921799694269480,27441028727725908760):=by
 rw[uj1,uox];rfl
private theorem uot:
  oN 1048575 822 4566 823 =
   ![339076,185813648,0,194839453044776,120167232665365598,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2B:
  oN 1048575 822 4566 4565 =
   ![3416871,8475855416,0,8887568735720612,27299907535786545233,0,0,0]:=by
 apply Iq 1048575 822 4566 823 1871 0 822 0 823 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uou:
  oN 1048575 822 4566 4566 =
   ![3417693,8479607846,0,8891503439670431,27317869459317468968,0,0,0]:=by
 rw[show (4566:ℕ)=4565+1 by decide,Xp,u2B]
 decide+kernel
private theorem uov:
  ae3 1048575 822 4566 =
   (3417693,8479607846,8891503439670431,27317869459317468968):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 1519 823=1479213060/\tH 1519 823=1943763214230:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyn:
  rankKerD 1519 822=1477816064/\tH 1519 822=1941332808962:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyo:
  rankKerD 1518 822=1475655562/\tH 1518 822=1937539360619:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyp:
  rankKerD 1517 822=1473496705/\tH 1517 822=1933750906496:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyq:
  rankKerD 1605 823=1671368149/\tH 1605 823=2289464010086:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyr:
  rankKerD 1603 822=1665170882/\tH 1603 822=2278148533774:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyk:
  rankKerD 1882 823=2373090033/\tH 1882 823=3679285864872:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyl:
  rankKerD 1879 822=2362488884/\tH 1879 822=3657295254842:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def agV(q:ℕ):aax:=
 ⟨true,739,13654976103,40,153,427693,7595460143,(if q=1 then 21248339094 else 38700012971),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 1519 7862 8534490989 237708943 q (781434566*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(de:ℕ):ℕ:=
 3038*GJ+172*(regular f).card+384*de+726*(three f).card -
  1
noncomputable def tY {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 1519
 else if f.k i=1 then 1519
 else if f.k i=2 then (if i∈regular f then 1605 else 1519)
 else 1882
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 86 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 823:ℤ)*(T+1)-q*tH m 823 -
  ((rankKerD (m-k) 822:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 822)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 1519 0 +
 (n₁:ℤ)*Ka q T H 1519 1 +
 (nₑ:ℤ)*Ka q T H 1519 2 +
 (nᵣ:ℤ)*Ka q T H 1605 2 +
 (n₃:ℤ)*Ka q T H 1882 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ):ℤ:=
 let T:=781400000*q
 ((W+1)*(((T:ℤ)+1)*3425554-q*8508500638) -
  (((T:ℤ)+1)*8921799694269480-q*27441028727725908760)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*3417693-q*8479607846) -
  (((T:ℤ)-H+1)*8891503439670431-q*27317869459317468968)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*((MY 1605 823 86 4570:ℤ)*((T:ℤ)+823*H+1)-1312755557*q) +
  1016*5*(192*(de:ℤ)*(781591772*q+1)+3526627431*(384*(42*(q:ℤ)))))
def ug6(q:ℕ)(upper:Bool)(t n₀ n₁ n₃ nₑ de:ℤ):ℤ:=
 if q=1 then
  if upper then
   -855738802071910485176+2670576690466741*t+6750283366139908*n₀+3373858604597758*n₁-3174401910540704*n₃+4638932278*nₑ+834130118912640*de
  else
   -855738598944409172636+2670576834009847*t+6750278827745740*n₀+3373853884721422*n₁-3174436348712948*n₃-262288046*nₑ+834074998359936*de
 else
  if upper then
   -1711477603049436052650+5341153377515789*t+13500566723641098*n₀+6747717204877802*n₁-6348803817018906*n₃+9277864556*nₑ+1668260236757376*de
  else
   -1711477196794433427570+5341153664602001*t+13500557646852762*n₀+6747707765125130*n₁-6348872693363394*n₃-524576092*nₑ+1668149995651968*de
theorem unk(q:ℕ)(hq:q=1\/q=2)(upper:Bool)
  (t:ℤ)(n₀ n₁ n₃ nᵣ nₑ de:ℕ)(partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  RF q (3038*GJ-1+172*(nᵣ:ℤ)+384*(de:ℤ)+726*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ de =
  ug6 q upper t n₀ n₁ n₃ nₑ de:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part]<;>
  ring
private theorem usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ)
  (hp:0<q)(hi:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ nᵣ nₑ de)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de):
  0<RF q W WF H n₀ n₁ n₃ nᵣ nₑ de:=by
 have eq:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ nᵣ nₑ de =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ nᵣ nₑ de +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ nᵣ nₑ de<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
theorem ok9(q:ℕ)(hq:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ nₑ de:ℕ)
  (hv:nₑ+3*n₃<=299639)(deh:de<=434716)
  (row:3204800000000<=10000000*t+25276482*n₀+12633427*n₁-11886707*n₃+3123203*de):
  0<ug6 q false t n₀ n₁ n₃ nₑ de/\0<ug6 q true t n₀ n₁ n₃ nₑ de:=by
 rcases hq with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[deh,row,show (nₑ:ℤ)+3*n₃<=299639 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg nₑ,Int.natCast_nonneg de]
open Sc ucb LG BE sY lY Og
open uia (aod pad bmv)
open Ef (tM)
open ubx (A)
private theorem un8(W q T:ℕ)(h:1048575*4570<=W)(r:q*4570<=T+1):
  (aay 1048575 W 823 q T 4570 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*3425554-q*8508500638) -
    (((T:ℤ)+1)*8921799694269480-q*27441028727725908760):=by
 have ss:=ulF 1048575 W 823 q T 4570 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*4565<=W-WF)(r:q*4565<=T-H+1):
  (aay 1048575 (W-WF) 822 q (T-H) 4565 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*3417693-q*8479607846) -
    (((T:ℤ)-H+1)*8891503439670431-q*27317869459317468968):=by
 have cs:=ulF 1048575 (W-WF) 822 q (T-H) 4565 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem un7{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
    (if i∈s0 then Ka q T H 1519 0 else 0) +
    (if i∈s1 then Ka q T H 1519 1 else 0) +
    (if i∈s2e then Ka q T H 1519 2 else 0) +
    (if i∈s2r then Ka q T H 1605 2 else 0) +
    (if i∈s3 then Ka q T H 1882 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,tY]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,tY]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,tY]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,tY]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (Az:Finset I)(many:GJ<=Az.card)(forced:three f⊆Az)
  (de:ℕ):
  ufJ f de < 2*192*de + ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*tY f i else 2*ufg f i) =
    (if i∈Az then 3038 else 0)+(if i∈regular f then 172 else 0) +
    (if i∈three f then 726 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,tY]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,tY]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,tY]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,tY]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   3038*(Az.card:ℤ)+172*((regular f).card:ℤ)+726*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f de:ℤ) =
   3038*GJ-1+172*((regular f).card:ℤ)+726*((three f).card:ℤ)+384*de:=by
  unfold ufJ GJ;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,hsum,hW]
 have hA:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(GJ:ℤ)=1476421:=rfl
 rw[hA6430];omega
theorem byR{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=434716)(safe:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F hE z)
  (wfLo:5242874<=f.WF)(evCap:tM f+3*(three f).card<=299639)
  (aw:0<=2551483-((f.WF:ℤ)-5242874)-172*count f.k 0-172*count f.k 1+1070*count f.k 3+384*hE.natDegree)
  (row:3204800000000<=10000000*((f.WF:ℤ)-5242874)+25276482*count f.k 0+12633427*count f.k 1-11886707*count f.k 3+3123203*hE.natDegree):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=781400000*q
 let W:=ufJ f hE.natDegree
 have height:H<=42*q:=window.height
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f kcap
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 have ee:exc2.card=tM f:=by clear*-hpart part;omega
 have hEvCap:exc2.card+3*count f.k 3<=299639:=by rw[ee,<- h3eq];exact evCap
 have dLW:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ hE.natDegree hEvCap deg row
 have hWint:(W:ℤ)=3038*GJ-1+172*((regular f).card:ℤ)+384*(hE.natDegree:ℤ)+726*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,GJ];rw[h3eq];omega
 have hs9:1048575*4570<=W/\1048575*4565<=W-f.WF/\f.WF<=W:=by
  clear*-hWint hpart hEvCap aw wfLo
  unfold GJ at hWint
  omega
 obtain⟨hsr,hcr,hWle⟩:=hs9
 have hp0:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ dLW.1
 have hp1:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_left rfl,<- hWint,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ dLW.2
 have hpos:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree
   (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hrt:q*4570<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*4565<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   Ka q T H (tY f i) (f.k i) =
    (Fintype.card (FC (tY f i) 823 q T):ℤ) -
     Fintype.card (FC (tY f i-f.k i) 822 q (T-H)):=by
  have hd:tY f i<=1882:=by unfold tY;split_ifs<;>omega
  have hr1:q*(823+2*tY f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(822+2*(tY f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (tY f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=TB (tY f i) 823 q T hr1
  have b:=TB (tY f i-f.k i) 822 q (T-H) hr2
  unfold Ka;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 823 q T 4570 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 822 q (T-H) 4565 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:= ↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):tY f r.val=1605:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[tY,hr,r.property]
 have rr:(Fintype.card (DG.aap 1605 823 86 4570 q (T+823*H)):ℤ) =
   (MY 1605 823 86 4570:ℤ)*((T:ℤ)+823*H+1)-1312755557*q:=by
  have hc:q*(4570+4*823)<=T+823*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 1605 823 86 4570 q (T+823*H) (by decide) (by decide) hc
  have tm:DG.usd 1605 823 86 4570=7876533342:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 1605 823 86 4570 q (T+823*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [MY] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch hE 823 192 3526627431 (781591772*q+1) H)<=
   1016*5*(192*hE.natDegree*(781591772*q+1)+3526627431*(384*(42*q))):=by
  exact(uiU.bOc gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 384 height)) _))
 have hsurp:
   (∑ i:I,Fintype.card (FC (tY f i) 823 q T))+
   (regular f).card*Fintype.card (DG.aap 1605 823 86 4570 q (T+823*H))+
   Module.finrank K (uiU.Batch hE 823 192 3526627431 (781591772*q+1) H)+
   Fintype.card (Tg wY (W-wdeg wY f.F) 822 q (T-mixed q f.F) (4570-5)) <
   Fintype.card (Tg wY W 823 q T 4570)+
   (∑ i:I,Fintype.card (FC (tY f i-f.k i) 822 q (T-H))):=by
  rw[f.fw]
  have bbd:
    (aay wY (W-f.WF) 822 q (T-H) 4565 2:ℤ) +
    2*((∑ i:I,Ka q T H (tY f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (DG.aap 1605 823 86 4570 q (T+823*H)) +
    1016*5*(192*(hE.natDegree:ℤ)*(781591772*q+1)+3526627431*(384*(42*(q:ℤ))))) <
    (aay wY W 823 q T 4570 1:ℤ):=by
   rw[un7 f T H kcap,rr]
   change (aay 1048575 (W-f.WF) 822 q (T-H) 4565 2:ℤ)+_ <
    (aay 1048575 W 823 q T 4570 1:ℤ)
   rw[hse,hce]
   unfold RF at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at bbd
  have h1:2*(Fintype.card (Tg wY (W-f.WF) 822 q (T-H) 4565):ℤ)<=
    (aay wY (W-f.WF) 822 q (T-H) 4565 2:ℤ):=by exact_mod_cast hhigh
  have h2:(aay wY W 823 q T 4570 1:ℤ)<=
    2*(Fintype.card (Tg wY W 823 q T 4570):ℤ):=by exact_mod_cast hlow
  change _+Fintype.card (Tg wY (W-f.WF) 822 q (T-H) 4565) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at bbd
  linarith only[bbd,nr,h1,h2]
 have hdepth (i:I):tY f i<=1882:=by unfold tY;split_ifs<;>omega
 have full (i:I):Fintype.card (aod (pad 4570) (tY f i) 823 823 (uia.uo0 4570 823 823) q T)=
   Fintype.card (FC (tY f i) 823 q T):=by
  have u:=hdepth i
  rw[uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have full' (i:I):Fintype.card (aod (pad 4570-f.k i) (tY f i-f.k i) 822 823 (uia.uo0 4570 823 823-5) q (T-H))=
   Fintype.card (FC (tY f i-f.k i) 822 q (T-H)):=by
  have lim:=hdepth i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
  omega
 have eaV (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.aWw (f.k r.val) (tY f r.val) 823 86 4570 q (T+823*H)))=
   (regular f).card*Fintype.card (DG.aap 1605 823 86 4570 q (T+823*H)):=by
  simp only[eaV,hRdepth,uom.b0b,Finset.sum_const,Finset.card_univ,hRcard,smul_eq_mul]
 have lm:W+(4570-4)*434716<2*3526627431:=by
  clear*-deg n3 hpart h3eq
  unfold W ufJ GJ
  omega
 have ln:T+(4570-4)*H<781591772*q+1:=by unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=434716+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.caf
  (W:=W) (J:=4570) (JB:=4570) (bd:=192) (s:=823) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 86 f.k (tY f) (ufg f) (fun _=>86) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (eaV r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>823) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(hdepth i).trans (by decide)) (fun _=>by decide)
  gate hwcap lm ln (by
   have v2:Fintype.card (ud2 Empty 0 4570 T H (fun _=>0))=0:=by simp [ud2]
   have v7:Fintype.card (ud7 Empty 0 4570 T H (fun _=>0) (fun _=>0))=0:=by simp [ud7]
   simp only[full,full',tt,v2,v7,add_zero]
   rw[<- tt] at hsurp
   exact hsurp)
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=781434566*q:=by
  intro j a
  have:T+823*H<=781434566*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have hWmax:tG Q wY<=8534490989:=by
  have h1:tG Q wY+172*(regular f).card <=
    W+823*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ GJ at h1
  omega
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp hi').2
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (un6 f kcap wfLo hi (Az z) many (forced z hzS) hE.natDegree)
 have hDef: ∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1519:ℤ)*((Az z).card-(GJ:ℤ))<=237708943:=by
  intro z hz
  have hsite (i:I):
    (3038:ℤ)+823*ucU.charge (f.k i) +
     (if i∈three f then (726:ℤ) else 0) <=
     Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold UL tY at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hcg:=urQ f kcap (Az z)
  have hgg:=gap z hz
  rw[<- hcg] at hgg
  have hfl:wY-1<=f.WF:=f.lower
  have hintW:(tG Q wY:ℤ)+172*((regular f).card:ℤ) <=
    (3038*GJ-1+172*((regular f).card:ℤ) +
     384*hE.natDegree+726*((three f).card:ℤ)) +
    823*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _<=(237708943:ℤ)
  dsimp only[GJ] at hintW ⊢
  have di:(hE.natDegree:ℤ)<=434716:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hz;omega
  rw[<- hcg] at gi
  linarith only[hintW,hsumL,gi,di]
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 1519 7862 (781434566*q) 8534490989 237708943
   (agV q) (aqQ q hq) qn (qd.trans (by decide)) hSeed hWmax roots
   (fun z hz=>hDef z (Finset.mem_sdiff.mp hz).1)
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left hEcard cost
end ProximityPrize.SubmissionBinaryLower.ueX.eAf
