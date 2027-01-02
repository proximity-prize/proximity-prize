import ProximityPrize.SubmissionBinaryLower.SharpThin69Core
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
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
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hexc:(PB f).card<=80000)
  (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=408527907*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=btD hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f) (PB f).card:=by
  unfold weight;have hA:A=1476421:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(16503+2820)+2820*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476421:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16503+2820-5)+2819*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16503+2820)+h*2820<=T+1:=ugw hq height hseed
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=ugv hq height hseed
 have lowG:ag4 1048575 (weight f) 2820 q T 16503 d.natDegree h 1 <=
   2*(Fintype.card (SU wY (weight f) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact(ufl 1048575 (weight f) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (SU wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ) <=
   ag4 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact(ufl 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:ag4 1048575 (weight f) 2820 q T 16503 d.natDegree h 1=afL q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),Vi]
  dsimp only[afL,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:ag4 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=afK q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),VA,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[afK,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):LU q T H (Ie f i) (f.k i) =
   (Fintype.card (FC (Ie f i) 2820 q T):ℤ) -
    Fintype.card (FC (Ie f i-f.k i) 2819 q (T-H)):=by
  have hd:=aZv f i
  have r1:q*(2820+2*Ie f i)<=T+1:=ugp hq hd
  have r2:q*(2819+2*(Ie f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=TB (Ie f i) 2820 q T r1
  have b:=TB (Ie f i-f.k i) 2819 q (T-H) r2
  unfold LU;zify [hT] at a b;linarith only[a,b]
 have budget:ag4 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2 +
   2*((∑ i,LU q T H (Ie f i) (f.k i)) +
    ((regular f).card:ℤ)*((MY 6853 2820 1301 16503)*((T:ℤ)+2820*H+1)-218561223091*q)+
    ((PB f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H)) <
   ag4 1048575 (weight f) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold KX aye at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.aap 6853 2820 1301 16503 q (T+2820*H)):ℤ) =
   (MY 6853 2820 1301 16503:ℤ)*((T:ℤ)+2820*H+1)-218561223091*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 6853 2820 1301 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:DG.usd 6853 2820 1301 16503=1311367338546:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 6853 2820 1301 16503 q (T+2820*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [MY] at ct ⊢
  linarith only[ct]
 have td:=aO0 f T H hT
 have num_surp:
   (∑ i,Fintype.card (FC (Ie f i) 2820 q T)) +
    (regular f).card*Fintype.card (DG.aap 6853 2820 1301 16503 q (T+2820*H)) +
    Fintype.card (ud2 ↥(PB f) 2820 19323 T H (fun _=>1351)) +
    Fintype.card (SU wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h) <
   Fintype.card (SU wY (weight f) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (FC (Ie f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(PB f)->I:=Subtype.val
 have emem (i:↥(PB f)):e i∈PB f:=i.property
 have eonto (i:I)(hi:i∈PB f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(PB f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 1 H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (FC (Ie f i) 2820 q T)) +
    (∑ j,Fintype.card (DG.aap (Ie f (r j)) 2820 1301 16503 q (T+2820*H))) +
    Fintype.card (ud2 ↥(PB f) 2820 19323 T H (fun _=>1351)) +
    Fintype.card (SU wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) <
   Fintype.card (SU wY (weight f) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (FC (Ie f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 2820 19323 T H (fun _=>1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (DG.aap (Ie f (r j)) 2820 1301 16503 q (T+2820*H))) =
    (regular f).card*Fintype.card (DG.aap 6853 2820 1301 16503 q (T+2820*H)):=by
   exact ugx (fun j=>Ie f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (SU wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) =
    Fintype.card (SU wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,r j=i/\(1301:ℕ)=1301:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨j,hj,rfl⟩
 have HO (i:I)(non:abZ f i≠0):
   (∃ j,r j=i/\1301=abZ f i)\/(∃ j,e j=i/\1351=abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈PB f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(ax4 f i he).2.2.symm⟩
  ·simp[abZ,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=diK
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1301 f.k (Ie f) (abZ f)
  (fun _=>1301) (fun _=>1351) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>1) (fun _=>by decide) Ln er5 Lb Lf (fun j=>(ax4 f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=408646347*q:=fun j a=>
  ugt hq height (sc j a)
 have dDc:(PB f).card<=80000/\(three f).card<=99880:=⟨hexc,n3⟩
 have qw:tG Q wY<=30202317344:=ufw hi dDc wt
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
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5552:ℤ)*((Az z).card-(A:ℤ))<=458679999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 5552 27783 (408646347*q) 30202317344 458679999
   (agV q) (aqQ q hq) proper qcap upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.u1U
