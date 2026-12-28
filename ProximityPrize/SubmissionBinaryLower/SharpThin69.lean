import ProximityPrize.SubmissionBinaryLower.SharpThin69Core
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5666000) (n3:(three f).card<=93013)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (aj:(udc f).card<=80000)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (une.uo7 f).card):
  YNB u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=YPr d
 let T:=341335695*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have a7:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have al:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) a7
 obtain ⟨part,h3⟩:=ugn f kcap
 have a8:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (udc f).card:=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3];exact uf1 (regular f).card _ _ _ _ _ part
 have roomS:1048575*(16503+2820)+2820*d.natDegree<=weight f:=by
  have:=pass.1;rw[← a8] at this;exact_mod_cast this
 have a9:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(16503+2820-5)+2819*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← a8] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub a9];linarith only[this]
 have sr:q*(16503+2820)+h*2820<=T+1:=ugw hq height a7
 have cr:q*(16503+2820-5)+h*2819<=T-H+1:=ugv hq height a7
 have lowG:JrJ 1048575 (weight f) 2820 q T 16503 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have ak:2*(Fintype.card (yR4 wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 2820 q T 16503 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub a9,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq al height a7 _ _ _ _ _ _ _ _ pass
 have am:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 2820 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 2819 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2820+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2819+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2820 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2819 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q)+
    ((udc f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H) - ((une.uo7 f).card:ℤ)*5635021*((T:ℤ)+1)) <
   JrJ 1048575 (weight f) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← a8,← am] at pos
  have ai:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[ai] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.YMH 6840 2820 1288 16503 q (T+2820*H)):ℤ) =
   (feeRows 6840 2820 1288 16503:ℤ)*((T:ℤ)+2820*H+1)-216733778940*q:=by
  have hc:q*(16503+4*2820)<=T+2820*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 6840 2820 1288 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:ubo.usd 6840 2820 1288 16503=1300402673640:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.YMH 6840 2820 1288 16503 q (T+2820*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f (une.uo7 f) (une.K6h f) T H hT
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2820 q T)) +
    (regular f).card*Fintype.card (ubo.YMH 6840 2820 1288 16503 q (T+2820*H)) +
    Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=> 1351)) +
    Fintype.card (yR4 wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=> 1351) (une.uty (une.uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,ak,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)->I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 (une.uty (une.uo7 f) i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:YN4 K)^r*L:=by
  by_cases p:i.val∈une.uo7 f
  ·rw[une.uty,if_pos p]
   exact une.K6j f le_rfl _ p
  ·rw[une.uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2820 q T)) +
    (∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H))) +
    Fintype.card (ud2 ↥(udc f) 2820 19323 T H (fun _=> 1351)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 2820 19323 T H (fun _=> 1351) (une.uty (une.uo7 f))):=by
  have tc:(∑ j,Fintype.card (ubo.YMH (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H))) =
    (regular f).card*Fintype.card (ubo.YMH 6840 2820 1288 16503 q (T+2820*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1288:ℕ)=1288:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1288=missDepth f i)\/(∃ j,e j=i/\1351=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=K8m
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1288 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1288) (fun _=> 1351) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (une.uty (une.uo7 f)) (fun _=>by unfold une.uty;split<;>decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=341454135*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: (udc f).card<=80000/\(three f).card<=93013:=⟨aj,n3⟩
 have qw:ubm Q wY<=30137952964:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have ab:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z ab
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z ab))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5552:ℤ)*((Az z).card-(A:ℤ))<=443170000:=by
  have ab:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z ab) aj wt ordQ (gap z ab)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5552 27783 (341454135*q) 30137952964 443170000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.u1U
