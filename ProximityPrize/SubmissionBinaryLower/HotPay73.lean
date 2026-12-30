import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.HotBase73
import ProximityPrize.SubmissionBinaryLower.ExcRows73
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
private theorem K9 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq:∀j,g j=m):
  (∑j,Fintype.card (ubo.ATL (g j) s b J T))=
  n*(AEF m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.CRD m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
open uht
namespace uiv.Exc73
open ub7.u3ZH
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
open ueF
private theorem ufr:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1))=783756:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=20614769389:=by
 decide+kernel
private theorem Bcj (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=>354)):ℤ) -
   Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=>354) (fun _=>2))<=
   n*(1567512*((T:ℤ)+1)+20614769389*H):=by
 have single:
   (∑ i:Fin 354,(((ugH 1860 25000 T H i.val).card:ℤ)-(ugN 1860 25000 T H 2 i.val).card))<=
    1567512*((T:ℤ)+1)+20614769389*H:=by
  have ACa:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
    1567512*((T:ℤ)+1)+20614769389*H:=by
   have A4x:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=25000+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1860:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=>354)):ℤ)=
   (n:ℤ)*(∑ i:Fin 354,((ugH 1860 25000 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=>354) (fun _=>2)):ℤ)=
   (n:ℤ)*(∑ i:Fin 354,((ugN 1860 25000 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem u7J {x y u v W R C AQr RA Acf er ec:ℕ} {ct dt cost discount AUr:ℤ}
  (h1:u<=2*x) (h2:2*y<=v) (h3:2*(AQr:ℤ)<=ct) (h4:(RA:ℤ)+discount<=dt)
  (h5:2*(Acf:ℤ)<=cost)
  (h6:(er:ℤ)-ec<=AUr)
  (p:(v:ℤ)+2*(((W:ℤ)-R)+C+AUr+dt)+ct+cost-2*discount<(u:ℤ)):
  W+C+er+(Acf+(AQr+RA))+y<x+R+ec:=by omega
theorem FEQ (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*1860) (260000000*q+1860*H)):ℤ)<=uky q H e β:=by
 have t:=Epo e (β*1860) (260000000*q+1860*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (ACs:5242874<=f.WF) (ALl:f.WF<=5618604)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F) (US:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:Cwy f U S P t p β)
  (small:count f.k 0+count f.k 1+count f.k 3<=112051/\B<=120000000) (E:Type) [Fintype E] (AQr:(2:ℤ)*Fintype.card E<=A9A q o d)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
  let H:=UT q f.F
  let T:=260000000*q
  let W:=BCd f U L t.natDegree B+9300*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (sS (jQ f U i) 1860 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f U r.val) 1860 354 12149 (T+1860*H)))+
     Fintype.card (ud2 (Fin (uhu f).card) 1860 25000 T H (fun _=>354))+
     Fintype.card (Rows e (β*1860) (T+1860*H)⊕E⊕p.Charge 1860 12149 (T+1860*H) 6862 9761)+
     Fintype.card (AMF wY (W-AAE wY f.F) 1859 q (T-H) 12144)<
    Fintype.card (AMF wY W 1860 q T 12149)+
     (∑ i,Fintype.card (sS (jQ f U i-f.k i) 1859 q (T-H)))+
     Fintype.card (ud7 (Fin (uhu f).card) 1860 25000 T H (fun _=>354) (fun _=>2)):=by
  let H:=UT q f.F
  let T:=260000000*q
  let W:=BCd f U L t.natDegree B+9300*e
  have AGG:=u8B f hq ACs U L t.natDegree B o d e β bl height lower _ rfl (part f US) pass
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have ByC:708*1804152<=708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have D14:=part f US;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at D14;omega
  have hd:1048575*12149<=W/\1048575*12144<=W-f.WF/\f.WF<=W:=by
   unfold W BCd ufJ A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*12149<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*12144<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f U i) (f.k i)=
     (Fintype.card (sS (jQ f U i) 1860 q T):ℤ) -
      Fintype.card (sS (jQ f U i-f.k i) 1859 q (T-H)):=by
   have hd:jQ f U i<=8144:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(1860+2*jQ f U i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1859+2*(jQ f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f U i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f U i) 1860 q T hr1
   have b:=udb (jQ f U i-f.k i) 1859 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 1860 q T 12149 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 1859 q (T-H) 12144 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f U r.val=4426:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f U r.val) 1860 354 12149 (T+1860*H)))=
     (regular f).card*(AEF 4426 1860 354 12149*(T+1860*H+1)):=by
   exact K9 4426 1860 354 12149 (T+1860*H) (by decide)
    (by decide) _ (fun r:R=>jQ f U r.val) BO6 hRdepth
  dsimp only
  rw[f.fw,B4t,Fintype.card_sum,Fintype.card_sum]
  have ASi:(AUh wY (W-f.WF) 1859 q (T-H) 12144 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f U i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1)+
      ((uhu f).card:ℤ)*(1567512*((T:ℤ)+1)+20614769389*H)+AsB q H (count f.k 0) U.card t.natDegree)+A9A q o d+
       uky q H e β-2*ula q H U.card t.natDegree β<
     (AUh wY W 1860 q T 12149 1:ℤ):=by
    rw[un7 f U u1 T H US]
    change (AUh 1048575 (W-f.WF) 1859 q (T-H) 12144 2:ℤ)+_+_+_-_<
     (AUh 1048575 W 1860 q T 12149 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at AGG
    dsimp only[T,H,W,yY,uhu,BCd] at AGG ⊢
    push_cast at AGG ⊢
    linarith only[AGG]
  simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
  have BHC:(((regular f).card*(AEF 4426 1860 354 12149*(T+1860*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1):=by
    push_cast;ring
  rw[<-BHC] at ASi
  exact u7J BPj BY0 AQr rule (FEQ q H e β) (Bcj (uhu f).card T H hT) ASi
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (VJ)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (MG)
open udj (regular three interpolate)
open ucg (count)
open ubx (Tg udz)
open udo (AQc)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Qc Sv
open uht
namespace uiv.Exc73
open ueF
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
section
theorem EYH (hq:q=1\/q=2) (ACs:5242874<=f.WF) (ALl:f.WF<=5618604)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F) (US:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:Cwy f U S P t p β)
  (Frn:e<=10902/\ (uhu f).card<=300000)
  (small:count f.k 0+count f.k 1+count f.k 3<=112051/\B<=120000000) (E:Type) [Fintype E] (AQr:(2:ℤ)*Fintype.card E<=A9A q o d)
  (ready:ub7.ulB.A8R f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀z∈S,three f⊆Az z)
  (APy:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+APy z)
  (Bri:∀ z∈S,∀ i,f.k i=0→i∈Az z->(AQS f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 1).eval z≠0)
  (sz:7000000000<=S.card) (tl:∀z∈S,1860*VJ f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)<=224000000)
  (tr:t.natDegree<=6388) (eff:effective f U L t.natDegree B<=22500000000)
  (YU:ub7.Brk E f.F BinaryIRSProfile.domain (Tg Kc Kl q)
   (high f) S P t 1860 19589 wY (effective f U L t.natDegree B)
   (260000000*q+1860*UT q f.F) 14432 APy):uj2 Kc Kl q S P Az:=by
  let H:=UT q f.F
  let T:=260000000*q
  let W:=BCd f U L t.natDegree B
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have A5i:=u8x f hq ACs ALl height lower US U S P t p u1 ed dd L B o d e β bl rule small E AQr pass
  have vK:T+1860*H+H<Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have CjN:T+1860*H+(12149+4*1860)*H<S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[<-udz]
   exact p.force i hi z hz
  have A5B:wY*(12149+4*1860)<=W+1860*(f.WF-(wY-1)):=by
   have ByC:708*1804152<=708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have D14:=part f US;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at D14;omega
   unfold W BCd ufJ A48 wY
   omega
  obtain ⟨ex,he,cover⟩:=uex (uhu f)
  have kh (j:Fin (uhu f).card):f.k (ex j)=2:=(Finset.mem_filter.mp (he j)).2.1
  have KG (j:Fin (uhu f).card):ueK.yY f (ex j):=by
   by_contra ok
   exact (Finset.mem_filter.mp (he j)).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
  have xt (j:Fin (uhu f).card):
    ∃L:AEG K,L≠0/\Bounds L 0 2 H/\
     (localized (BinaryIRSProfile.domain (ex j)) (Tg Kc Kl q (ex j)) f.fc).coeff 0=(Polynomial.X:AEG K)^3*L:=by
   obtain ⟨L,ne,bd,eq⟩:=ukE f (show UT q f.F<=H from le_rfl) (ex j) (KG j)
   rw[kh j] at bd eq
   exact ⟨L,ne,bd,eq⟩
  choose lg hn hb hx using xt
  have Ium:t.natDegree<Fintype.card K:=by rw[BF64.card_ext3];omega
  have D3A:(W+9300*e)/(wY-1)<=25000:=by
   change W+1860*(f.WF-1048574)<=_ at eff
   rw[show wY=1048575 by rfl]
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=ub7.Rky
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1860) (q:=q) (T:=T) (H:=H) (J:=12149) (d:=6862)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f U) (ufg f)
   (Subtype.val:R->I) (fun _=>354) (regular f) 354
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   ex kh
   (fun i hi=>by
    by_cases hr:i∈regular f
    .exact .inl ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    have hm:i∈uhu f:=by by_contra hh;exact hi (by simp[ufg,hr,hh])
    obtain ⟨j,hj⟩:=cover i hm
    exact .inr ⟨j,hj,by simp[ufg,hr,hm]⟩)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.BCh
   (urD f.F f.slope (f.degree 0) f.Uu) f.Uu f.degree f.ord f.ATb
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) lg hx hn hb KG D3A (by decide) U S P t p vK
   Ium CjN (by unfold H;omega) (by decide) (by decide)
   (high f) (by intro i hi;have h:f.k i=2:=(Finset.mem_filter.mp hi).2;simp[jQ,ALw,h]<;>decide) YU rfl rfl rfl A5B ready A5i
  clear A5i A5B rule ready pass
  have B5C:E.card<=2097152*(42*q):=by
   have Bdq:Fintype.card R<=2097152:=by
    rw[BO6];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
   exact ZJ.trans (Nat.mul_le_mul Bdq height)
  have Bhh:∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q:=by
   intro j a
   have:T+1860*H<=260092400*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=24500000000:=by
   change W+1860*(f.WF-1048574)<=_ at eff
   rw[show wY-1=1048574 by decide] at wt
   omega
  have Bhg:∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   refine roots z he hz (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i) (Bri z hz) ?_
   have FKN:=un6 f U u1 US ACs ALl _ (Az z) (le_refl _) (many z hz) (ACC z hz) (joint z hz)
   unfold W BCd
   have hl:=low z hz
   unfold ufJ A48 at FKN ⊢
   omega
  have BHB:(W:ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+11378*U.card+7440*t.natDegree+B:=by
   unfold W BCd ufJ A48
   omega
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(4072:ℤ)*((Az z).card-(A48:ℤ))<=437000000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (8144:ℤ)+1860*ucU.charge (f.k i)+
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (11378:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have o:=ord i (fun hk h=>Bri z hz i hk hi (by rw[h,eval_zero]))
    have hk:=US i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold ub7.AAO ALw jQ at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hj:i∈U
    .have h:=u1 i hj
     have nr:=notreg (by omega)
     simp[h,hj,three,nr] at o ⊢
     omega
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
   have A02:=Finset.sum_le_sum (fun i hi=>hsite i hi)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ACC z hz),
    <-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
    <-Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at A02
   simp only[nsmul_eq_mul] at A02
   have hcg:=urQ f US (Az z)
   have hgg:=tl z hz
   rw[<-hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have BbD:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at BbD
   rw[BHB,show ((wY-1:ℕ):ℤ)=1048574 by decide] at BbD
   push_cast at A02 ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
   have bb:=low z hz
   have MDL:=Frn.2
   omega
  exact ⟨Q,E,qn,qd,B5C,Bhh,Bhi,Bhg,BiU⟩
end
section
open ucb
theorem Azh (hq:q=1\/q=2) (ACs:5242874<=f.WF) (ALl:f.WF<=5618604)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F) (US:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (ABI:Bool) (bl:β<=1) (rule:Cwy f U S P t p β)
  (Frn:e<=10902/\ (uhu f).card<=300000)
  (small:count f.k 0+count f.k 1+count f.k 3<=112051/\B<=120000000)
  (ready:ub7.ulB.A8R f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 ABI d) e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀z∈S,three f⊆Az z)
  (APy:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+APy z)
  (Bri:∀ z∈S,∀ i,f.k i=0→i∈Az z->(AQS f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 1).eval z≠0)
  (sz:100000000000<=S.card) (tl:∀z∈S,1860*VJ f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)<=224000000)
  (tr:t.natDegree<=6388) (eff:effective f U L t.natDegree B<=22450000000)
  (mode:(o=0/\d=0/\APy=0)\/(o=1/\36<=d/\d<=10664/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=375730/\
     g.CxI A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI ABI) APy)):
  AFe Kc Kl q S P Az (4580000000000000000*q):=by
 apply EaW hq
 have A4H (E:Type) [Fintype E] (AQr:(2:ℤ)*Fintype.card E<=A9A q o (ub7.ufN.ue2 ABI d)) (YU:ub7.Brk E f.F BinaryIRSProfile.domain (Tg Kc Kl q)
   (high f) S P t 1860 19589 wY (effective f U L t.natDegree B)
   (260000000*q+1860*UT q f.F) 14432 APy):
   uj2 Kc Kl q S P Az:=
  EYH f hq ACs ALl height lower US U S P t p u1 ed dd L B o (ub7.ufN.ue2 ABI d) e β bl rule Frn small E AQr ready pass
    Az deg van many agree ACC APy low Bri (by omega) tl tr (by omega) YU
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 .exact A4H Empty (by simp[A9A,ub7.ufN.ue2]) (ub7.GAv _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 1860 (ub7.ufN.ufI ABI) 19589 q (ub7.uAQk.height (d+1)))<=A9A q 1 (ub7.ufN.ue2 ABI d):=by
  simp only[A9A,Nat.cast_one,mul_one]
  exact ub7.uAQk.u1q ABI q d hlo
 apply A4H _ hc
 obtain ⟨l,u⟩:=floor f US
 have H:20500000000<=effective f U L t.natDegree B:=by
  have D14:=part f US
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at D14
  unfold effective BCd ufJ A48
  omega
 rw[<-ge]
 exact ub7.uAQk.u7L (ub7.ufN.ufI ABI) (by cases ABI<;>decide) g wY _ 19589 14432 APy A BinaryIRSProfile.domain (Tg Kc Kl q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
section ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
section
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem OTa {A:Type} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (extra:Ajn K w W s q T→ₗ[K] (A->K))
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+Fintype.card A+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*regularPrimary r+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u))/\extra u=0:=by
 classical
 let U:=AJh w W s q T J d.natDegree (AND d)->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=ud7 B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((BJn d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(BJn d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] EsU K s JB T H (AWH i):=
  (ug8.urh (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](ud2 B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod (BDt.prod (extra.comp BAt)))
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.FW3 (by omega) _ _ (hy (KG r)) fc F heq height AY6 slope (lY r) j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (BJn d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:BJn d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (BJn d w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.FW4 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K)×((ud2 B s JB T H AWH->K)×(A->K))))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GBp F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (GBc hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl h le_rfl
   .exact (HDN dn dp hw (bx i) (byv i) (hy (KG i)) u j).mono le_rfl h le_rfl
  exact ug8.GBQ (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 .exact congrArg (fun p=>p.2.2.2) zero
theorem OTZ {A:Type} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (extra:Ajn K w W s q T→ₗ[K] (A->K))
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (AJg (reg r)) s (AJv r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+Fintype.card A+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u))/\extra u=0:=
 OTa hw hs hH hJB x y hy orders AJg reg KG AJv
  (fun r=>AJg (reg r)) AWH fc F heq height ADE slope inv Ai0 d dn dp
  Kw AY6 ord ATb a L db hd A6n ha hL lY extra AN3
end
end ProximityPrize.SubmissionBinaryLower.uda
end ProofsThinGraded69
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem OhS {w W WF s q T H J:ℕ} {AB3:K->ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I)
  (AZg:Finset I) (depth depthE:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (ex:E->I)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i) \/(∃ j:E,ex j=i/\depthE=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:AEG K)^3*L j)
  (CWg:∀j:E,BW5 (localized (x (ex j)) (y (ex j)) fc)
    ((X:AEG K)^3) (L j) depthE (A4t (x (ex j)) (y (ex j)) u))
  (S:Finset K) (lN:K->K[X]) (t:K[X])
  (ZI:(∀i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s)) ->
    (∀k i,(((resultant F (source q T u) 1 s).coeff k).coeff i).natDegree<=T+s*H) ->
    Vi (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)) ->
    EZK x S lN t AB3 F (source q T u)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,z∈S ->∀ (AGy:Finset I),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈AGy↔(lN z).eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i)+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q' z (lN z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 have wc:Vi Q w<=W+s*(WF-(w-1)):=by
  simpa only [one_mul] using uu4 F G w WF W 1 s A5d Gw (by simpa using hwf)
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [ALw,AsU r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using BSt (reg r)
 have loc (i:I) (hi:i∈AZg):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have CWo (r:R):A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))):=by
  have h:=ord (reg r)
  rw[AsU r] at h
  simpa only [und.top F _ _ Uu.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv Uu.le
 obtain ⟨AkO,count,safe⟩:=u1O.AkO F q H height
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.GBb F _ _ (AsA r) (CWo r))
 have BCL (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have XC:AkO.card<=Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=CRK x AZg depth Q proper loc
 have ln:=Dn2 x AZg depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at AjB
  rw[eq,natDegree_mul ln qn] at AjB
  omega
 have weight:Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1)):=by
  have h:Vi Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,FW5,add_comm] at h
  exact h
 refine ⟨Q',AkO,qn,qp,XC,u8K Q _ Q' proper eq _ BCL,weight,?_,?_⟩
 .intro i
  have hr:=GBe x AZg depth i (y i) Q Q' qn eq
  have ho:ALw (m i) (k i) s<=YJ Q (x i) (y i):=by
   apply (CRI proper _ _ _).mp
   exact BSt i
  omega
 .intro z hz zS AGy pd onF agree load
  let P:=lN z
  let n (i:I):=if i∈AGy then 2*m i else 2*b i
  have div (i:I):(X-C (x i))^(n i)∣ABm (ZG G z) P:=by
   by_cases h:i∈AGy
   .rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.A6W (x i) (y i) z P fc (decode (width q T) u)
     (Ayv (decode (A4u q (T-H)) (v i))) (m i) (ABd i) (heq ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   .simp[b0]
   have hh:¬P.eval (x i)=(y i).eval z:=fun eq=>h ((agree i).mpr eq)
   rcases Ya i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depthE=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-dep]
    exact u9N.GBT (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depthE (L j) (BTn j) (CWg j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.GBd F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (CWo r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:=uy6 w W hw.le (ZG G z) P pd (urK.uzR w W G Gw z)
  obtain ⟨A,an,ab,_,ac,ad⟩:=ZI BSt BCL wc z zS onF
  have Adi:ABm (ZG G z) P=0:=by
   obtain ⟨L,el⟩:=ad
   change ABm (ZG G z) P=A*L at el
   rw[el] at dG ⊢
   by_cases ln:L=0
   .simp[ln]
   rw[natDegree_mul an ln] at dG
   have rem (i:I):(X-C (x i))^(n i)∣L:=by
    have r:=div i
    rw[el] at r
    exact (ac i).pow_left.dvd_of_dvd_mul_left r
   change W<(∑ i,n i)+AB3 z at load
   exact False.elim (ln (ueP.HC1 x L n rem (by omega)))
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF Adi
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (FFA x AZg depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ub7
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem K5 (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem ORN {A:Type} [Fintype A] {w W WF s q T H J JB h:ℕ} {AB3:K->ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (K2:ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\K2=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E->AEG K) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (hL:∀ i,Bounds (L i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^3*L r)
  (lY:∀j,yN (F.coeff 1) (x (ex j))=0)
  (S:Finset K) (lN:K->K[X]) (t:K[X]) (high:Finset I)
  (K3:∀i∈high,h<=ALw (m i) (k i) s)
  (YU:Brk A F x y high S lN t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h AB3)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ARz (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H (fun _=>K2))+Fintype.card A+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H (fun _=>K2) db)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,z∈S ->∀ (AGy:Finset I),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈AGy↔(lN z).eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i)+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q' z (lN z)=0:=by
 obtain ⟨av,lv⟩:=YU
 obtain ⟨u,v,proper,Bkh,ABd,rtests,etests,UZ⟩:=OTZ hw hs hH hJB x y hy k m reg ex br (fun _=>K2)
  fc F heq height irr slope inv Ai0 d dn dp Kw AY6 ord ATb (fun _=>(X:AEG K)^3) L db hd A6n
  (fun _=>K5 3 (by decide)) hL lY (av.comp (raw F w W s q T)) AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=K[X][X]) (F:=FractionRing K[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 refine OhS hw hs x y reg AZg depth K2 k m b br cover ex Ya fc F heq height irr slope inv
  A5d hwf Uu ord AsU AsA u v proper bound ABd rtests L BTn etests S lN t ?_
 intro ho zz wc
 let G:=source q T u
 let Q:=F.resultant G 1 s
 refine lv G gs (unI ((by decide:0<1).trans hw) u).1 Q rfl bound zz ?_ ?_ UZ
 .intro j
  by_cases hj:Q.coeff j=0
  .simp[hj]
  exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans wc)
 exact fun i hi a b hh=>ho i a b (hh.trans_le (K3 i hi))
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.GraphPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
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
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem u8s:PU 1048575 1860 12149 1861=![1732591,2148412840,0,2252770919496580,3143178625427603245,0,0,0]:=
 AGC (by decide+kernel)
private theorem Jt6:PU 1048575 1860 12149 12149=![20873415,136220317120,0,142837200153715180,1164894354016824712525,0,0,0]:=AGB u8s (by decide+kernel)
private theorem Jt7:PU 1048575 1860 12149 12150=![20875275,136242914260,0,142860894948061810,1165182222073341920395,0,0,0]:=AG9 Jt6 (by decide+kernel)
theorem ufc:PU 1048575 1860 12149 14010=![22605075,158331595050,1073340590,166022531262483750,1461293349492327203250,14720407835073133795,14038489695300,998474867390]:=AI6 Jt7 (by decide+kernel)
private theorem u6V:PU 1048575 1859 12145 1860=![1730730,2144951380,0,2249141320807810,3136427571866491045,0,0,0]:=
 AGC (by decide+kernel)
private theorem Jtd:PU 1048575 1859 12145 12146=![20857547,136080489994,0,142690580949386877,1163406831311712667669,0,0,0]:=AGB u6V (by decide+kernel)
private theorem Jte:PU 1048575 1859 12145 14004=![22585487,158137932084,1071610790,165819461147414987,1458998709195173765014,14691627878409701395,14011042960560,996329916010]:=AI6 Jtd (by decide+kernel)
theorem ufa:PU 1048575 1859 12145 14005=![22585487,158137932084,1071610790,165819461147414987,1458998709195173765014,14691627878409701395,14011042960560,996329916010]:=AG9 Jte (by decide+kernel)
def g:UgZCore.SG:=
  ⟨4072,1860,930,1100,354,12149,19589,21600000000,446823975,260000000,260078120,4579999999900000000,true,78448215755,2,
   ⟨true,430,3071982816,450,382,427703,17546233290,20616118954,0,0⟩,⟨true,430,3071982816,450,382,427703,17546233290,32460211038,0,0⟩,
   22605075,158331595050,1073340590,166022531262483750,1461293349492327203250,14720407835073133795,14038489695300,998474867390,
   22585487,158137932084,1071610790,165819461147414987,1458998709195173765014,14691627878409701395,14011042960560,996329916010,
   24881811918,84250754381197,24871071712,84204663675673,24857656814,84143011667275,29866719381,108046466448435,29824169840,107841941311865,38974387893,155734606961907,38923194320,155464065696185,41898363668,172105798236897,41826993725,171714208094935⟩
theorem O9I:UgZCore.Cert g:=by
 refine ⟨ufc,ufa,by decide+kernel,by decide+kernel,.inr (by decide+kernel),by decide+kernel,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact ubt.ubs 4072 1860 24881811918 84250754381197 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 4072 1859 24871071712 84204663675673 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 4071 1859 24857656814 84143011667275 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 4426 1860 29866719381 108046466448435 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 4424 1859 29824169840 107841941311865 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 5002 1860 38974387893 155734606961907 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 5000 1859 38923194320 155464065696185 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 5172 1860 41898363668 172105798236897 (by decide+kernel) (by decide+kernel)
 .exact ubt.ubs 5169 1859 41826993725 171714208094935 (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.GraphPrice77
namespace ProximityPrize.SubmissionBinaryLower.GraphPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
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
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open UgZCore
def d0 (c:SG) (q T H:ℕ):ℤ:=(SG.pcVal 49202500668 215079154111697 49180082962 214962743065173 q T H-(SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q T H))
def d1 (c:SG) (q T H:ℕ):ℤ:=(SG.pcVal 49202500668 215079154111697 49161089564 214847297581275 q T H-(SG.pcVal c.AsP c.AsO c.Ftb c.FsC q T H))
def Dmh (q:ℕ) (b:ℤ):ℤ:=(q:ℤ)*(396223693203836740+32958895297218000*(b+11))
def AFp (c:SG) (q H h:ℕ) (t n m v E MW B J b:ℤ):ℤ:=
 let W:=c.AA7 n m v E+3000*J+B
 c.AgX q h W MW -c.AgV q H h W (t+5242874) MW -
  2*(c.groupedDebtVal q H n m v (2097152-n-m-v-E) E+n*d0 c q (c.aux1*q) H+J*d1 c q (c.aux1*q) H) -Dmh q b
def Ciz (t n m v E MW B J b:ℤ):Prop:=
 29502144536363<100000000*t+134113685*n+118760653*m-108538470*v+3383363*E-7659408*MW+
   86729*B+107377547*J-561286423*b
theorem PfJ (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g 1 5 0 t n m v E MW B J b:=by
 unfold Ciz at pass
 norm_num [AFp,d0,d1,SG.AA7,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.pcVal,Dmh,SG.regFee,AEF,SG.ufrV,SG.uf7V,g]
 linarith
theorem PfK (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g 1 42 0 t n m v E MW B J b:=by
 unfold Ciz at pass
 norm_num [AFp,d0,d1,SG.AA7,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.pcVal,Dmh,SG.regFee,AEF,SG.ufrV,SG.uf7V,g]
 linarith
theorem PfL (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g 1 42 37 t n m v E MW B J b:=by
 unfold Ciz at pass
 norm_num [AFp,d0,d1,SG.AA7,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.pcVal,Dmh,SG.regFee,AEF,SG.ufrV,SG.uf7V,g]
 linarith
theorem PfM (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g 2 10 0 t n m v E MW B J b:=by
 unfold Ciz at pass
 norm_num [AFp,d0,d1,SG.AA7,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.pcVal,Dmh,SG.regFee,AEF,SG.ufrV,SG.uf7V,g]
 linarith
theorem PfN (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g 2 84 0 t n m v E MW B J b:=by
 unfold Ciz at pass
 norm_num [AFp,d0,d1,SG.AA7,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.pcVal,Dmh,SG.regFee,AEF,SG.ufrV,SG.uf7V,g]
 linarith
theorem PfO (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g 2 84 74 t n m v E MW B J b:=by
 unfold Ciz at pass
 norm_num [AFp,d0,d1,SG.AA7,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.pcVal,Dmh,SG.regFee,AEF,SG.ufrV,SG.uf7V,g]
 linarith
theorem PdQ (q H h:ℕ) (hq:q=1\/q=2) (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
 (t n m v E MW B J b:ℤ) (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=E) (ht:0<=MW) (hB:0<=B) (hJ:0<=J) (hb:0<=b)
 (pass:Ciz t n m v E MW B J b):0<AFp g q H h t n m v E MW B J b:=by
  have pp:0<AFp g q (5*q) 0 t n m v E MW B J b/\ 0<AFp g q (42*q) 0 t n m v E MW B J b/\ 0<AFp g q (42*q) (37*q) t n m v E MW B J b:=by
   rcases hq with rfl|rfl
   .exact ⟨PfJ t n m v E MW B J b hn hm hv he ht hB hJ hb pass,PfK t n m v E MW B J b hn hm hv he ht hB hJ hb pass,PfL t n m v E MW B J b hn hm hv he ht hB hJ hb pass⟩
   .exact ⟨PfM t n m v E MW B J b hn hm hv he ht hB hJ hb pass,PfN t n m v E MW B J b hn hm hv he ht hB hJ hb pass,PfO t n m v E MW B J b hn hm hv he ht hB hJ hb pass⟩
  obtain ⟨p0,p1,p2⟩:=pp
  have eq:37*(q:ℤ)*AFp g q H h t n m v E MW B J b=
      (42*(q:ℤ) -H)*AFp g q (5*q) 0 t n m v E MW B J b+
      ((H:ℤ) -5*q -h)*AFp g q (42*q) 0 t n m v E MW B J b+
      (h:ℤ)*AFp g q (42*q) (37*q) t n m v E MW B J b:=by
    unfold AFp d0 d1 SG.AgX SG.AgV SG.groupedDebtVal SG.pcVal;push_cast;ring
  have qp:0<q:=by rcases hq with rfl | rfl<;>decide
  have a:0<=42*(q:ℤ) -H:=by omega
  have b:0<=(H:ℤ) -5*q -h:=by omega
  have hc:0<=(h:ℤ):=by omega
  by_contra! KG
  have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
  rcases (show 0<42*(q:ℤ) -H \/0<(H:ℤ) -5*q -h \/0<(h:ℤ) by omega) with e | e | e
  . have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg hc p2.le;omega
  . have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg hc p2.le;omega
  . have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private theorem DeL:A=1476660:=rfl
private theorem CHM:0<1476660:=by decide+kernel
private theorem Erx:(wY -1:ℕ)=1048574:=by decide+kernel
private theorem B6k:1<wY:=by decide+kernel
private theorem uf1 (c:SG) (hb:1<=c.b) (nr n₀ LG Lc E:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
    ((2*(c.b*1476660+c.r*nr+c.t*Lc+c.e*E) -1:ℕ):ℤ)=
     c.AA7 n₀ LG Lc E:=by
  have hbA:1<=c.b*1476660:=Nat.mul_pos hb CHM
  have h1:1<=2*(c.b*1476660+c.r*nr+c.t*Lc+c.e*E):=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h2:1<=2*(c.b*1476660+c.r*2097152):=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold SG.AA7
  rw [Nat.cast_sub h1,Nat.cast_sub h2]
  have hp:(nr:ℤ)=2097152 -n₀ -LG -Lc -E:=by omega
  push_cast;rw [hp];ring
noncomputable def dep (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (i:I):ℕ:=
 c.lH f i+(if f.k i=0 then 1500 else 0)+(if i∈U then 1500 else 0)
noncomputable def W77 (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (B:ℕ):ℕ:=
 c.weight f+3000*U.card+B
theorem B09 (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (U:Finset I) (i:I):
 dep c f U i<=c.b+c.r+c.t+c.e+3000:=by
 unfold dep SG.lH;split_ifs<;>omega
private theorem ugm (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (U:Finset I) (one:∀i∈U,f.k i=1) (US:∀ i,f.k i<=3):
    (∑ i:I,c.tW q T H (dep c f U i) (f.k i))=
     (count f.k 0:ℤ)*c.tW q T H (c.b+1500) 0+
     (count f.k 1:ℤ)*c.tW q T H c.b 1+
     (VF f:ℤ)*c.tW q T H (c.b+c.e) 2+
     ((regular f).card:ℤ)*c.tW q T H (c.b+c.r) 2+
     (count f.k 3:ℤ)*c.tW q T H (c.b+c.t) 3+
     (U.card:ℤ)*(c.tW q T H (c.b+1500) 1-c.tW q T H c.b 1):=by
  classical
  let s0:=Finset.univ.filter fun i:I=>f.k i=0
  let s1:=Finset.univ.filter fun i:I=>f.k i=1
  let s2e:=AH6 f
  let s2r:=regular f
  let s3:=Finset.univ.filter fun i:I=>f.k i=3
  have AoV:∀ i:I,
      c.tW q T H (dep c f U i) (f.k i)=
      (if i∈s0 then c.tW q T H (c.b+1500) 0 else 0)+
      (if i∈s1 then c.tW q T H c.b 1 else 0)+
      (if i∈s2e then c.tW q T H (c.b+c.e) 2 else 0)+
      (if i∈s2r then c.tW q T H (c.b+c.r) 2 else 0)+
      (if i∈s3 then c.tW q T H (c.b+c.t) 3 else 0)+
      (if i∈U then c.tW q T H (c.b+1500) 1-c.tW q T H c.b 1 else 0):=by
    intro i;have hk:=US i
    have notreg (h:f.k i ≠ 2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have notexc (h:f.k i ≠ 2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have notthree (h:f.k i ≠ 3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    have nu (ne:f.k i≠1):i∉U:=fun hi=>ne (one i hi)
    interval_cases hki:f.k i
    . have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,dep,SG.lH,nu (by omega)]
    . have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
      by_cases hi:i∈U<;>simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,dep,SG.lH,hi]<;>ring
    . have nt:=notthree (by decide)
      by_cases hex:yY f i
      . have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
        have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
        simp [s0,s1,s2e,s2r,s3,hki,nr,he,nt,dep,SG.lH,nu (by omega)]
      . have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
        have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
        simp [s0,s1,s2e,s2r,s3,hki,hr,he,nt,dep,SG.lH,nu (by omega)]
    . have nr:=notreg (by decide);have ne:=notexc (by decide)
      have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,ht,dep,SG.lH,nu (by omega)]
  simp only [AoV,Finset.sum_add_distrib, <-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only [s0,s1,s2e,s2r,s3]
  rw [ud4];rfl
theorem HeG (c:SG) (hc:c=g):Qc (c.b+1500) (c.s)=49202500668/\Sv (c.b+1500) (c.s)=215079154111697:=by
 subst c;exact ubt.ubs 5572 1860 49202500668 215079154111697 (by decide+kernel) (by decide+kernel)
theorem Lc0 (c:SG) (hc:c=g):Qc (c.b+1500-0) (c.s-1)=49180082962/\Sv (c.b+1500-0) (c.s-1)=214962743065173:=by
 subst c;exact ubt.ubs 5572 1859 49180082962 214962743065173 (by decide+kernel) (by decide+kernel)
theorem Lc1 (c:SG) (hc:c=g):Qc (c.b+1500-1) (c.s-1)=49161089564/\Sv (c.b+1500-1) (c.s-1)=214847297581275:=by
 subst c;exact ubt.ubs 5571 1859 49161089564 214847297581275 (by decide+kernel) (by decide+kernel)
theorem OuF {c:SG} (hc:c=g) (cert:Cert c) {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f) (US:∀ i,f.k i<=3) (hi:f.WF<=5671550)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (U:Finset I) (one:∀i∈U,f.k i=1) (B b:ℕ)
    (BXQ:1048575*(c.J+c.s)+c.s*d.natDegree<=W77 c f U B)
    (Bfk:1048575*((c.J -4)+(c.s -1))+(c.s -1)*d.natDegree<=W77 c f U B -f.WF)
    (pass:Ciz ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree B U.card b):
    let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
    H<=T/\
    (2*(Fintype.card (AJh wY (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h):ℤ)+
      2*((∑ i,(Fintype.card (sS (dep c f U i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (sS (dep c f U i -f.k i) (c.s -1) q (T -H)):ℤ))+
           ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1) -(if c.DEl then (c.oH:ℤ)*q else 0))+
           (VF f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H))+Dmh q b<
     2*(Fintype.card (AJh wY (W77 c f U B) c.s q T c.J d.natDegree h):ℤ)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hb:1<=c.b:=ok.1
  have hs2:2<=c.s:=ok.2.1
  have hJ5:5<=c.J:=ok.2.2.1
  have Ero:42<=c.aux1:=ok.2.2.2.2.2.2.2.1
  have Ldg:5671550<=2*(c.b*1476660) -1:=ok.2.2.2.2.2.2.2.2.1
  have Fo6:c.J+43*c.s<=c.aux1:=ok.2.2.2.2.2.2.2.2.2.1
  have FGk:c.s+2*(c.b+c.r+c.t+c.e+3000)+42<=c.aux1:=by rw[hc];decide+kernel
  let H:=UT q f.F
  let h:=AND d
  let T:=c.aux1*q
  have height:H<=42*q:=Wv.height
  have hT:H<=T:=by
    have:42*q<=c.aux1*q:=Nat.mul_le_mul_right q Ero
    clear * - height this T;omega
  have AYG:h+5*q<=H:=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
  have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
  obtain ⟨part,h3⟩:=ugn f US
  have A1n:(W77 c f U B:ℤ)=c.AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f)+3000*U.card+B:=by
    unfold W77 SG.weight;rw [DeL,h3,ud4]
    push_cast
    rw [uf1 c hb (regular f).card _ _ _ _ part]
  have BSF:f.WF<=W77 c f U B:=by
    have:1048575*(c.J+c.s)>=5671550:=by rw[hc];decide+kernel
    clear * - BXQ hi this;omega
  have hq1:1<=q:=by rcases hq with rfl | rfl<;>decide
  have sr:q*(c.J+c.s)+h*c.s<=T+1:=by
    clear * - AYG height T hc hq
    simp only[T,hc]
    change q*(12149+1860)+h*1860<=260000000*q+1
    omega
  have cr:q*((c.J -4)+(c.s -1))+h*(c.s -1)<=T -H+1:=by
    clear * - AYG height T hc hq
    simp only[T,hc]
    change q*((12149-4)+(1860-1))+h*(1860-1)<=260000000*q-H+1
    omega
  have A15:AhM 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1<=
      2*(Fintype.card (AJh wY (W77 c f U B) c.s q T c.J d.natDegree h):ℤ):=by
    rw [uf2 _ _ _ _ _ _ _ _ B6k]
    exact (ufl 1048575 (W77 c f U B) c.s q T c.J d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
  have ByK:2*(Fintype.card (AJh wY (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h):ℤ)<=
      AhM 1048575 (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h 2:=by
    rw [uf2 _ _ _ _ _ _ _ _ B6k]
    exact (ufl 1048575 (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
  have se:AhM 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1=
      c.AgX q h (W77 c f U B) d.natDegree:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (OB hs2),cert.F1x]
    dsimp only [SG.AgX,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:AhM 1048575 (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h 2=
      c.AgV q H h (W77 c f U B) f.WF d.natDegree:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (OB hs2),cert.F1w,
      Nat.cast_sub BSF,Nat.cast_sub hT]
    dsimp only [SG.AgV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have pos:=PdQ q H h hq hlo height AYG _ _ _ _ _ _ _ _ _
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) pass
  rw[<-hc] at pos
  have hnr:((regular f).card:ℤ)=2097152 -(count f.k 0:ℤ) -(count f.k 1:ℤ) -(count f.k 3:ℤ) -(VF f:ℤ):=by
    exact OB part
  have BXD (i:I):c.tW q T H (dep c f U i) (f.k i)=
      (Fintype.card (sS (dep c f U i) c.s q T):ℤ) -
       Fintype.card (sS (dep c f U i -f.k i) (c.s -1) q (T -H)):=by
    clear * - FGk height T hT
    have hd:=B09 c f U i
    have r1:q*(c.s+2*dep c f U i)<=T+1:=by
      have h1 : c.s + 2 * dep c f U i <= c.aux1 := by clear * - hd FGk;omega
      have h2:q*(c.s+2*dep c f U i)<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2; clear * - h2 T height;omega
    have r2:q*((c.s -1)+2*(dep c f U i -f.k i))<=T -H+1:=by
      have h1 : (c.s - 1) + 2 * (dep c f U i - f.k i) + 42 <= c.aux1 := by clear * - hd FGk;omega
      have h2:q*((c.s -1)+2*(dep c f U i -f.k i))+42*q<=q*c.aux1:=by
        calc q*((c.s -1)+2*(dep c f U i -f.k i))+42*q
            =q*((c.s -1)+2*(dep c f U i -f.k i)+42):=by ring
          _<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2; clear * - h2 T height;omega
    have a:=udb (dep c f U i) c.s q T r1
    have b:=udb (dep c f U i -f.k i) (c.s -1) q (T -H) r2
    unfold SG.tW;zify [hT] at a b;linarith only [a,b]
  have F1u:c.tW q T H c.b 0=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [Nat.sub_zero,cert.CRd.1,cert.CRd.2,cert.EH0.1,cert.EH0.2,T];push_cast;ring
  have Hr6:c.tW q T H c.b 1=SG.pcVal c.AsP c.AsO c.Ftb c.FsC q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.CRd.1,cert.CRd.2,cert.HaE.1,cert.HaE.2,T];push_cast;ring
  have I8T:c.tW q T H (c.b+c.e) 2=SG.pcVal c.GeY c.Gco c.GeZ c.Gcp q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.HaF.1,cert.HaF.2,cert.HaG.1,cert.HaG.2,T];push_cast;ring
  have FRt:c.tW q T H (c.b+c.r) 2=SG.pcVal c.DF1 c.DFm c.Gea c.Gcq q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.EH1.1,cert.EH1.2,cert.HaH.1,cert.HaH.2,T];push_cast;ring
  have FRs:c.tW q T H (c.b+c.t) 3=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.EH2.1,cert.EH2.2,cert.EH3.1,cert.EH3.2,T];push_cast;ring
  have K6:c.tW q T H (c.b+1500) 0=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q (c.aux1*q) H+d0 c q T H:=by
    unfold SG.tW d0 SG.pcVal;simp only [(HeG c hc).1,(HeG c hc).2,(Lc0 c hc).1,(Lc0 c hc).2,T];push_cast;ring
  have K7:c.tW q T H (c.b+1500) 1 -c.tW q T H c.b 1=d1 c q T H:=by
    rw[Hr6];unfold SG.tW d1 SG.pcVal;simp only [(HeG c hc).1,(HeG c hc).2,(Lc1 c hc).1,(Lc1 c hc).2,T];push_cast;ring
  have budget:AhM 1048575 (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h 2+
      2*((∑ i,c.tW q T H (dep c f U i) (f.k i))+
        ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1) -(if c.DEl then (c.oH:ℤ)*q else 0))+
        (VF f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H))+Dmh q b<
      AhM 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1:=by
    rw [se,ce,ugm c f T H U one US,K6,K7,Hr6,I8T,FRt,FRs]
    unfold AFp SG.groupedDebtVal at pos
    rw [<-A1n, <-hnr] at pos
    have Bx6:((f.WF:ℤ) -5242874)+5242874=(f.WF:ℤ):=by ring
    rw [Bx6] at pos
    dsimp only [T] at pos ⊢
    push_cast at pos ⊢
    linarith only [pos]
  simp only [BXD] at budget
  rw [Finset.sum_sub_distrib] at budget
  refine ⟨hT,?_⟩
  linarith only [A15,ByK,budget]
private theorem CWV (wf:ℕ) (k:I ->ℕ) (Az:Finset I):
    (wf:ℤ) -(wY -1:ℕ) -∑ i∈Az,ucU.charge (k i)=VJ wf k Az:=by
  classical
  have ACa:(∑ i∈Az,ucU.charge (k i))=
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0)+
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold VJ;rw [ACa];ring
private theorem ugs (c:SG) (hb:1<=c.b) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q)
    (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
    c.weight f<∑ i:I,if i∈Az then 2*c.lH f i else 2*c.AOV f i:=by
  classical
  have split (i:I):
      (if i∈Az then 2*c.lH f i else 2*c.AOV f i)=
       (if i∈Az then 2*c.b else 0)+
       (if i∈regular f then 2*c.r else 0)+
       (if i∈three f then 2*c.t else 0)+
       (if i∈AH6 f then 2*c.e else 0):=by
    by_cases hA:i∈Az
    . by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈AH6 f<;>
       simp only [hA,hR,hT,hE,ite_true,ite_false,SG.lH]<;>ring
    . have nt:i ∉ three f:=fun ht=>hA (ACC ht)
      by_cases hR:i∈regular f<;>by_cases hE:i∈AH6 f<;>
       simp only [hA,hR,nt,hE,ite_true,ite_false,SG.AOV]<;>ring
  have ACa (S:Finset I) (k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only [split,Finset.sum_add_distrib,ACa]
  unfold SG.weight;rw [DeL] at many ⊢
  have hba:c.b*1476660<=c.b*Az.card:=Nat.mul_le_mul_left c.b many
  have AGG:1<=c.b*1476660:=Nat.mul_pos hb CHM
  have hmA:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have hmR:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have hmT:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have hmE:(AH6 f).card*(2*c.e)=2*(c.e*(AH6 f).card):=by ring
  rw [hmA,hmR,hmT,hmE]
  exact (fun bA bAz rR tT eE (h1:bA<=bAz) (h2:1<=bA)=>
    (by omega:2*(bA+rR+tT+eE) -1<2*bAz+2*rR+2*tT+2*eE))
    _ _ _ _ _ hba AGG
private theorem BfO (b s k r t e l:ℕ) (hk:k<=3)
    (eq:ALw (b+r+t+e) k s<=l+2*r):
    (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ) -1)<=(l:ℤ):=by
  interval_cases k<;>simp [ALw] at eq ⊢<;>omega
theorem EqP (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q)
    (Az U:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az) (sub:U⊆Az)
    (B AB3:ℕ) (lift:B<=3000*(Az.filter fun i=>f.k i=0).card+AB3) (hb:1<=c.b):
    W77 c f U B<(∑ i:I,if i∈Az then 2*dep c f U i else 2*c.AOV f i)+AB3:=by
  classical
  have mix (i:I):(if i∈Az then 2*dep c f U i else 2*c.AOV f i)=
    (if i∈Az then 2*c.lH f i else 2*c.AOV f i)+
    (if i∈Az.filter (fun i=>f.k i=0) then 3000 else 0)+(if i∈U then 3000 else 0):=by
    by_cases az:i∈Az
    .simp only[Finset.mem_filter,dep,az,true_and,ite_true];split_ifs<;>omega
    .have nu:i∉U:=fun m=>az (sub m)
     simp [az,nu]
  simp only [mix,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  have:=ugs c hb f Az many ACC
  unfold W77
  omega
private theorem K8 (c:SG) (hb:1<=c.b)
    (DIe:2*c.e*289412+c.s*82994+8210*10664<=c.BSu+1)
    {Kc Kl:I ->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
    {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) (BBB:(AH6 f).card<=289412)
    (U:Finset I) (sub:U⊆Az) (B:ℕ) (lift:B<=3000*(Az.filter fun i=>f.k i=0).card+8210*10664)
    (wt:Vi Q wY+2*c.r*(regular f).card<=W77 c f U B+c.s*(f.WF -(wY -1)))
    (A0b:∀ i,ALw (dep c f U i) (f.k i) c.s<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2*c.r else 0))
    (BbC:VJ f.WF f.k Az<82995):
    (Vi Q wY:ℤ) -
     (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(c.b:ℤ)*((Az.card:ℤ) -(A:ℤ))<=c.BSu:=by
  classical
  have site (i:I):
      (if f.k i=0 then (3000:ℤ) else 0)+(if i∈U then (3000:ℤ) else 0)+((2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0)+
       (if i∈AH6 f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ) -1))<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have h:=BfO (c.b+(if f.k i=0 then 1500 else 0)+(if i∈U then 1500 else 0)) c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈AH6 f then c.e else 0)
      (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
      (by
        have o:=A0b i
        unfold dep SG.lH at o
        rw[show (if i∈regular f then 2*c.r else 0)=2*(if i∈regular f then c.r else 0) by split<;>omega] at o
        have flip (a b c d e f:ℕ):a+b+c+d+e+f=a+e+f+b+c+d:=by omega
        rw [flip] at o
        exact o)
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,mul_ite,mul_zero] at h
    split_ifs at h ⊢<;>omega
  have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,Finset.sum_const,Finset.sum_add_distrib,
     Finset.sum_add_distrib,Finset.sum_add_distrib,
    <-Finset.sum_filter, <-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
    Finset.sum_const,Finset.sum_const,Finset.sum_const, <-Finset.mul_sum] at A0e
  simp only [nsmul_eq_mul] at A0e
  have cg:VJ f.WF f.k Az=(f.WF:ℤ) -(wY -1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
    (CWV f.WF f.k Az).symm
  have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ) -1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw [min_eq_left (US i)]
  rw [B6E,Erx] at cg
  have wI:(Vi Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ)<=
      2*((c.b:ℤ)*1476660+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ)+
        c.e*((AH6 f).card:ℤ)) -1+3000*(U.card:ℤ)+B+c.s*((f.WF:ℤ) -1048574):=by
    have h:=Int.ofNat_le.mpr wt;unfold W77 at h;have hwf:=f.lower;rw [Erx] at h hwf
    have AGG:1<=2*(c.b*1476660+c.r*(regular f).card+c.t*(three f).card+c.e*(AH6 f).card):=
      Nat.le_trans (Nat.mul_pos hb CHM) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476660+c.r*((regular f).card:ℤ)+
        c.t*((three f).card:ℤ)+c.e*((AH6 f).card:ℤ)) -1:=by
      unfold SG.weight;rw [DeL,Nat.cast_sub AGG];push_cast;ring
    push_cast [Nat.cast_sub hwf] at h;linarith only [h,hW]
  have hG:(f.WF:ℤ) -1048574 -(∑ i∈Az,(2*(f.k i:ℤ) -1))<=82994:=by omega
  have hsG:(c.s:ℤ)*((f.WF:ℤ) -1048574 -(∑ i∈Az,(2*(f.k i:ℤ) -1)))<=(c.s:ℤ)*82994:=
    mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg c.s)
  have hEC:2*(c.e:ℤ)*((AH6 f).card:ℤ)<=2*(c.e:ℤ)*289412:=
    mul_le_mul_of_nonneg_left (by exact_mod_cast BBB) (by positivity)
  have Bx5:(0:ℤ)<=((Az ∩ AH6 f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have IuK:2*(c.e:ℤ)*289412+(c.s:ℤ)*82994+8210*10664 -1<=(c.BSu:ℤ):=by
    have:=Int.ofNat_le.mpr DIe;push_cast at this;linarith
  have IuS:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have IuU:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw [DeL];push_cast at A0e hG hsG hEC Bx5 ⊢
  have EIn:=Int.ofNat_le.mpr lift;push_cast at EIn
  linarith only [EIn,wI,A0e,hsG,hEC,Bx5,IuK,IuS,IuU]
theorem OnW {c:SG} (cg:c=g) (cert:Cert c) {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f) (US:∀ i,f.k i<=3) (hi:f.WF<=5671550)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (U:Finset I) (B:ℕ) (AB3:K->ℕ)
    (sub:∀z∈S,U⊆Az z) (Kw:∀z∈S,AB3 z<=8210*10664)
    (lift:∀z∈S,B<=3000*((Az z).filter fun i=>f.k i=0).card+AB3 z)
    (low:3000*U.card+B<=3000*112051+8210*10664)
    (Q:Nd (Polynomial K)) (E:Finset K)
    (proper:Q ≠ 0) (AjB:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*UT q f.F)
    (sc:∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*UT q f.F)
    (wt:Vi Q wY+2*c.r*(regular f).card<=W77 c f U B+c.s*(f.WF -(wY -1)))
    (A0b:∀ i,ALw (dep c f U i) (f.k i) c.s<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2*c.r else 0))
    (BRB:∀ z ∉ E,z∈S ->∀ (AGy:Finset I),(P z).natDegree<=wY ->ABm (ZG f.F z) (P z)=0 ->
      (∀ i,i∈AGy↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
      W77 c f U B<(∑ i,if i∈AGy then 2*dep c f U i else 2*c.AOV f i)+AB3 z ->
      BCHKSSubstitutionVanish.triEval Q z (P z)=0):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hb:1<=c.b:=ok.1
  have GYj:c.aux1+c.s*42<=c.CHI:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have FKR:c.J+4*c.s<=c.CZy:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have FRr:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have Fr8:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:UT q f.F<=42*q:=Wv.height
  have BBB:(AH6 f).card<=289412:=by
    have hc:=Wv.charge;unfold uc1.charge at hc;rw [ue9]
    exact OB hc
  obtain ⟨_,h3⟩:=ugn f US
  have ByS:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw [BinaryLargeGap.AsL] at this;exact this
  rw [Fintype.card_fin] at ec
  have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
  have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=c.CHI*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*UT q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have h3':(c.aux1+c.s*42)*q<=c.CHI*q:=Nat.mul_le_mul_right q GYj
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have Bc0:(AH6 f).card+3*(three f).card<=289412:=by
    rw [ue9,h3]
    have he:count f.k 3=(uc1.ACC f).card:=by unfold count uc1.ACC;rfl
    rw [he];have ch:=Wv.charge;unfold uc1.charge at ch;omega
  have qw:Vi Q wY<=c.pWt:=by
    clear * - cg hi low Bc0 wt
    subst c
    change Vi Q wY+2*930*(regular f).card<=2*(4072*1476660+930*(regular f).card+1100*(three f).card+354*(AH6 f).card)-1+3000*U.card+B+1860*(f.WF-1048574) at wt
    change Vi Q wY<=21600000000
    omega
  have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
    obtain ⟨dz⟩:=native z hz;intro i hi'
    rw [<-dz.ARs];apply dz.BO1 i;rw [dz.orders];exact B89 f hi'
  have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
    have root:ABm (ZG f.F z) (P z)=0:=by
      rw [<-dz.message, <-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
    have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
      rw [ubx.udz, <-dz.ARs,dz.BR9,dz.message,dz.Atw]
    have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
    exact BRB z (Finset.mem_sdiff.mp hz).2 hzS (Az z) pd root SP (EqP c f (Az z) U many (ACC z hzS) (sub z hzS) B _ (lift z hzS) hb)
  have AsM (z:K) (hz:z∈S \ E):
      (Vi Q wY:ℤ) -(∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
      2*(c.b:ℤ)*((Az z).card -(A:ℤ))<=c.BSu:=
    K8 c hb (by rw[cg];decide+kernel) US (ACC z (Finset.mem_sdiff.mp hz).1) BBB U (sub z (Finset.mem_sdiff.mp hz).1) B
      ((lift z (Finset.mem_sdiff.mp hz).1).trans (Nat.add_le_add_left (Kw z (Finset.mem_sdiff.mp hz).1) _)) wt A0b (O1 z (Finset.mem_sdiff.mp hz).1)
  have IiW:uhe.A1e c.b c.CZy c.pWt c.BSu q (c.CHI*q) (c.CHX*q) (c.pw q)=true:=by
    rcases hq with rfl | rfl
    . exact cert.FnG
    . exact cert.FnH
  let cost:=c.CHX*q
  have AOE:AaN Kc Kl q (S \ E) P Az cost:=
    AaN.lineOrder Q c.b c.CZy (c.CHI*q) c.pWt c.BSu
      (c.pw q) IiW proper (AjB.trans FKR) upper qw roots AsM
  refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
  . intro z hz
    by_cases zz:z∈E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  . rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
open UgZUtiCore ub7
theorem O16 {c:SG} (cg:c=g) (cert:Cert c) (Bo9:c.DEl=true) (A96:c.C6T=2)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f)
    (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (_n3:(three f).card<=96471)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (U:Finset I) (one:∀i∈U,f.k i=1) (B b:ℕ) (AB3:K->ℕ)
    (sub:∀z∈S,U⊆Az z) (Kw:∀z∈S,AB3 z<=8210*10664)
    (lift:∀z∈S,B<=3000*((Az z).filter fun i=>f.k i=0).card+AB3 z)
    (low:3000*U.card+B<=3000*112051+8210*10664)
    (BXQ:1048575*(c.J+c.s)+c.s*d.natDegree<=W77 c f U B)
    (Bfk:1048575*((c.J -4)+(c.s -1))+(c.s -1)*d.natDegree<=W77 c f U B -f.WF)
    (M:Type) [Fintype M] (AQr:(2:ℤ)*Fintype.card M<=Dmh q b)
    (t:K[X]) (high:Finset I) (K3:∀i∈high,14432<=ALw (dep c f U i) (f.k i) c.s)
    (YU:Brk M f.F BinaryIRSProfile.domain (Tg Kc Kl q) high S P t c.s (c.J+4*c.s) wY
     (W77 c f U B+c.s*(f.WF-(wY-1))) (c.aux1*q+c.s*UT q f.F) 14432 AB3)
    (pass:Ciz ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree B U.card b):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hs1:1<=c.s:=by omega
  have DSv:2<=c.J+c.s:=by omega
  let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
  obtain ⟨hT,Bsu⟩:=OuF cg cert hq f Wv US hi d red U one B b BXQ Bfk pass
  simp only [Bo9,↓reduceIte] at Bsu
  have rr:=HUv cert Bo9 q H
  have td:=(Iai c A96 DSv (AH6 f).card T H hT).trans_eq (by rw [ud4])
  have Bco:
      (∑ i,Fintype.card (sS (dep c f U i) c.s q T))+
       (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (T+c.s*H))+
       Fintype.card (ud2 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+Fintype.card M+
       Fintype.card (AJh wY (W77 c f U B -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (W77 c f U B) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (dep c f U i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (ud7 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only [T,H,h] at Bsu td ⊢;push_cast at Bsu td ⊢;linarith only [Bsu,td,AQr]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (AH6 f)
  choose L Ln Lb Lf using fun i=>EWg c f le_rfl (e i) (emem i)
  have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have reg (j:Fin (regular f).card):dep c f U (r j)=c.b+c.r:=by
    have eq:=(facts j).1
    have no:r j∉U:=fun jU=>by have:=one _ jU;omega
    simp [dep,(facts j).2.2.1,eq,no]
  have Bcn:
      (∑ i,Fintype.card (sS (dep c f U i) c.s q T))+
       (∑ j,Fintype.card (ubo.ARz (dep c f U (r j)) c.s c.r c.J q (T+c.s*H)))+
       Fintype.card (ud2 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+Fintype.card M+
       Fintype.card (AJh wY (W77 c f U B -AAE wY f.F) (c.s -1) q (T -UT q f.F) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (W77 c f U B) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (dep c f U i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (ud7 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=HU0 (fun j=>dep c f U (r j)) c.s c.r c.J q (T+c.s*H) reg
    have gc:=ugk (congrArg (W77 c f U B -·) f.fw) wY (c.s -1) q (T -H) (c.J -4) d.natDegree h
    rw [tc,gc];exact Bco
  have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.AOV f i ≠ 0):
      (∃ j,r j=i/\ c.r=c.AOV f i) \/(∃ j,e j=i/\ c.e=c.AOV f i):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i∈AH6 f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 c f i he).2.2.symm⟩
    . simp [SG.AOV,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=ORN
    (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k (dep c f U) (c.AOV f)
    (fun _=>c.r) c.e cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
    L (fun _=>2) (fun _=>DSv) Ln Lb Lf (fun j=>(BK2 c f (e j) (emem j)).2.1) S P t high K3 YU Bcn
  exact OnW cg cert hq f Wv US hi S P Az native O1 U B AB3 sub Kw lift low Q E proper AjB ec sc wt A0b BRB
end ProximityPrize.SubmissionBinaryLower.GraphPrice77
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace uAQk
section
theorem OpP (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=10664) (nz:A≠0) (ad:A.natDegree<=375730)
  (sz:100000000000<=g.S.card) (vK:1000000000000000<=Fintype.card K)
  (low:1985101<=U.card) (hiU:U.card<=2097152) (wc:W<=25200000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=14432)
  (F:Wa (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:ADM F=0)
  (pa:g.CxI A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  Brk (rows 1860 a 19589 q (height (d+11))) F x y U g.S P t 1860 j w W top h B:=by
 subst j w h
 refine g.FIJ 260114800 1860 a 19589 1048575 W top 14432 B A (height (d+11)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 .omega
 .intro k hk
  have hc:=Nat.mul_le_mul (show 14432-k<=14432 by omega) hiU
  unfold height
  omega
 .have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (14432-k) low
 have hd:1048575*k<=22500000000:=by omega
 rw[mul_comm _ 1985101] at n
 unfold height
 omega
end
end uAQk
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.GraphPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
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
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open UgZCore
open ub7
theorem O1o {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (US:∀i,f.k i<=3) (U:Finset I)
  (few:count f.k 0+count f.k 1+count f.k 3<=112051):
  ∃V:Finset I,1985101<=V.card/\V.card<=2097152/\∀i∈V,14432<=ALw (dep g f U i) (f.k i) g.s:=by
 classical
 refine ⟨Finset.univ.filter (fun i=>2<=f.k i),?_,?_,?_⟩
 .have h:=ucg.Cib (Finset.univ:Finset I) f.k US (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at h
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at h
  suffices count f.k 2<=(Finset.univ.filter (fun i=>2<=f.k i)).card by omega
  exact Finset.card_le_card fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.ge⟩
 .change _<=ubl.N;rw[<-BinaryLargeGap.AsL]
  exact Finset.card_le_univ _
 .intro i hi
  have lo:2<=f.k i:=(Finset.mem_filter.mp hi).2
  have Kw:=US i
  have h:4426<=g.lH f i:=by
    change 4426<=4072+(if i∈regular f then 930 else 0)+(if i∈three f then 1100 else 0)+(if i∈AH6 f then 354 else 0)
    rcases (show f.k i=2\/f.k i=3 by omega) with r|r
    .by_cases ex:yY f i
     .have e:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,ex⟩
      rw[if_pos e];omega
     .have reg:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,ex⟩
      rw[if_pos reg];omega
    .have UZ:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
     rw[if_pos UZ];omega
  change 14432<=ALw (dep g f U i) (f.k i) 1860
  unfold dep ALw
  interval_cases f.k i<;>norm_num<;>omega
open ub7
theorem OuQ (n m v r e j B wf:ℕ)
    (ex:e+3*v<=289412) (low:3000*j+B<=3000*112051+8210*10664)
    (part:n+m+v+r+e=2097152) (few:n+m+v<=112051) (hi:wf<=5618604):
    let W:=2*(4072*1476660+930*r+1100*v+354*e)-1+3000*j+B
    15390000000+3720*v<=W+1860*(n+m)/\ W+1860*(wf-1048574)<=25200000000:=by
  dsimp
  omega
theorem OuK (w d f n m v:ℕ) (dt:d+n+m<=375730+2*v) (wt:15390000000+3720*v<=w+1860*(n+m)) (hi:f<=5618604):
   1048575*(12149+1860)+1860*d<=w/\ 1048575*((12149-4)+(1860-1))+(1860-1)*d<=w-f:=by omega
theorem PdJ {Kc Kl:I->K} {q b:ℕ} (hq:q=1\/q=2)
    (f:Model Kc Kl q) (win:ANY f) (US:∀i,f.k i<=3) (hi:f.WF<=5618604)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d) (dt:d.natDegree<=375730)
    (dn:d.natDegree+count f.k 0+count f.k 1<=375730+2*count f.k 3)
    (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
    (native:∀z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀z∈S,VJ f.WF f.k (Az z)<82995)
    (U:Finset I) (one:∀i∈U,f.k i=1) (B:ℕ) (AB3:K->ℕ)
    (sub:∀z∈S,U⊆Az z) (Kw:∀z∈S,AB3 z<=8210*10664)
    (lift:∀z∈S,B<=3000*((Az z).filter fun i=>f.k i=0).card+AB3 z)
    (low:3000*U.card+B<=3000*112051+8210*10664)
    (few:count f.k 0+count f.k 1+count f.k 3<=112051)
    (sz:100000000000<=S.card) (t:K[X]) (hlo:36<=b) (hhi:b<=10664)
    (p:Graph K q b) (ge:p.S=S) (L:K[X]) (nz:L≠0) (ad:L.natDegree<=375730)
    (pa:p.CxI L f.F BinaryIRSProfile.domain P t 1642 AB3)
    (pass:Ciz ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree B U.card b):
    AFe Kc Kl q S P Az (4580000000000000000*q):=by
  have ex:(AH6 f).card+3*(three f).card<=289412:=by
    rw[ue9]
    have e:=win.charge;unfold uc1.charge at e
    change (uc1.BO0 f).card+3*(uc1.ACC f).card<=289412
    exact OB e
  obtain ⟨part,th⟩:=ugn f US
  rw[<-ud4,<-th] at part
  rw[<-th] at few
  have K4:=few;rw[th] at K4
  have wt:15390000000+3720*(three f).card<=W77 g f U B+1860*(count f.k 0+count f.k 1)/\ W77 g f U B+1860*(f.WF-1048574)<=25200000000:=
    OuQ _ _ _ _ _ _ _ _ ex low part few hi
  rw[<-th] at dn
  obtain ⟨BXQ,Bfk⟩:=OuK _ _ _ _ _ _ dn wt.1 hi
  obtain ⟨V,vl,vh,vo⟩:=O1o f US U K4
  have AQr:(2:ℤ)*Fintype.card (uAQk.utV q (b+11))<=Dmh q b:=by
    unfold Dmh
    have h:=uAQk.u8F q (b+11) (hlo.trans (Nat.le_add_right _ _))
    push_cast at h
    exact h
  have YU:Brk (uAQk.utV q (b+11)) f.F BinaryIRSProfile.domain (Tg Kc Kl q) V S P t
    1860 19589 wY (W77 g f U B+1860*(f.WF-1048574)) (260000000*q+1860*UT q f.F) 14432 AB3:=by
    rw[<-ge]
    exact uAQk.OpP 1642 le_rfl p wY _ 19589 14432 AB3 L _ _ V (ubx.ugF _ _ _) hlo hhi nz ad
      (ge.symm ▸ sz) (by rw[BF64.card_ext3];decide) vl vh wt.2 rfl rfl rfl f.F P t f.slope.le f.invariant pa _
      (by have:=win.height;clear * - this;omega)
  obtain ⟨E,N,T,C,ss,cv,pr,total⟩:=O16 rfl O9I rfl rfl hq f win US (hi.trans (by decide))
    (OB ex) d red S P Az native O1 U one B b AB3 sub Kw lift low BXQ Bfk _
    AQr t V vo YU pass
  refine ⟨E,N,T,C,ss,cv,pr,total.trans ?_⟩
  change 4579999999900000000*q+2097152*(42*q)<=4580000000000000000*q
  exact OB hq
end ProximityPrize.SubmissionBinaryLower.GraphPrice77
