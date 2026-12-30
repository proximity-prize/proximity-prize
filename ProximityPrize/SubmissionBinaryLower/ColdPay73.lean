import ProximityPrize.SubmissionBinaryLower.ColdBase73
import ProximityPrize.SubmissionBinaryLower.ExcRows73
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
private theorem K2 {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace udl.Exc73
open ub7.ulB
variable {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
open ueF
private theorem ufr:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1))=469616:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=12070166766:=by
 decide+kernel
private theorem Bcj (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=>196)):ℤ) -
   Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=>196) (fun _=>2))<=
   n*(939232*((T:ℤ)+1)+12070166766*H):=by
 have single:
   (∑ i:Fin 196,(((ugH 2200 25000 T H i.val).card:ℤ)-(ugN 2200 25000 T H 2 i.val).card))<=
    939232*((T:ℤ)+1)+12070166766*H:=by
  have ACa:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
    939232*((T:ℤ)+1)+12070166766*H:=by
   have A4x:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=25000+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=>196)):ℤ)=
   (n:ℤ)*(∑ i:Fin 196,((ugH 2200 25000 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=>196) (fun _=>2)):ℤ)=
   (n:ℤ)*(∑ i:Fin 196,((ugN 2200 25000 T H 2 i.val).card:ℤ)):=by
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
  2*(Fintype.card (Rows e (β*2200) (260000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=Epo e (β*2200) (260000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (ACs:5242874<=f.WF) (ALl:f.WF<=5618604)
  (height:UT q f.F<=42*q) (lower:5*q<=UT q f.F) (US:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:Cwy f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=127000000) (E:Type) [Fintype E] (AQr:(2:ℤ)*Fintype.card E<=A9A q o d)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
  let H:=UT q f.F
  let T:=260000000*q
  let W:=BCd f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (sS (jQ f U i) 2200 q T))+
     (∑ r:R,Fintype.card (ubo.ATL (jQ f U r.val) 2200 196 13537 (T+2200*H)))+
     Fintype.card (ud2 (Fin (uhu f).card) 2200 25000 T H (fun _=>196))+
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 13537 (T+2200*H) 7700 9761)+
     Fintype.card (AMF wY (W-AAE wY f.F) 2199 q (T-H) 13532)<
    Fintype.card (AMF wY W 2200 q T 13537)+
     (∑ i,Fintype.card (sS (jQ f U i-f.k i) 2199 q (T-H)))+
     Fintype.card (ud7 (Fin (uhu f).card) 2200 25000 T H (fun _=>196) (fun _=>2)):=by
  let H:=UT q f.F
  let T:=260000000*q
  let W:=BCd f U L t.natDegree B+11000*e
  have AGG:=u8B f hq ACs U L t.natDegree B o d e β bl height lower _ rfl (part f US) pass
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have ByC:392*1804152<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have D14:=part f US;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at D14;omega
  have hd:1048575*13537<=W/\1048575*13532<=W-f.WF/\f.WF<=W:=by
   unfold W BCd ufJ A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*13537<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*13532<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have AxE (i:I):
    uc6 q T H (jQ f U i) (f.k i)=
     (Fintype.card (sS (jQ f U i) 2200 q T):ℤ) -
      Fintype.card (sS (jQ f U i-f.k i) 2199 q (T-H)):=by
   have hd:jQ f U i<=9138:=by unfold jQ;split_ifs<;>omega
   have hr1:q*(2200+2*jQ f U i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2199+2*(jQ f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (jQ f U i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (jQ f U i) 2200 q T hr1
   have b:=udb (jQ f U i-f.k i) 2199 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have BPj:=(uki wY W 2200 q T 13537 (by decide) hsr).1
  have BY0:=(uki wY (W-f.WF) 2199 q (T-H) 13532 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):jQ f U r.val=4765:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[jQ,hr,r.property]
  have B4t:
    (∑ r:R,Fintype.card (ubo.ATL (jQ f U r.val) 2200 196 13537 (T+2200*H)))=
     (regular f).card*(AEF 4765 2200 196 13537*(T+2200*H+1)):=by
   exact K2 4765 2200 196 13537 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=>jQ f U r.val) BO6 hRdepth
  dsimp only
  rw[f.fw,B4t,Fintype.card_sum,Fintype.card_sum]
  have ASi:(AUh wY (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+
     2*((∑ i,uc6 q T H (jQ f U i) (f.k i))+
      ((regular f).card:ℤ)*(AEF 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1)+
      ((uhu f).card:ℤ)*(939232*((T:ℤ)+1)+12070166766*H)+AsB q H (count f.k 0) U.card t.natDegree)+A9A q o d+
       uky q H e β-2*ula q H U.card t.natDegree β<
     (AUh wY W 2200 q T 13537 1:ℤ):=by
    rw[un7 f U u1 T H US]
    change (AUh 1048575 (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+_+_+_-_<
     (AUh 1048575 W 2200 q T 13537 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at AGG
    dsimp only[T,H,W,yY,uhu,BCd] at AGG ⊢
    push_cast at AGG ⊢
    linarith only[AGG]
  simp only[AxE,Finset.sum_sub_distrib,<-Nat.cast_sum] at ASi
  have BHC:(((regular f).card*(AEF 4765 2200 196 13537*(T+2200*H+1)):ℕ):ℤ)=
     ((regular f).card:ℤ)*(AEF 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[<-BHC] at ASi
  exact u7J BPj BY0 AQr rule (FEQ q H e β) (Bcj (uhu f).card T H hT) ASi
end udl.Exc73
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
namespace udl.Exc73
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
  (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=127000000) (E:Type) [Fintype E] (AQr:(2:ℤ)*Fintype.card E<=A9A q o d)
  (ready:ub7.ulB.A8R f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀z∈S,three f⊆Az z)
  (APy:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+APy z)
  (Bri:∀ z∈S,∀ i,f.k i=0→i∈Az z->(AQS f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 1).eval z≠0)
  (sz:7000000000<=S.card) (tl:∀z∈S,2200*VJ f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=239000000)
  (tr:t.natDegree<=6388) (eff:effective f U L t.natDegree B<=24405000000)
  (YU:ub7.Brk E f.F BinaryIRSProfile.domain (Tg Kc Kl q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*UT q f.F) 15738 APy):uj2 Kc Kl q S P Az:=by
  let H:=UT q f.F
  let T:=260000000*q
  let W:=BCd f U L t.natDegree B
  let R:=↥(regular f)
  have BO6:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have A5i:=u8x f hq ACs ALl height lower US U S P t p u1 ed dd L B o d e β bl rule small E AQr pass
  have vK:T+2200*H+H<Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have CjN:T+2200*H+(13537+4*2200)*H<S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[<-udz]
   exact p.force i hi z hz
  have A5B:wY*(13537+4*2200)<=W+2200*(f.WF-(wY-1)):=by
   have ByC:392*1804152<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have D14:=part f US;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at D14;omega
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
  have D3A:(W+11000*e)/(wY-1)<=25000:=by
   change W+2200*(f.WF-1048574)<=_ at eff
   rw[show wY=1048575 by rfl]
   omega
  obtain ⟨Q,E,qn,qd,ZJ,BCL,wt,ord,roots⟩:=ub7.Rkw
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7700)
   (by decide) (by decide) hT BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF Kc Kl q) f.k (jQ f U) (ufg f)
   (Subtype.val:R->I) (fun _=>196) (regular f) 196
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
   have:T+2200*H<=260092400*q:=by dsimp only[T,H];omega
   exact (BCL j a).trans this
  have Bhi:Vi Q wY<=24500000000:=by
   change W+2200*(f.WF-1048574)<=_ at eff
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
  have BHB:(W:ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*((uhu f).card:ℤ)+6262*L+
    2200*((three f).card:ℤ)+10384*U.card+8800*t.natDegree+B:=by
   unfold W BCd ufJ A48
   omega
  have BiU:∀ z∈S,(Vi Q wY:ℤ) -
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (9138:ℤ)+2200*ucU.charge (f.k i)+
      (if i∈three f then (2200:ℤ) else 0)+(if i∈U then (10384:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0)<=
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
  (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=127000000)
  (ready:ub7.ulB.A8R f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.Count.ue2 ABI d) e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (ACC:∀z∈S,three f⊆Az z)
  (APy:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+APy z)
  (Bri:∀ z∈S,∀ i,f.k i=0→i∈Az z->(AQS f.F (BinaryIRSProfile.domain i) (Tg Kc Kl q i) 1).eval z≠0)
  (sz:100000000000<=S.card) (tl:∀z∈S,2200*VJ f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=239000000)
  (tr:t.natDegree<=6388) (eff:effective f U L t.natDegree B<=24405000000)
  (mid:effective f U L t.natDegree B+7000*(count f.k 0+count f.k 1+count f.k 3)<=24754500000)
  (Kw:effective f U L t.natDegree B+15130*(count f.k 0+count f.k 1+count f.k 3)<=25559700000)
  (mode:(o=0/\d=0/\APy=0)\/(o=1/\36<=d/\d<=10664/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=375730/\
     g.CxI A f.F BinaryIRSProfile.domain P t (ub7.Count.ufI ABI) APy)):
  AFe Kc Kl q S P Az (4580000000000000000*q):=by
 apply EaW hq
 have A4H (E:Type) [Fintype E] (AQr:(2:ℤ)*Fintype.card E<=A9A q o (ub7.Count.ue2 ABI d)) (YU:ub7.Brk E f.F BinaryIRSProfile.domain (Tg Kc Kl q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*UT q f.F) 15738 APy):
   uj2 Kc Kl q S P Az:=
  EYH f hq ACs ALl height lower US U S P t p u1 ed dd L B o (ub7.Count.ue2 ABI d) e β bl rule Frn small E AQr ready pass
    Az deg van many agree ACC APy low Bri (by omega) tl tr eff YU
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 .exact A4H Empty (by simp[A9A,ub7.Count.ue2]) (ub7.GAv _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI ABI) 22337 q (ub7.uAQl.height (d+1)))<=A9A q 1 (ub7.Count.ue2 ABI d):=by
  simp only[A9A,Nat.cast_one,mul_one]
  exact ub7.uAQl.u1q ABI q d hlo
 apply A4H _ hc
 obtain ⟨l,u⟩:=floor f US
 have H:23400000000<=effective f U L t.natDegree B:=by
  have D14:=part f US
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at D14
  unfold effective BCd ufJ A48
  omega
 rw[<-ge]
 exact ub7.uAQl.u7L (ub7.Count.ufI ABI) (by cases ABI<;>decide) g wY _ 22337 15738 APy A BinaryIRSProfile.domain (Tg Kc Kl q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end udl.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
