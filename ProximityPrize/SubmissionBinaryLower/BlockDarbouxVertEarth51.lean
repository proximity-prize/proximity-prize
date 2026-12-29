import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.ExcRows73
import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.PlainSharp60
set_option Elab.async false
set_option linter.all false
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
private theorem travel1984591 (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
 (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
 (lo:36<=d) (hi:d<=10400) (nz:A≠0) (ad:A.natDegree<=373553)
 (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
 (low:1984591<=U.card) (hiU:U.card<=2097152) (wc:W<=22500000000)
 (hw:w=1048575) (jh:j=19589) (hh:h=14432)
 (F:ContactPoly (Polynomial K)) (P:K->K[X]) (t:K[X])
 (fd:F.natDegree<=1) (df:contactDeriv F=0)
 (pa:g.Passage A F x P t a B)
 (top:ℕ) (tt:top<=260092400*q):
 Travel (rows 1860 a 19589 q (height (d+1))) F x y U g.S P t 1860 j w W top h B:=by
 subst j w h
 refine g.travel 260114800 1860 a 19589 1048575 W top 14432 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 14432-k<=14432 by omega) hiU
  unfold height
  omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (14432-k) low
 have hd:1048575*k<=22500000000:=by omega
 rw[mul_comm _ 1984591] at n
 unfold height
 omega
end
end uAQk
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
private theorem uCDy {R:Type} [Fintype R] (m s b J T:ℕ)
 (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
 (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
 (∑j,Fintype.card (ubo.Tests (g j) s b J T))=
 n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv.Exc73
open ub7.u3ZH
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
open ueF
private theorem ufr:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1))=783756:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=20614769389:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=>354)):ℤ) -
  Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=>354) (fun _=>2))<=
  n*(1567512*((T:ℤ)+1)+20614769389*H):=by
 have single:
  (∑ i:Fin 354,(((ugH 1860 25000 T H i.val).card:ℤ)-(ugN 1860 25000 T H 2 i.val).card))<=
   1567512*((T:ℤ)+1)+20614769389*H:=by
  have hsum:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
   1567512*((T:ℤ)+1)+20614769389*H:=by
   have hsplit:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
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
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem u7J {x y u v W R C cheap paid tests er ec:ℕ} {ct dt cost discount miss:ℤ}
 (h1:u<=2*x) (h2:2*y<=v) (h3:2*(cheap:ℤ)<=ct) (h4:(paid:ℤ)+discount<=dt)
 (h5:2*(tests:ℤ)<=cost)
 (h6:(er:ℤ)-ec<=miss)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+miss+dt)+ct+cost-2*discount<(u:ℤ)):
 W+C+er+(tests+(cheap+paid))+y< x+R+ec:=by omega
theorem wwL (q H e β:ℕ):
 2*(Fintype.card (Rows e (β*1860) (260000000*q+1860*H)):ℤ)<=uky q H e β:=by
 have t:=wt5 e (β*1860) (260000000*q+1860*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
 (small:count f.k 0+count f.k 1+count f.k 3<=112561/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o d)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=weZ f U L t.natDegree B+9300*e
 let R:=↥(regular f);
  (∑ i,Fintype.card (Seeds (ucC f U i) 1860 q T)) +
   (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 1860 354 12149 (T+1860*H))) +
   Fintype.card (ud2 (Fin (uhu f).card) 1860 25000 T H (fun _=>354))+
   Fintype.card (Rows e (β*1860) (T+1860*H)⊕E⊕p.Charge 1860 12149 (T+1860*H) 6862 9761) +
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1859 q (T-H) 12144) <
  Fintype.card (TotalSlots wY W 1860 q T 12149) +
   (∑ i,Fintype.card (Seeds (ucC f U i-f.k i) 1859 q (T-H))) +
   Fintype.card (ud7 (Fin (uhu f).card) 1860 25000 T H (fun _=>354) (fun _=>2)):=by
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=weZ f U L t.natDegree B+9300*e
 have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ rfl (part f kcap) pass
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hRegLo:708*1804152<=708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have part73:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73;omega
 have hd:1048575*12149<=W/\1048575*12144<=W-f.WF/\f.WF<=W:=by
  unfold W weZ ufJ A48
  omega
 obtain ⟨hsr,hcr,hWle⟩:=hd
 have hrt:q*12149<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*12144<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
  uc6 q T H (ucC f U i) (f.k i)=
   (Fintype.card (Seeds (ucC f U i) 1860 q T):ℤ) -
    Fintype.card (Seeds (ucC f U i-f.k i) 1859 q (T-H)):=by
  have hd:ucC f U i<=8144:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(1860+2*ucC f U i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(1859+2*(ucC f U i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f U i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f U i) 1860 q T hr1
  have b:=udb (ucC f U i-f.k i) 1859 q (T-H) hr2
  unfold uc6
  zify [hT] at a b
  linarith only[a,b]
 have hlow:=(uki wY W 1860 q T 12149 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 1859 q (T-H) 12144 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f U r.val=4426:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have hTestsSum:
  (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 1860 354 12149 (T+1860*H)))=
   (regular f).card*(feeRows 4426 1860 354 12149*(T+1860*H+1)):=by
  exact uCDy 4426 1860 354 12149 (T+1860*H) (by decide)
   (by decide) _ (fun r:R=>ucC f U r.val) hRcard hRdepth
 dsimp only
 rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
 have hlin:(linearDimension wY (W-f.WF) 1859 q (T-H) 12144 2:ℤ) +
  2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
   ((regular f).card:ℤ)*(feeRows 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1) +
   ((uhu f).card:ℤ)*(1567512*((T:ℤ)+1)+20614769389*H)+slot q H (count f.k 0) U.card t.natDegree)+wee q o d+
    uky q H e β-2*ula q H U.card t.natDegree β <
  (linearDimension wY W 1860 q T 12149 1:ℤ):=by
  rw[un7 f U u1 T H kcap]
  change (linearDimension 1048575 (W-f.WF) 1859 q (T-H) 12144 2:ℤ)+_+_+_-_ <
   (linearDimension 1048575 W 1860 q T 12149 1:ℤ)
  rw[hse,hce]
  unfold uhF ueB at hpos
  dsimp only[T,H,W,exceptional,uhu,weZ] at hpos ⊢
  push_cast at hpos ⊢
  linarith only[hpos]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 have hcast:(((regular f).card*(feeRows 4426 1860 354 12149*(T+1860*H+1)):ℕ):ℤ)=
  ((regular f).card:ℤ)*(feeRows 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1):=by
  push_cast;ring
 rw[<-hcast] at hlin
 exact u7J hlow hhigh cheap rule (wwL q H e β) (tail_debt (uhu f).card T H hT) hlin
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv.Exc73
open ueF
private theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem zw1 (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
 (bnd73:e<=10240/\(uhu f).card<=300000)
 (small:count f.k 0+count f.k 1+count f.k 3<=112561/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o d)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:7000000000<=S.card) (tl:∀z∈S,1860*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)+708*((uhu f).card:ℤ)<=437000000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=22500000000)
 (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 1860 19589 wY (weo f U L t.natDegree B)
  (260000000*q+1860*mixed q f.F) 14432 gain):uj2 u₀ u₁ q S P Az:=by
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=weZ f U L t.natDegree B
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
 have room:T+1860*H+H< Fintype.card K:=by
  rw[BF64.card_ext3]
  unfold T H
  omega
 have hsize:T+1860*H+(12149+4*1860)*H< S.card:=by unfold T H;omega
 have joint (z:K) (hz:z∈S):U⊆Az z:=by
  intro i hi
  apply (agree z hz i).mpr
  rw[<-udz]
  exact p.force i hi z hz
 have edge:wY*(12149+4*1860)<=W+1860*(f.WF-(wY-1)):=by
  have hRegLo:708*1804152<=708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have part73:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73;omega
  unfold W weZ ufJ A48 wY
  omega
 obtain ⟨ex,he,cover⟩:=uex (uhu f)
 have kh (j:Fin (uhu f).card):f.k (ex j)=2:=(Finset.mem_filter.mp (he j)).2.1
 have bad (j:Fin (uhu f).card):ueK.exceptional f (ex j):=by
  by_contra ok
  exact (Finset.mem_filter.mp (he j)).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
 have xt (j:Fin (uhu f).card):
  ∃L:Fibre K,L≠0/\Bounds L 0 2 H/\
   (localized (BinaryIRSProfile.domain (ex j)) (linePow u₀ u₁ q (ex j)) f.fc).coeff 0=(Polynomial.X:Fibre K)^3*L:=by
  obtain ⟨L,ne,bd,eq⟩:=ukE f (show mixed q f.F<=H from le_rfl) (ex j) (bad j)
  rw[kh j] at bd eq
  exact ⟨L,ne,bd,eq⟩
 choose lg hn hb hx using xt
 have htr73:t.natDegree< Fintype.card K:=by rw[BF64.card_ext3];omega
 have max73:(W+9300*e)/(wY-1)<=25000:=by
  change W+1860*(f.WF-1048574)<=_ at eff
  rw[show wY=1048575 by rfl]
  omega
 obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXH
  (w:=wY) (W:=W) (WF:=f.WF) (s:=1860) (q:=q) (T:=T) (H:=H) (J:=12149) (d:=6862)
  (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
  (Subtype.val:R->I) (fun _=>354) (regular f) 354
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  ex kh
  (fun i hi=>by
   by_cases hr:i∈regular f
   ·exact .inl ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   have hm:i∈uhu f:=by by_contra hh;exact hi (by simp[ufg,hr,hh])
   obtain ⟨j,hj⟩:=cover i hm
   exact .inr ⟨j,hj,by simp[ufg,hr,hm]⟩)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
  (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
  (fun r=>(Finset.mem_filter.mp r.property).2.1)
  (fun r=>(Finset.mem_filter.mp r.property).2.2) lg hx hn hb bad max73 (by decide) U S P t p room
  htr73 hsize (by unfold H;omega) (by decide) (by decide)
  (high f) (by intro i hi;have h:f.k i=2:=(Finset.mem_filter.mp hi).2;simp[ucC,resultantOrder,h]<;>decide) mov rfl rfl rfl edge ready hsurp
 clear hsurp edge rule ready pass
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q:=by
  intro j a
  have:T+1860*H<=260092400*q:=by dsimp only[T,H];omega
  exact (zcap j a).trans this
 have hWmax:ubm Q wY<=24500000000:=by
  change W+1860*(f.WF-1048574)<=_ at eff
  rw[show wY-1=1048574 by decide] at wt
  omega
 have hRoot: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz he
  refine roots z he hz (Az z) (deg z hz) (van z hz)
   (fun i=>by rw[udz];exact agree z hz i) (unitfit z hz) ?_
  have hload:=un6 f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
  unfold W weZ
  have hl:=low z hz
  unfold ufJ A48 at hload ⊢
  omega
 have hWint:(W:ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+5580*L+
  1400*((three f).card:ℤ)+11378*U.card+7440*t.natDegree+B:=by
  unfold W weZ ufJ A48
  omega
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(4072:ℤ)*((Az z).card-(A48:ℤ))<=437000000:=by
  intro z hz
  have hsite (i:I) (hi:i∈Az z):
   (8144:ℤ)+1860*ucU.charge (f.k i) +
    (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (11378:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0)<=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i (fun hk h=>unitfit z hz i hk hi (by rw[h,eval_zero]))
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold ub7.bill resultantOrder ucC at o
   unfold ucU.charge
   rw[min_eq_left hk]
   by_cases hj:i∈U
   ·have h:=u1 i hj
    have nr:=notreg (by omega)
    simp[h,hj,three,nr] at o ⊢
    omega
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three,hj] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i hi=>hsite i hi)
  rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   <- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
   <- Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hcg:=urQ f kcap (Az z)
  have hgg:=tl z hz
  rw[<-hcg] at hgg
  have hfl:wY-1<=f.WF:=f.lower
  have hintW:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hintW
  rw[hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
  push_cast at hsumL ⊢
  have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have bb:=low z hz
  have capE:=bnd73.2
  omega
 exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩
end
section
open ucb
theorem wij (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β:ℕ) (lite:Bool) (bl:β<=1) (rule:wiG f U S P t p β)
 (bnd73:e<=10240/\(uhu f).card<=300000)
 (small:count f.k 0+count f.k 1+count f.k 3<=112561/\B<=120000000)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β (uhu f).card)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:100000000000<=S.card) (tl:∀z∈S,1860*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)+708*((uhu f).card:ℤ)<=437000000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=22500000000)
 (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<=d/\d<=10400/\
  ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=373553/\
   g.Passage A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain)):
 FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o (ub7.ufN.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 1860 19589 wY (weo f U L t.natDegree B)
  (260000000*q+1860*mixed q f.F) 14432 gain):
  uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β bl rule bnd73 small E cheap ready pass
   Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.ufN.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 1860 (ub7.ufN.ufI lite) 19589 q (ub7.uAQk.height (d+1)))<=wee q 1 (ub7.ufN.ue2 lite d):=by
  simp only[wee,Nat.cast_one,mul_one]
  exact ub7.uAQk.u1q lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000<=weo f U L t.natDegree B:=by
  have part73:=part f kcap
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.uAQk.travel1984591 (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 14432 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
section UnitLedgerShape68
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
open ub2
open ucD.uc3
open ueX.uiv (ugR)
open ucu (nativeExceptional)
def ukD (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β
def VjO (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ueX.uiv.Exc73.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β (nativeExceptional D)
def xR7 (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ukD D t gain o d i β\/(VjO D t gain o d i β\/ukD D t 0 0 0 i β)
theorem xR7.mono77 {D:ubN} {t:K[X]} {B C o d i β:ℕ}
 (h:xR7 D t B o d i β) (le:B<=C):xR7 D t C o d i β:=by
 rcases h with ord|exc|free
 ·left
  unfold ukD ugR at ord ⊢
  exact lt_of_lt_of_le ord (by gcongr)
 ·right;left
  unfold VjO ueX.uiv.Exc73.ugR at exc ⊢
  exact lt_of_lt_of_le exc (by gcongr)
 ·exact .inr (.inr free)
open uby (denominator)
def hot77 (D:ubN) (t:K[X]) (b du i l c ℓ:ℕ):Prop:=
 Hot77 (cost D) D.n0 D.n1 D.n3 b du t.natDegree i (uhK D i) (ucL D t)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (nativeExceptional D)
def hotStart77 (D:ubN) (t:K[X]) (b du i l c ℓ:ℕ):Prop:=
 HotStart77 (cost D) D.n0 D.n1 D.n3 b du t.natDegree i (uhK D i) (ucL D t)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (nativeExceptional D)
def hotCarry77 (D:ubN) (t:K[X]) (b du i l c ℓ:ℕ):Prop:=
 HotCarry77 (cost D) D.n0 D.n1 D.n3 b du t.natDegree i (uhK D i) (ucL D t)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (nativeExceptional D)
def hotX77 (D:ubN) (t:K[X]) (b S:ℕ):Prop:=
 108580833*D.n3+538946645*b+6318163*(denominator (D.gj 2)).natDegree+30125543605652 <
 100000000*cost D+151200570*D.n0+122883814*D.n1+63957965*t.natDegree+
 213530466*ucL D t+5059389*nativeExceptional D+80785*S
def hotY77 (D:ubN) (t:K[X]) (b S:ℕ):Prop:=
 109896877*D.n3+307998371*b+9589497*(denominator (D.gj 2)).natDegree+28711673205759 <
 100000000*cost D+167012961*D.n0+114892473*D.n1+97279458*t.natDegree+
 228978969*ucL D t+423*nativeExceptional D+55334*S
def qiF (D:ubN) (t:K[X]) (db ix:ℕ):Prop:=
 797967*D.n0+878625*D.n3+224912921481<=712170*(D.W_F-5242874)+720783*D.n1+2554875*db+901350*t.natDegree+524160*ix+1748205*ucL D t+3868830*D.n0
def uAn1 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool) (loss gap:ℕ):Prop:=
 ¬ukD D t (5580*loss+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*gap)) 1 (ub7.ufN.ue2 lite db) ix 0/\
 ¬ukD D t 0 0 0 ix 0
theorem ukD.uAnG {D:ubN} {t:K[X]} {B o d i β:ℕ}
 (h:ukD D t B o d i β) (tn:t≠0):
 31761332596176+121346493*D.n3<=
  100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+478575429*t.natDegree+
  226996932*i+91946*B:=by
 have jt:=ulf D tn
 unfold ukD ugR ueX.uiv.wya at h
 split_ifs at h<;>omega
structure zjF (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 degreeMax:db<=10400
 hot76:5519774<=D.W_F
 marked:∀ B o d β k:ℕ,ueX.uiv.invoice77 (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree B o d ix β k->
  B<=5580*D.n0+10210*db+4000000->
  382*(D.n0+D.n1+D.n3+nativeExceptional D)<=382*293000+B+8800*t.natDegree
 toll:8800*t.natDegree<=63600000\/
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree<=2200*(235920+2*D.n3)+244660000
 pass:31761332596176+121346493*D.n3+177000000000+545000000*db+1+91946*(8800*t.natDegree)<=
  100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*63600000\/
  31761332596176+121346493*D.n3+177000000000+545000000*db+1+91946*(8800*t.natDegree)+91946*(2200*(D.W_F-5242874+4*D.n0+2*D.n1))<=
  100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*(2200*(235920+2*D.n3)+244660000)
 joint73:1860*82300+7440*t.natDegree+5580*D.n0+10210*db+4000000+708*nativeExceptional D<=437000000
 cost73:5580*D.n0+10210*db+4000000<=120000000
 index73:ix<=10240
 x77:ueX.Grade77.Shape.limits .hot ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) db t.natDegree (ucL D t) (denominator (D.gj 2)).natDegree
 y77:ueX.Grade77.Shape.limits .far ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) db t.natDegree (ucL D t) (denominator (D.gj 2)).natDegree
 counts73:D.n0+D.n1+D.n3<=112561/\nativeExceptional D<=300000
 eff:7200*1476740+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+4000000+2200*(D.W_F-1048574)<=21805000000+1+382*(D.n0+D.n1+D.n3)
 mid:7200*1476740+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+4000000+2200*(D.W_F-1048574)+4000*(D.n0+D.n1+D.n3)<=
  21980000000+1+382*(D.n0+D.n1+D.n3)+4000*13000
 blend:7200*1476740+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+4000000+2200*(D.W_F-1048574)+13028*(D.n0+D.n1+D.n3)<=
  22225000000+1+382*(D.n0+D.n1+D.n3)+13028*13000
theorem zjF.reduce {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
 (h:zjF D t db i lite) (ps:ukD D t B o (ub7.ufN.ue2 lite d) i β)
 (op:o<=4) (dd:d<=db):
 ∃C:ℕ,C<=B/\ukD D t C o (ub7.ufN.ue2 lite d) i β/\
  (8800*t.natDegree+C<=63600000\/
   2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(235920+2*D.n3)+244660000):=by
 let allowance68:=max 63600000 ((2200*(235920+2*D.n3)+244660000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have cap:=h.degreeMax
 have ht:=h.toll
 by_cases ok:8800*t.natDegree+B<=allowance68
 ·exact ⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine ⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 unfold ukD ugR ueX.uiv.wya ub7.ufN.ue2
 split_ifs<;>omega
private theorem cap77 (d D:ℕ) (dd:d<=D) (cap:D<=10400) :
 ueX.uiv.wya d<=177000000000+545000000*D:=by
 unfold ueX.uiv.wya
 clear * - dd cap
 split_ifs <;> omega
private theorem allow77 (A B vX vY vZ:ℕ)
 (h:A+91946*vZ<=B+91946*63600000\/A+91946*vZ+91946*vX<=B+91946*vY) :
 A<=B+91946*(max 63600000 (vY-vX)-vZ):=by
 have l:=le_max_left 63600000 (vY-vX)
 have r:=le_max_right 63600000 (vY-vX)
 generalize max 63600000 (vY-vX)=M at *
 clear * - h l r
 omega
def boosted77 (D:ubN) (t:K[X]) (B db i k:ℕ):Prop:=
 ueX.uiv.invoice77 (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree B 4 db i 0 k
theorem zjF.reduce77 {D:ubN} {t:K[X]} {db B i k:ℕ} {lite:Bool}
 (h:zjF D t db i lite) (ps:boosted77 D t B db i k)
 (choice:k=0\/∃j,(j,k)∈ub7.Graph.steps77 db) :
 ∃ C:ℕ,C≤B/\boosted77 D t C db i k/\
  (8800*t.natDegree+C<=63600000\/
   2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(235920+2*D.n3)+244660000):=by
 have hp:=h.pass
 have ht:=h.toll
 have cap:=h.degreeMax
 let limit:=max 63600000 ((2200*(235920+2*D.n3)+244660000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 by_cases hit:8800*t.natDegree+B<=limit
 ·exact ⟨B,le_rfl,ps,by unfold limit at hit;clear * - hit ht;omega⟩
 refine ⟨limit-8800*t.natDegree,by clear * - hit;omega,?_,by unfold limit;clear * - ht;omega⟩
 have full:=allow77 _ _ _ _ _ hp
 rcases choice with rfl|⟨j,step⟩
 ·refine .inr ⟨rfl,rfl,rfl,by decide,?_⟩
  unfold ueX.uiv.pass77 limit
  norm_num [ub7.Graph.toll77]
  linarith only [full,Nat.zero_le i,Nat.zero_le (ucL D t),Nat.zero_le t.natDegree,Nat.zero_le db]
 ·have price:=ueX.uiv.toll77_bound step cap
  have kh:=(ub7.Graph.step77_bounds step).2.1
  refine .inr ⟨rfl,rfl,rfl,by clear * - kh;omega,?_⟩
  unfold ueX.uiv.pass77
  unfold limit
  linarith only [full,price,Nat.zero_le i,Nat.zero_le (ucL D t),Nat.zero_le t.natDegree]
theorem zjF.refused {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
 (h:zjF D t db i lite) (ps:¬ukD D t B o (ub7.ufN.ue2 lite d) i β)
 (op:o<=4) (dd:d<=db):
  (8800*t.natDegree+B<=63600000\/
   2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B<=2200*(235920+2*D.n3)+244660000):=by
 have hp:=h.pass
 have cap:=h.degreeMax
 unfold ukD ugR ueX.uiv.wya ub7.ufN.ue2 at ps
 split_ifs at hp ps<;>omega
def charged77 (t n m v d z i J c l k:ℕ):Prop:=
 ueX.uiv.pass77 t n m v J z i (5580*l+((8210+2*k)*d-(6568+2*k)*c)) (ub7.Graph.toll77 k d)
theorem stop77 {t n m v d z i J c l:ℕ}
 (lo:36<d) (hi:d<=10400) (cc:c<=d)
 (miss:¬charged77 t n m v d z i J c l (ub7.Graph.last77 d)) :
 Stop77 t n m v d z i J c l:=by
 unfold charged77 ueX.uiv.pass77 at miss
 unfold ub7.Graph.last77 at miss
 split_ifs at miss with band1 band2 band3
 ·refine (.inl ⟨by clear * - lo band1;omega,by clear * - lo band1;omega,?_⟩)
  norm_num [ub7.Graph.toll77] at miss
  clear * - miss cc
  omega
 ·refine (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,?_⟩))
  norm_num [ub7.Graph.toll77] at miss
  clear * - miss cc
  omega
 ·refine (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,?_⟩)))
  norm_num [ub7.Graph.toll77] at miss
  clear * - miss cc
  omega
 ·refine (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,?_⟩)))
  norm_num [ub7.Graph.toll77] at miss
  clear * - miss cc
  omega
theorem late77 {t n m v d z i J c l j k:ℕ}
 (lo:36<d) (hi:d<=10400) (cc:c<=d)
 (pair:(j,k)∈ub7.Graph.steps77 d)
 (miss:¬charged77 t n m v d z i J c l k) :
 Late77 t n m v d z i J c l:=by
 unfold charged77 ueX.uiv.pass77 at miss
 unfold ub7.Graph.steps77 at pair
 split_ifs at pair with band1 band2 band3 <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inl ⟨by clear * - lo band1;omega,by clear * - lo band1;omega,(.inl ?_)⟩)
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inl ⟨by clear * - lo band1;omega,by clear * - lo band1;omega,(.inr ?_)⟩)
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,(.inl ?_)⟩))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,(.inr (.inl ?_))⟩))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,(.inr (.inr (.inl ?_)))⟩))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,(.inr (.inr (.inr (.inl ?_))))⟩))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,(.inr (.inr (.inr (.inr ?_))))⟩))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,(.inl ?_)⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,(.inr (.inl ?_))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,(.inr (.inr (.inl ?_)))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,(.inr (.inr (.inr (.inl ?_))))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,(.inr (.inr (.inr (.inr ?_))))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,(.inl ?_)⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,(.inr (.inl ?_))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,(.inr (.inr (.inl ?_)))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,(.inr (.inr (.inr (.inl ?_))))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,(.inr (.inr (.inr (.inr ?_))))⟩)))
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
theorem pick77 {t n m v d z i J c l j k:ℕ}
 (lo:36<d) (hi:d<=10400) (cc:c<=d)
 (pair:(j,k)∈ub7.Graph.steps77 d)
 (miss:¬charged77 t n m v d z i J c l j) :
 Pick77 t n m v d z i J c l k (ub7.Graph.toll77 k d):=by
 unfold charged77 ueX.uiv.pass77 at miss
 unfold ub7.Graph.steps77 at pair
 split_ifs at pair with band1 band2 band3 <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inl ⟨by clear * - lo band1;omega,by clear * - lo band1;omega,rfl,?_,?_⟩)
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inl ⟨by clear * - lo band1;omega,by clear * - lo band1;omega,rfl,?_,?_⟩))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inr (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,rfl,?_,?_⟩)))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,rfl,?_,?_⟩))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,rfl,?_,?_⟩)))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,rfl,?_,?_⟩))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band1 band2;omega,by clear * - band1 band2;omega,rfl,?_,?_⟩)))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,rfl,?_,?_⟩))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,rfl,?_,?_⟩)))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,rfl,?_,?_⟩))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,rfl,?_,?_⟩)))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band2 band3;omega,by clear * - band2 band3;omega,rfl,?_,?_⟩))))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
 ·rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,rfl,?_,?_⟩)))))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,rfl,?_,?_⟩))))))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,rfl,?_,?_⟩)))))))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,rfl,?_,?_⟩))))))))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
  ·refine (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by clear * - band3 hi;omega,by clear * - band3 hi;omega,rfl,?_,?_⟩))))))))))))))))
   ·norm_num [ub7.Graph.toll77]
    <;> ring
   norm_num [ub7.Graph.toll77] at miss
   clear * - miss cc
   omega
def hotK77 (D:ubN) (t:K[X]) (b i l c k:ℕ):Prop:=
 charged77 (cost D) D.n0 D.n1 D.n3 b t.natDegree i (ucL D t) c l k
def unboosted77 (D:ubN) (t:K[X]) (b i l c k:ℕ):Prop:=
 ueX.uiv.pass77 (cost D) D.n0 D.n1 D.n3 (ucL D t) t.natDegree i
  (5580*l+(8210*b-6568*c)) (ub7.Graph.toll77 k b)
theorem hotSmall77 {D:ubN} {t:K[X]} {b du i l c ℓ:ℕ}
 (sm:b<=36) (miss:¬VjO D t (5580*l) 0 0 i 0):hot77 D t b du i l c ℓ:=by
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 refine .inl ⟨by clear * - sm;omega,?_⟩
 unfold VjO ueX.uiv.Exc73.ugR at miss
 norm_num at miss
 clear * - miss cut
 omega
theorem hotSame77 {D:ubN} {t:K[X]} {b du i l c ℓ:ℕ}
 (eq:c=b) (miss:¬VjO D t (5580*l) 0 0 i 1):hot77 D t b du i l c ℓ:=by
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 refine .inr (.inl ⟨by clear * - eq;omega,?_⟩)
 unfold VjO ueX.uiv.Exc73.ugR at miss
 norm_num at miss
 clear * - miss cut
 omega
theorem hotBegin77 {D:ubN} {t:K[X]} {b du i l c ℓ:ℕ}
 (cc:c<=b) (miss:¬VjO D t (5580*l+(8210*b-6568*c)) 1 b i 0)
 (mx:¬hotX77 D t b (5580*l+(8210*b-6568*c))):hotStart77 D t b du i l c ℓ:=by
 constructor
 ·have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
  unfold VjO ueX.uiv.Exc73.ugR at miss
  norm_num at miss
  clear * - miss cut cc
  omega
 ·unfold hotX77 at mx
  clear * - mx cc
  omega
theorem hotUpgrade77 {D:ubN} {t:K[X]} {b i l c k:ℕ} (cc:c<=b)
 (old:ukD D t (5580*l+(8210*b-6568*c)) 1 b i 0)
 (diff:ub7.Graph.toll77 k b+91946*(2*k)*c<9500000000+5571797544+542502890*b+91946*(2*k)*b) :
 hotK77 D t b i l c k:=by
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 unfold ukD ueX.uiv.ugR at old
 norm_num at old
 unfold hotK77 charged77 ueX.uiv.pass77
 rw [Nat.add_mul,Nat.add_mul]
 rw [Nat.mul_assoc 91946 (2*k) c,Nat.mul_assoc 91946 (2*k) b] at diff
 have le:=Nat.mul_le_mul_left (2*k) cc
 clear * - old cc diff cut le
 omega
theorem hotInside77 {D:ubN} {t:K[X]} {b i l c k:ℕ} (cc:c<=b)
 (gate:hotK77 D t b i l c k) (need:¬unboosted77 D t b i l c k):c<b:=by
 refine lt_of_le_of_ne cc ?_
 rintro rfl
 apply need
 unfold hotK77 charged77 at gate
 unfold unboosted77
 rw [Nat.add_mul,Nat.add_mul,Nat.add_sub_add_right] at gate
 exact gate
theorem hotReceipt77 {D:ubN} {t:K[X]} {b i B k:ℕ} (hk:k<=1500)
 (pass:ueX.uiv.pass77 (cost D) D.n0 D.n1 D.n3 (ucL D t) t.natDegree i B (ub7.Graph.toll77 k b)) :
 boosted77 D t B b i k:=by
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 rw [cut] at pass
 exact .inr ⟨rfl,rfl,rfl,hk,pass⟩
def hotSide77 (D:ubN) (t:K[X]) (b i l c:ℕ):Prop:=
 3771<=b->c<b->
 Late77 (cost D) D.n0 D.n1 D.n3 b t.natDegree i (ucL D t) c l\/
 ¬hotY77 D t b (5580*l+(8210*b-6568*c))
def uAYG (D:ubN) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (_lite:Bool) (packet:ℕ->ℕ->Prop) (loss gap:ℕ):Prop:=
 36<db/\gap<db/\
 (hotStart77 D t db U.natDegree ix loss gap (min D.n0 (loss+10))->
  hotCarry77 D t db U.natDegree ix loss gap (min D.n0 (loss+10)))/\
 hotK77 D t db ix loss gap (ub7.Graph.last77 db)/\
 ∀ j k,(j,k)∈ub7.Graph.steps77 db->¬hotK77 D t db ix loss gap j->
 ∀ l c:ℕ,l≤D.n0->c≤db->¬unboosted77 D t db ix l c k->
 ∀ c₀ l₀:ℕ,c₀≤c->¬unboosted77 D t db ix l₀ c₀ k->
 packet c₀ ((5*(D.n0-l)+8*(c-c₀))/8)/\
 (ukD D t (5580*l+(8210*db-6568*c)) 1 db ix 0->
  ub7.Graph.toll77 k db+91946*(2*k)*c<9500000000+5571797544+542502890*db+91946*(2*k)*db)
structure zoT (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ->ℕ->Prop) (lite:Bool) (packet:ℕ->ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=31200
 small:100*db+150*t.natDegree<=1035408/\t.natDegree<=6000
 few:D.n0+t.natDegree<=12560
 active:∀ (loss gap:ℕ),loss<=D.n0->
  ¬udI.Ledger.uij D cut t U ix (2241+loss+ucL D t) gap 501->zjF D t db ix lite
 mode:lite=false
 offer:∀ (loss gap:ℕ),loss<=D.n0->eligible loss gap->
  ((¬ukD D t (5580*loss) 0 0 ix 0)/\db<=36\/
   (¬ukD D t (5580*loss) 0 0 ix 1)/\gap=db\/
   (36<=db/\uAn1 D t db ix lite loss gap))->
  hot77 D t db du ix loss gap (min D.n0 (loss+10))->
  hotSide77 D t db ix loss gap->
  udI.Ledger.uij D cut t U ix (2241+loss+ucL D t) gap 501\/
  uAYG D t db ix cut U lite packet loss gap
structure zfP (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ->ℕ->Prop) (lite:Bool) (packet:ℕ->ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=31200
 small:100*db+150*t.natDegree<=1035408/\t.natDegree<=6000
 few:D.n0+t.natDegree<=12560
 branch:zo5 D t db du ix cut U eligible (decide (db+D.n0<=32)) packet\/zoT D t db du ix cut U eligible lite packet
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitLedgerShape68
section UnitActiveShape68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uCSi (t n m v e b u z i a J τ c:ℤ)
 (mu74:1000000*t+2297518*n+1148640*m-1098530*v-95867*τ<287028000000)
 (width:1000*t+1278*(2*n+m)<=317345000+1210*v) (ct:n+m+v<=112561)
 (pn:0<=n) (pm:0<=m) (pv:0<=v)
 (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jn:J<=m) (jt:J<=z)
 (big:2097163+11*v<=7*t+8*(n+m))
 (small:1000*t+1300*(2*n+m)<=318339000+1197*v)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
 (de:τ+4*z+4*i+a<=t) (ec:e<=c)
 (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000)
 (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295248000000)
 (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295393000000):
 n+m+v<=112561/\3*(b+z+i)+2*(n+z)<=31200/\100*b+150*z<=1035408:=by
 have room:3*(b+z+i)+2*(n+z)<31201:=by
  linarith only[width,mu74,cap,de,pn,pm,pv,hu,hi,ha,jp]
 have width':100*b+150*z<1035409:=by
  linarith only[width,cap,pn,pm,pv,hu,hi,ha,jp]
 exact ⟨ct,by clear * - room;omega,by clear * - width';omega⟩
theorem VmD (t n m v e b u z i a J:ℤ) (hot:276900<=t)
 (pn:0<=n) (pm:0<=m) (pv:0<=v)
 (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
 (jp:0<=J) (jn:J<=m) (jt:J<=z)
 (upz:1000*t+1278*(2*n+m)<=317345000+1210*v)
 (big:2097163+11*v<=7*t+8*(n+m))
 (small:1000*t+1300*(2*n+m)<=318339000+1197*v)
 (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
 (τ c:ℤ) (de:τ+4*z+4*i+a<=t) (ec:e<=c)
 (mu74:1000000*t+2297518*n+1148640*m-1098530*v-95867*τ<287028000000)
 (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290715000000)
 (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295248000000)
 (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<301276355165)
 (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<298266541879)
 (zYN:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<441195186362)
 (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295393000000):
 e<=300000/\z<=6000/\(∀B:ℤ,0<=B->B<=5580*n+10210*b+4000000->
  31751832596176+121346493*v<=100000000*t+130003752*n+125922976*m+478575429*z+
   226996932*i+91946*B->382*(n+m+v+e)<=382*293000+B+8800*z)/\
 (8800*z<=63600000\/
  2200*(t+4*n+2*m)+8800*z<=2200*(235920+2*v)+244660000)/\
 (31761332596176+121346493*v+177000000000+545000000*b+1+91946*(8800*z)<=
  100000000*t+130003752*n+125922976*m+190561562*z+91946*63600000\/
 31761332596176+121346493*v+177000000000+545000000*b+1+91946*(8800*z)+91946*(2200*(t+4*n+2*m))<=
  100000000*t+130003752*n+125922976*m+190561562*z+91946*(2200*(235920+2*v)+244660000))/\
 7200*1476740+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+4000000+
  2200*(4194300+t)<=21805000000/\
 7200*1476740+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+4000000+
  2200*(4194300+t)+4000*(n+m+v)<=21980000000+4000*13000/\
 (820250000*n+5010000000000+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2241+n+J)->
 7200*1476740+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+4000000+
  2200*(4194300+t)+13028*(n+m+v)<=22225000000+13028*13000)/\
 1860*82300+7440*z+5580*n+10210*b+4000000+708*e<=437000000/\
 5580*n+10210*b+4000000<=120000000/\
 i<=10240/\
 ueX.Grade77.Shape.limits .hot t n m v e b z J τ/\
 ueX.Grade77.Shape.limits .far t n m v e b z J τ:=by
 have zt:z<=6000:=by linarith only[pn,pm,pv,hb,hu,hi,ha,jp,cap,de,mu74]
 refine ⟨?_,zt,?_,.inl (by clear * - zt;omega),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[pn,pm,pv,hz,hi,ha,big,de,ec,zYN]
 ·intro B bp capB hp
  linarith only[hot,pn,pv,hu,hz,ha,jp,cap,de,ec,ra,zYN,capB,hp]
 ·apply or_iff_not_imp_left.mpr
  intro neg
  linarith only[pn,pv,hu,hz,hi,ha,jp,upz,cap,neg]
 ·linarith only[pn,pm,hu,hi,ha,jn,jt,upz,big,cap]
 ·linarith only[pn,pm,hu,hi,ha,jn,jt,upz,big,cap]
 ·intro paid
  linarith only[hot,hu,hz,hi,ha,jt,big,small,cap,paid]
 ·linarith only[pn,pm,pv,hu,hz,hi,ha,jp,cap,de,ec,ra,zYN]
 ·linarith only[pn,pm,pv,hu,hz,hi,ha,jp,upz,cap]
 ·linarith only[pn,pm,pv,hb,hu,hz,ha,jp,cap,de,mu74]
 ·norm_num [ueX.Grade77.Shape.limits,ueX.Grade77.Shape.liftZero,ueX.Grade77.Shape.liftOne,ueX.Grade77.Shape.lossZero,ueX.Grade77.Shape.base,ueX.Grade77.Shape.order,ueX.Grade77.Shape.reg,ueX.Grade77.Shape.peak,ueX.Grade77.Shape.bad,ueX.Grade77.Shape.tangent,ueX.Grade77.Shape.force,ueX.Grade77.Shape.travel,ueX.Grade77.Shape.post,ueX.Grade77.Shape.deficit,ueX.Grade77.Shape.graph,ueX.Grade77.Shape.cut]
  exact ⟨by linarith only[pn,hn,hu,hz,hi,ha,jn,jt,upz,big,cap],
   by linarith only[pn,pm,hu,hi,ha,jn,jt,big,small,cap,de,ec,zYN],
   by linarith only[pn,pm,pv,hu,hz,hi,ha,jp,cap,de,ec,ra,zYN],
   by linarith only[pn,pm,hz,hi,ha,jp,big,de,ec,ra,zYN],
   by linarith only[pn,pm,hz,hi,ha,jp,big,de,ec,ra,zYN]⟩
 ·norm_num [ueX.Grade77.Shape.limits,ueX.Grade77.Shape.liftZero,ueX.Grade77.Shape.liftOne,ueX.Grade77.Shape.lossZero,ueX.Grade77.Shape.base,ueX.Grade77.Shape.order,ueX.Grade77.Shape.reg,ueX.Grade77.Shape.peak,ueX.Grade77.Shape.bad,ueX.Grade77.Shape.tangent,ueX.Grade77.Shape.force,ueX.Grade77.Shape.travel,ueX.Grade77.Shape.post,ueX.Grade77.Shape.deficit,ueX.Grade77.Shape.graph,ueX.Grade77.Shape.cut]
  exact ⟨by linarith only[pn,pm,hn,hu,hi,ha,jn,small,cap,de,ec,mp,zYN],
   by linarith only[pn,hb,hu,hi,ha,jn,jt,big,small,cap],
   by linarith only[pn,pm,pv,hu,hi,ha,jp,upz,cap,de,mu74],
   by linarith only[pn,pm,pv,hz,hi,ha,jp,big,de,ec,zYN],
   by linarith only[pn,pm,pv,hz,hi,ha,jp,big,de,ec,zYN]⟩
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:ubh D} {t:K[X]}
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
open ucl
open ucu (nativeExceptional)
theorem uBS7 (hot:276900<=cost D) (unpaid:ui1 s) (tp:uh7 D t)
 (r U:K[X]) (i:ℕ) (jG:ucL D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
 (H:uj3 D i)
 (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
  5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
 D.n0+D.n1+D.n3<=112561/\
 3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=31200/\
 (100*r.natDegree+150*t.natDegree<=1035408/\t.natDegree<=6000)/\D.n0+t.natDegree<=12560/\
 (∀loss gap:ℕ,loss<=D.n0->
  ¬udI.Ledger.uij D r t U i (2241+loss+ucL D t) gap 501->
  zjF D t r.natDegree i false):=by
 have mp:=unpaid.qoO
 have ct:=unpaid.zZU.2.1
 obtain ⟨fr,_,bad,high,short,_,sh41,tail,ra,rb,mu74,_,_,zYN,_⟩:=unpaid
 have few:D.n0+t.natDegree<=12560:=u9h.few41 (t:=cost D) (m:=D.n1) (v:=D.n3)
  (by clear * - cap;omega) sh41
 have wd:=sh41
 unfold cost wY at wd mp
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
  1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<295248000000:=by
  by_contra! paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=xT5 D
 rw[xbV] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap hot
 rw[show wY=1048575 from rfl] at high short lo cap hot
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear*-high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=318339000+1197*(D.n3:ℤ):=by clear*-short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
  5*(ucL D t:ℤ)<=7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear*-cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm⟩:=uCSi ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - mu74;omega) (by clear*-wd lo;omega) (by clear*-ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear*-mp lo;lia) bonus (by clear*-tail;omega)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,blend,joint73,cost73,index73,x77,y77⟩:=VmD ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (by clear*-hot lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear*-wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mu74;omega) (by clear*-mp lo;lia) bonus ra rb zYN (by clear*-tail;omega)
 refine ⟨by clear*-ct;omega,by clear*-rm;lia,by clear*-sm zt;lia,few,?_⟩
 intro loss gap hl unpaid65
 have pass65:820250000*(D.n0:ℤ)+5010000000000+2580250000*ucL D t<=
  331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
  7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
  8400000000*i+1100000000*U.natDegree+8100000000*(2241+(D.n0:ℤ)+ucL D t):=by
  unfold udI.Ledger.uij at unpaid65
  have nb:(0:ℤ)<=udI.Ledger.wg8 D r t U i D.n0 11:=by unfold udI.Ledger.wg8;split;exact le_rfl;exact le_max_left _ _
  clear*-unpaid65 hl nb
  lia
 specialize blend pass65
 refine ⟨by clear*-sm;lia,by clear*-lo hot;lia,?_,by clear*-lo tl;lia,by clear*-lo ps;lia,
  by exact_mod_cast joint73,by exact_mod_cast cost73,by exact_mod_cast index73,x77,y77,
  by clear*-ct ne73;omega,by clear*-lo eff;lia,
  by clear*-lo mid;lia,by clear*-lo blend;lia⟩
 intro B o d β k pass capB
 have h:=ueX.uiv.mark77 _ _ _ _ _ _ _ _ _ _ _ _ _ (ulf D tp.tn) rfl pass
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear*-lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitActiveShape68
end
section
section UnitBlockFourthTNodeReady50
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
section
theorem xEE (h g v A B F l m n N κ:K[X])
 (tv:t=g*v)
 (a:(v*h^2)^2*h∣op A κ (N*(B*mix A B F (v*l) m n+F*base A B F))):
 let a:=t^4*(g*A)
 let b:=t^2*(g*B)
 let c:=g*F
 t^18*g^5*h^5∣op a κ (N*(b*mix a b c l (t*(g*m)) (t^3*(g*n))+c*base a b c)):=by
 dsimp only
 rw[ztc,zwh]
 let J:=N*g^2*(B*mix A B F (t*l) (g*m) (g*n)+g^2*F*base A B F)
 have e:N*(t^2*(g*B)*(t^6*g^2*mix A B F (t*l) (g*m) (g*n))+g*F*(t^8*g^4*base A B F))=
  (t^2)^4*(g*J):=by unfold J;ring
 rw[e,LinearJet.Pencil.Reduced.Equiv.qEV,ukk _ _ _
  _ (ufG _) (uku _),mul_comm g A,udK.Square.VQ1]
 have ej:J=g^4*(N*(B*mix A B F (v*l) m n+F*base A B F)):=by
  unfold J;rw[tv,u7n];ring
 obtain ⟨W,hw⟩:=a
 exact ⟨W,by rw[ej,ukk _ _ _ _ (ufG _) (uku _),hw,tv];ring⟩
theorem zTN {H m t g h J F L₀ v:K[X]}
 (cp:IsCoprime t H) (gn:g≠0) (tv:t=g*v)
 (pm:t*h∣H*(m+t*J)+L₀*(g*F)):
 ∃a:K[X],m=g*a/\v*h∣H*(a+v*J)+L₀*F:=by
 have gt:g∣t:=by rw[tv];exact dvd_mul_right _ _
 have gf:=(dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right g F) L₀)).mp
  ((dvd_mul_of_dvd_left gt _).trans pm)
 obtain ⟨a,ma⟩:=(dvd_add_left (dvd_mul_of_dvd_left gt J)).mp
  ((cp.of_isCoprime_of_dvd_left gt).dvd_of_dvd_mul_left gf)
 refine ⟨a,ma,(mul_dvd_mul_iff_left gn).mp ?_⟩
 rw[tv,ma] at pm
 convert pm using 1<;>ring
open ucD
theorem uAvp (s:ubh D):
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=mix a b c (Mi D 0) (Mi D 1) (Mi D 2)
 let L₁:=base a b c
 D.ResY=a*M^2+b*M*L₁+c*L₁^2:=by
 obtain ⟨p,hp⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨q,hq⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨r,hr⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 let M:=mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
 let L₁:=base (D.gj 2) (D.gj 1) (D.gj 0)
 have e:L₁*s.R^2=(delta s)^2*M:=by
  unfold L₁ M base mix
  rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   jet s 2 0,jet s 2 1,jet s 1 0]
  ring
 have en:planeMap (delta s)≠0:=fun v=>uiH s
  ((IsFractionRing.injective K[X] RatK) (by simpa using v))
 have em:planeMap M=planeMap L₁*(planeValue s)^2:=by
  change _=_*(planeMap s.R/planeMap (delta s))^2
  rw[div_pow,<-mul_div_assoc,eq_div_iff (pow_ne_zero _ en),<-map_pow,<-map_pow,
   <-map_mul,<-map_mul,e,mul_comm]
 have eL:L₁=(p^2+q*r)^2:=by unfold L₁ base;rw[hp,hq,hr,add_pow_char _ _ 2,mul_pow]
 have res:=uAVK s (planeMap p) (planeMap q) (planeMap r) 1 (planeMap (p^2+q*r))
  (by rw[hp,map_pow]) (by rw[hq,map_pow]) (by rw[hr,map_pow])
  (by rw[one_pow,one_mul,map_add,map_pow,map_mul])
 rw[(unF s).1] at res
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow,one_pow,mul_one] at res
 change D.ResY=D.gj 2*M^2+D.gj 1*M*L₁+D.gj 0*L₁^2
 apply (IsFractionRing.injective K[X] RatK)
 change planeMap D.ResY=planeMap _
 simp only[map_add,map_mul,map_pow,em,eL] at res ⊢
 rw[res]
 ring
theorem uDjE (s:ubh D) (tp:uh7 D t) (ct:ChartNative47 D)
 (h g:K[X]) (hd:h.derivative=1) (hm:h∣Ndom) (ht:h∣t) (hf:h∣D.gj 0) (ge:g=EuclideanDomain.gcd t (D.gj 0))
 (p:wlA D t h):
 (∀f:Twin s,f.C0.derivative=0->t^18*g^5*h^5∣f.E*f.C0^2)/\t^19*g^6*h^6∣D.ResY:=by
 have hg:h∣g:=by rw[ge];exact EuclideanDomain.dvd_gcd ht hf
 obtain ⟨r,re,rt,_,rc,rp⟩:=Xbc tp ct
 rw[<-ge] at re
 subst r
 have gn:g≠0:=ne_zero_of_dvd_ne_zero tp.tn rt
 obtain ⟨v,tv⟩:=rt
 have d0 (A:K[X]) (k:t^2*h∣(t*p.H*A).derivative):t^2∣(t*p.H*A).derivative:=
  (dvd_mul_right _ h).trans k
 obtain ⟨A,aa⟩:=rp _ (uw3 tp.tn p.hc (d0 _ p.pa) (d0 _ p.pc))
 obtain ⟨B,bb⟩:=rp _ (uw3 tp.tn p.hc (d0 _ p.pb) (d0 _ p.pc))
 obtain ⟨F,ec⟩:=rc
 have ea:=p.ea;have eb:=p.eb;have pa:=p.pa;have pb:=p.pb;have pc:=p.pc;have pl:=p.pl
 have pm:=p.pm;have pn:=p.pn;have pz:=p.pz
 rw[aa] at ea pa pz
 rw[bb] at eb pb
 rw[ec] at pc pl
 rw[ec,mul_assoc t p.B.derivative] at pm
 rw[bb,mul_assoc t p.A.derivative] at pn
 obtain ⟨m,mm,h0⟩:=zTN p.hc gn tv pm
 obtain ⟨n,nn,h1⟩:=zTN p.hc gn tv pn
 rw[bb,<-mul_assoc v] at h0
 rw[aa,<-mul_assoc v] at h1
 have em:=p.em;have en:=p.en
 rw[mm] at em
 rw[nn] at en
 have fz:v*h∣p.L0*A:=by
  apply (mul_dvd_mul_iff_left gn).mp
  rwa [<-mul_assoc,<-tv,mul_left_comm g]
 obtain ⟨core,div⟩:=qO8 s h g v A B F (Mi D 0) m n p.H p.L0 p.y tp.tn gn tv hd hm hg ea eb ec rfl em en p.hc
  (uDi9 gn tv ec ge) p.ld p.yd pa pb pc pl h0 h1 fz
 constructor
 case right=>
  rw[uAvp s,ea,eb,ec,em,en,ztc,zwh,tv,u7n]
  obtain ⟨W,hw⟩:=div
  refine ⟨W,?_⟩
  linear_combination g^25*v^16*hw
 intro f fc
 have cp:=zbe tp
 have cg:IsCoprime t (loc (ueL s)):=cp.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.zjd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.zjd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have cc:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
 have cr:=cc.of_isCoprime_of_dvd_left (show g∣t from ⟨v,tv⟩)
 apply ((cc.pow_left.mul_left cr.pow_left).mul_left (cc.of_isCoprime_of_dvd_left ht).pow_left).dvd_of_dvd_mul_left
 rw[<-qBn f fc,ea,eb,ec,em,en]
 exact xEE h g v A B F _ _ _ _ _ tv (core f)
end
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
attribute [local irreducible] uhK
end
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
attribute [local irreducible] uhK
theorem uBA6 (s:ubh D) (tp:uh7 D t) (ct:ucD.ChartNative47 D)
 (g:K[X]) (ge:g=EuclideanDomain.gcd t (D.gj 0)) (i:I)
 (hk:D.k i=1) (hx:t.eval (BinaryIRSProfile.domain i)=0)
 (p:wlA D t (X-C (BinaryIRSProfile.domain i))):
 (∀f:Twin s,f.C0.derivative=0->t^18*g^5*(X-C (BinaryIRSProfile.domain i))^5∣f.E*f.C0^2)/\
 t^19*g^6*(X-C (BinaryIRSProfile.domain i))^6∣D.ResY:=by
 have hd:(X-C (BinaryIRSProfile.domain i):K[X]).derivative=1:=by rw[map_sub,derivative_C,derivative_X,sub_zero]
 have hf:X-C (BinaryIRSProfile.domain i)∣D.gj 0:=by
  have q0:=uqS (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,uuk,p.ea,p.eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 exact uDjE s tp ct _ g hd (dvd_iff_isRoot.mpr (ujw i)) (dvd_iff_isRoot.mpr hx) hf ge p
theorem zBq (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D t) (jet:wsq D t) (ct:ucD.ChartNative47 D)
 (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D t (X-C (BinaryIRSProfile.domain i)))):
 ∃A:Finset I,loc A∣t/\A.card=ucL D t/\t^18*(EuclideanDomain.gcd t (D.gj 0))^5*(loc A)^5∣f.E*f.C0^2:=by
 obtain ⟨g,ge,gt,_,dvd⟩:=uBdk f fc tp jet ct
 let A:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
 have at':loc A∣t:=by
  rw[<-pow_one (loc A)]
  apply umV
  intro i hi
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2
 refine ⟨A,at',rfl,?_⟩
 rw[<-ge]
 have nn:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 (ne_zero_of_dvd_ne_zero tp.tn gt))
 obtain ⟨W,hw⟩:=dvd
 rw[hw]
 apply mul_dvd_mul (dvd_refl _)
 apply umV
 intro i hi
 obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
 obtain ⟨p⟩:=nodes i hk hx
 have charge:=(uBA6 s tp ct g ge i hk hx p).1 f fc
 rw[hw] at charge
 exact (mul_dvd_mul_iff_left nn).mp charge
theorem uCbY (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D t) (jet:wsq D t) (ct:ucD.ChartNative47 D)
 (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D t (X-C (BinaryIRSProfile.domain i))))
 {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
 (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2):
 12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+11*D.n3+
  5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=zBq f fc tp jet ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=zoA r cp
 have q:=zoA t (zbe tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (peaks D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (wrN f)
 have fee:=natDegree_le_of_dvd div (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (udS A))
 rw[natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (udS _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (udS A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg] at fee
 have pe:(peaks D).card=D.n3:=by unfold peaks n3;congr 1
 rw[pe,ae] at fee
 unfold h at fee
 omega
theorem uA94 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D t) (jet:wsq D t) (ct:ucD.ChartNative47 D)
 (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D t (X-C (BinaryIRSProfile.domain i))))
 {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
 (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
 12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*uhK D ix+11*D.n3+
  5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=uCbY f fc tp jet ct nodes rn un ur rt cp d
 have b:=uBE1 f H M
 omega
end
section
theorem uDHa (t h A B F l m n H L₀:K[X]) (tn:t≠0) (ht:h∣t)
 (cp:IsCoprime t H)
 (pa:t^2∣(t*H*(h*A)).derivative) (pb:t^2∣(t*H*(h*B)).derivative)
 (pc:t^2∣(t*H*(h*F)).derivative)
 (pm:t∣H*m+L₀*(h*F)) (pn:t∣H*n+L₀*(h*B)) (pz:t∣L₀*(h*A)):
 let a:=t^4*(h*A)
 let b:=t^2*(h*B)
 let c:=h*F
 let M:=mix a b c l (t*m) (t^3*n)
 let L₁:=base a b c
 t^19*h^6∣a*M^2+b*M*L₁+c*L₁^2:=by
 dsimp only
 rw[ztc,zwh]
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 obtain ⟨v,hv⟩:=ht
 have vt:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have vn:=ne_zero_of_dvd_ne_zero tn vt
 have cv:=cp.of_isCoprime_of_dvd_left vt
 have cut (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative):
  v^2∣(v*H*X₀).derivative:=by
  rw[show t*H*(h*X₀)=h^2*(v*H*X₀) by rw[hv];ring,
   derivative_mul,uc9,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
 have db:=uA2b vn cv (cut A pa) (cut B pb) (cut F pc)
 rw[mul_left_comm L₀ h] at pm pn pz
 obtain ⟨m₀,hm,pm₀⟩:=VKY (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
 obtain ⟨n₀,hn₀,pn₀⟩:=VKY (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
 rw[hv] at pz
 have dm:=uAhc (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 have dw:=uA89 (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 let M:=mix A B F (v*l) m₀ n₀
 let L₁:=base A B F
 have div:v^3∣A*M^2+B*M*L₁+F*L₁^2:=by
  rw[pow_succ v 2,pow_two M,<-mul_assoc A]
  exact dvd_add (dvd_add (mul_dvd_mul dm dw)
   (by rw[mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right dw _)))
    (by rw[pow_two L₁];exact dvd_mul_of_dvd_right (mul_dvd_mul db ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
 obtain ⟨W,hw⟩:=div
 refine ⟨W,?_⟩
 rw[hm,hn₀,hv,u7n]
 unfold M L₁ at hw
 linear_combination h^25*v^16*hw
theorem uDhe (s:ubh D) (n:ugW.Normal D t) (jet:wsq D t):
 t^19*n.G^6∣D.ResY:=by
 obtain ⟨A,B,m,N,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=jet
 have h1:A=n.G*n.A:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (ha.symm.trans n.a)
 have h2:B=n.G*n.B:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (hb.symm.trans n.b)
 rw[uAvp s]
 rw[n.a,n.b,n.c,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[n.c] at pc pm
 exact uDHa _ _ _ _ _ _ _ _ _ _ n.tn n.gt cH pa pb pc pm pn pz
theorem uAmf (s:ubh D) (n:ugW.Normal D t) (jet:wsq D t)
 (tp:uh7 D t) (ct:ucD.ChartNative47 D)
 (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D t (X-C (BinaryIRSProfile.domain i)))):
 ucD.uc3.u3g D t n.G:=by
 refine ⟨n.VSa,uDhe s n jet,?_⟩
 intro i hk hx
 obtain ⟨p⟩:=nodes i hk hx
 have div:n.G∣EuclideanDomain.gcd t (D.gj 0):=EuclideanDomain.dvd_gcd n.gt ⟨_,n.c⟩
 exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd div 6)) (dvd_refl _)).trans
  (uBA6 s tp ct _ rfl i hk hx p).2
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ube
theorem uw8 (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:udK.ueG S 84 f.a)
 (tp:uh7 (x.d u.z u.hz.mem).D v.t):
 ∀i:I,(x.d u.z u.hz.mem).D.k i=1->v.t.eval (BinaryIRSProfile.domain i)=0->
  Nonempty (wlA (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 intro i hk ht
 exact u.xiL x hq rt pa tp i (by rwa [<-(x.d u.z u.hz.mem).orders]) ht
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockFourthTNodeReady50
section UnitBlockDarbouxPushSignal51
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem uCbs (ct:ChartNative47 D) (tp:uh7 D t)
 (res50:∀n:ugW.Normal D t,u3g D t n.G)
 (b:ugW D U P S r t u ix loss)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+4*t.natDegree/\
  ∃ (A B:K->K[X]) (g:K[X]),udI D V A B r t u g ix loss/\
   ∀i∈V,∃c:K[X],c≠0/\IsCoprime r c/\P i=c*A i/\S i=c*B i:=by
 obtain ⟨n⟩:=ugW.uAi7 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>uAAk (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (dn i hi).1 (dn i hi).2,<-sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):weI D (P i) (S i*t)=(d i)^4*weI D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,xOu]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,?_,fun i hi=>⟨d i,(dn i hi).1,(cr i hi).symm,pa i hi,sb i hi⟩⟩
 refine ⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩
 ·intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 ·intro i hi
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 ·intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,Vx7] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact qBm (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact qBm (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply (b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 420000
section
set_option maxRecDepth 11000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
structure wwI (s:ubh D) (r t u:K[X]) (ix cut ℓ:ℕ) (bonus:ℕ:=0):Prop where
 capMass:ℓ<=D.n0
 du:u.natDegree<=r.natDegree
 funds:uol (cost D) r.natDegree t.natDegree ix
 reserve:4545995067+39400*D.n3+5050*(off s).card+202775*ix+285418*r.natDegree+54042*u.natDegree+
  354475*t.natDegree+63642*(EuclideanDomain.gcd t (D.gj 0)).natDegree+216184*ℓ+216184*ucL D t <
  19433*cost D+17866*D.n1+400136*cut+21066*D.n0+305600*bonus
 limit:21*(ℓ+ucL D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4<=127000
 time:21*(ℓ+ucL D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4+cost D+
  4*D.n0+2*D.n1+2*ucL D t+4*r.natDegree+u.natDegree+t.natDegree<=472000/\
  7093000+4*D.n0+2*D.n1+2*ucL D t+4*r.natDegree+u.natDegree+t.natDegree<=7147780+cost D/\
  cost D+2*(4*D.n0+2*D.n1+2*ucL D t+4*r.natDegree+u.natDegree+t.natDegree)+4*r.natDegree+17*t.natDegree+ix<=664200
 roof:ix=0\/ubr.LinearJet.Pencil.Reduced.uez.uj3 D ix
def zce (D:ubN) (ℓ:ℕ) (t:K[X]):=2241+ℓ+ucL D t
def zhO (D:ubN) (ℓ:ℕ) (t u g:K[X]):=
 21*(ℓ+ucL D t)+8*(u.natDegree+g.natDegree)+2*t.natDegree+4
def wlM (D:ubN):=cost D-170000
def wxq (D:ubN) (ℓ:ℕ) (r t u g:K[X]):=
 2*D.n0+2*ℓ+2*D.n1+2*ucL D t+4*r.natDegree+u.natDegree+g.natDegree
def u4P (D:ubN) (ℓ:ℕ) (r t u g:K[X]):=
 7317780+wlM D-wxq D ℓ r t u g
def uxd (D:ubN) (ℓ:ℕ) (t u g:K[X]) (cut width:ℕ):=
 64449200+8*wlM D+6*cut-(zhO D ℓ t u g+width)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix δ cut ℓ bonus:ℕ} {s:ubh D}
variable (a:udI D U P S r t u g ix (zce D ℓ t)) (ok:wwI s r t u ix cut ℓ bonus)
variable {F:Bool-> u9q} {R:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L} {T J:K->ℕ} {y:K-> FractionRing K[X]} {h' f':BiPoly L}
variable (q:xpo D U P S r t u g (zce D ℓ t) F dL y T)
variable (p:jJ6 D U P S t ix δ h' f' R dL y J)
include a ok in
theorem u6j {width:ℕ} (hw:width<=3700):
 wlM D+3*1476740=4*1048575+cost D+65920/\
 uxd D ℓ t u g cut width+(zhO D ℓ t u g+width)=64449200+8*wlM D+6*cut/\
 zhO D ℓ t u g+width<=130700/\7093000<=u4P D ℓ r t u g:=by
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have lim:=ok.limit
 have lo:=ok.funds.tlo
 have tm:=And.intro ok.capMass ok.time
 unfold u4P wxq uxd wlM zhO
 have mass:=ok.capMass
 clear * - hw gd lim lo tm mass
 omega
include a ok in
theorem jJu {Z₀ width:ℕ} (tr:7317780+wlM D+79<=Z₀+wxq D ℓ r t u g)
 (hw:width<=3700) (band:width<=80\/7317780+wlM D+18000<=Z₀+wxq D ℓ r t u g)
 (de:δ<=2)
 (f:29*(F false).cost+21*(F true).cost+50*(503*D.n0+439*D.n1)+
  50*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)<=
  50*(1755*2097152+788*D.n3+101*(off s).card+64*D.ResY.natDegree))
 (l:29*(R false).cost+21*(R true).cost+50*64*(D.ResY.natDegree+16*ix+4)<=
  50*64*((20*1048575+9*cost D-4)+9*δ)):
 uol.jPx (cost D) r.natDegree t.natDegree ix δ (uxd D ℓ t u g cut width) Z₀ (wlM D) cut
  ((F false).cost+(R false).cost) ((F true).cost+(R true).cost) bonus:=by
 have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have fee:=ok.reserve
 obtain ⟨ec,eq,_,_⟩:=u6j a ok hw
 unfold zhO at eq
 unfold wxq at tr band
 exact uol.reserve fee ec eq gd de hw tr band f l
end ugI
end
end
section
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix δ cut ℓ bonus:ℕ} {s:ubh D}
variable (a:udI D U P S r t u g ix (zce D ℓ t)) (ok:wwI s r t u ix cut ℓ bonus)
variable {F:Bool-> u9q} {R:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L} {T J:K->ℕ} {y:K-> FractionRing K[X]} {h' f':BiPoly L}
variable (q:xpo D U P S r t u g (zce D ℓ t) F dL y T)
variable (p:jJ6 D U P S t ix δ h' f' R dL y J)
section
include a ok q p in
theorem zrQ (de:δ<=2) {j:K} (hj:j∈U):
 u4P D ℓ r t u g<=T j+J j/\T j+J j<=9132604:=by
 obtain ⟨A,R₀,_,_,h₀,k₀,e₀,_⟩:=q j hj
 obtain ⟨R₁,h₁,e₁,k₁,_⟩:=p j hj
 have lo:=ok.funds.tlo
 have hi:=ok.funds.thi
 have il:=ok.funds.ilo
 have b:=(a.base j hj).2.1
 rw[natDegree_mul (a.base j hj).1 a.tn] at h₁
 unfold u4P wlM wxq
 unfold zce at e₀
 constructor
 ·have lm:=ok.capMass
  clear*-h₀ h₁ e₀ e₁ lo lm
  omega
 ·clear*-k₀ k₁ h₀ h₁ de hi il b
  omega
include a ok q p in
theorem uD1o (de:δ<=2) (many:59000000000<=U.card):
 ∃ (V:Finset K) (Z₀ width:ℕ),V⊆U/\73000000<=V.card/\
  7317780+wlM D+79<=Z₀+wxq D ℓ r t u g/\Z₀<=12000000/\
  width<=3700/\(width<=80\/7317780+wlM D+18000<=Z₀+wxq D ℓ r t u g)/\
  ∀j∈V,T j+J j<=Z₀/\Z₀<=T j+J j+width:=by
 let b:=u4P D ℓ r t u g
 let k (j:K):=if T j+J j<b+18000 then (T j+J j-b)/80 else 225+(T j+J j-b-18000)/3701
 have n:7093000<=b:=(u6j a ok (le_refl 3700)).2.2.2
 have ex (j:K) (hj:j∈U):k j∈Finset.range 808:=by
  have ht:=zrQ a ok q p de hj
  rw[Finset.mem_range]
  unfold k
  split<;>omega
 have bins:∃i∈Finset.range 808,73000000<(U.filter (fun j=>k j=i)).card:=by
  by_contra! h
  have c:=Finset.sum_le_sum h
  rw[<-Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 808) (f:=k)
   (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
  omega
 obtain ⟨i,hi,c⟩:=bins
 have l:=Finset.mem_range.mp hi
 have low:b<=9132604:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  exact le_trans (zrQ a ok q p de hj).1 (zrQ a ok q p de hj).2
 have floor:7317780+wlM D<=b+wxq D ℓ r t u g:=by unfold b u4P;clear * -;omega
 by_cases first:i<225
 ·refine ⟨U.filter (fun j=>k j=i),b+80*i+79,80,Finset.filter_subset _ U,c.le,
   by omega,by omega,by decide,Or.inl le_rfl,?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  have s:b<=T j+J j:=(zrQ a ok q p de hj).1
  unfold k at e
  split at e<;>omega
 refine ⟨U.filter (fun j=>k j=i),b+18000+3701*(i-225)+3700,3700,
  Finset.filter_subset _ U,c.le,by omega,by omega,le_rfl,Or.inr (by omega),?_⟩
 intro j hj
 obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
 have low:b<=T j+J j:=(zrQ a ok q p de hj).1
 unfold k at e
 split at e<;>omega
end
section
include a ok q p in
theorem uBi9 (de:δ<=2) {j:K} (hj:j∈U) (red:(S j).natDegree+cut<=r.natDegree)
 {Z₀ width:ℕ} (hw:width<=3700) (tr:T j+J j<=Z₀/\Z₀<=T j+J j+width)
 (plan:Bool):
 FiH (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
  (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
  (if plan then uxd D ℓ t u g cut width+Z₀+8*cut-(7251860+2*wlM D)
   else uxd D ℓ t u g cut width) Z₀:=by
 obtain ⟨A,R₀,hm,_,h₀,k₀,e₀,p₀⟩:=q j hj
 obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
 let c:=r.natDegree-(S j).natDegree
 have b:=(a.base j hj).2.1
 have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
  rw[natDegree_mul (a.base j hj).1 a.tn]
  unfold c
  omega
 refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ plan,p₁ plan,?_,tr.1⟩
 have l:=u6j a ok hw
 have redc:cut<=c:=by unfold c;omega
 clear*-tr hm h₀ h₁ e l redc de
 unfold zce at hm
 unfold zhO at l
 have pos:7251860+2*wlM D<=uxd D ℓ t u g cut width+Z₀:=by clear*-l;omega
 cases plan<;>norm_num<;>omega
include a ok q p in
theorem uD1q (de:δ<=2) (many:59000000000<=U.card):
 ∃ (V V₀:Finset K) (Z₀ width:ℕ),V⊆U/\73000000<=V.card/\
  U.card<=V.card+1200000/\V₀⊆V/\140<=V₀.card/\
  7317780+wlM D+79<=Z₀+wxq D ℓ r t u g/\Z₀<=12000000/\
  width<=3700/\(width<=80\/7317780+wlM D+18000<=Z₀+wxq D ℓ r t u g)/\
  ∀j∈V,(j∈V₀->T j+J j<=Z₀)/\Z₀<=T j+J j+width/\T j+J j<=12000000:=by
 let b:=u4P D ℓ r t u g
 let k (j:K):=if T j+J j<b+18000 then (T j+J j-b)/80 else 225+(T j+J j-b-18000)/3701
 have n:7093000<=b:=(u6j a ok (le_refl 3700)).2.2.2
 have ex (j:K) (hj:j∈U):k j∈Finset.range 808:=by
  have ht:=zrQ a ok q p de hj
  rw[Finset.mem_range]
  unfold k
  split<;>omega
 let bucket (i:ℕ):=U.filter (fun j=>k j=i)
 let big:=(Finset.range 808).filter fun i=>140<=(bucket i).card
 have hit:big.Nonempty:=by
  by_contra no
  have h:∀i∈Finset.range 808,(U.filter (fun j=>k j=i)).card<=139:=by
   intro i hi
   by_contra! hh
   exact no ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
  have c:=Finset.sum_le_sum h
  rw[<-Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 808) (f:=k)
   (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
  omega
 obtain ⟨i,hi,hmin⟩:=Finset.exists_min_image big id hit
 obtain ⟨hi,c⟩:=Finset.mem_filter.mp hi
 have l:=Finset.mem_range.mp hi
 let V:=U.filter (fun j=>i<=k j)
 have low:U.card<=V.card+1200000:=by
  have h:∀m∈Finset.range i,(U.filter (fun j=>k j=m)).card<=139:=by
   intro m hm
   replace hm:=Finset.mem_range.mp hm
   by_contra! hm'
   exact hm.not_ge (hmin m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm'⟩))
  have inc:U\V⊆(Finset.range i).biUnion bucket:=by
   intro j hj
   obtain ⟨ju,jv⟩:=Finset.mem_sdiff.mp hj
   have lt:k j< i:=lt_of_not_ge (fun e=>jv (Finset.mem_filter.mpr ⟨ju,e⟩))
   exact Finset.mem_biUnion.mpr ⟨k j,Finset.mem_range.mpr lt,Finset.mem_filter.mpr ⟨ju,rfl⟩⟩
  have sum:=Finset.sum_le_sum h
  rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at sum
  have card:=(Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans sum)
  have:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
  omega
 have first:bucket i⊆V:=by
  intro j hj
  obtain ⟨ju,e⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨ju,e.ge⟩
 have bu:b<=9132604:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  exact le_trans (zrQ a ok q p de hj).1 (zrQ a ok q p de hj).2
 have floor:7317780+wlM D<=b+wxq D ℓ r t u g:=by unfold b u4P;clear * -;omega
 by_cases early:i<225
 ·refine ⟨V,bucket i,b+80*i+79,80,Finset.filter_subset _ _,by omega,low,first,c,
   by omega,by omega,by decide,Or.inl le_rfl,?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  obtain ⟨s,h⟩:=zrQ a ok q p de hj
  unfold k at e
  refine ⟨?_,by split at e<;>omega,h.trans (by decide)⟩
  intro hj'
  have eq:=(Finset.mem_filter.mp hj').2
  unfold k at eq
  split at eq<;>omega
 refine ⟨V,bucket i,b+18000+3701*(i-225)+3700,3700,Finset.filter_subset _ _,by omega,low,first,c,
  by omega,by omega,le_rfl,Or.inr (by omega),?_⟩
 intro j hj
 obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
 obtain ⟨s,h⟩:=zrQ a ok q p de hj
 unfold k at e
 refine ⟨?_,by split at e<;>omega,h.trans (by decide)⟩
 intro hj'
 have eq:=(Finset.mem_filter.mp hj').2
 unfold k at eq
 split at eq<;>omega
include a ok q p in
theorem upo (de:δ<=2) {j:K} (hj:j∈U) (red:(S j).natDegree+cut<=r.natDegree)
 (gain:5*1478981+8*(cut+bonus)+8*(S j).natDegree<=
  5*((uff D (P j) (S j*t) t).card+zce D ℓ t)+8*r.natDegree)
 {Z₀ width T':ℕ} (hw:width<=3700) (tr:T j+J j<=T'/\Z₀<=T j+J j+width)
 (plan:Bool):
 Vig (cut+bonus) (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
  (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
  (if plan then uxd D ℓ t u g cut width+Z₀+8*cut-(7251860+2*wlM D)
   else uxd D ℓ t u g cut width) T':=by
 obtain ⟨A,R₀,hm,hm73,h₀,k₀,e₀,p₀⟩:=q j hj
 obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
 let c:=r.natDegree-(S j).natDegree
 have b:=(a.base j hj).2.1
 have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
  rw[natDegree_mul (a.base j hj).1 a.tn]
  unfold c
  omega
 refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ plan,p₁ plan,?_,tr.1,?_⟩
 all_goals
  have l:=u6j a ok hw
  have redc:cut<=c:=by unfold c;omega
  have gap73:c+(S j).natDegree=r.natDegree:=by unfold c;omega
  clear*-tr hm h₀ h₁ e l redc de gain gap73 hm73
  unfold zce at hm gain
  unfold zhO at l
  have pos:7251860+2*wlM D<=uxd D ℓ t u g cut width+Z₀:=by clear*-l;omega
  cases plan<;>norm_num<;>omega
end
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
section
include N NL in
theorem uDGj {ℓ bonus:ℕ} (x:Pin f w g P Az) {B:K->K[X]} (ch:Chosen u g B)
 (U:Finset K) (sub:U⊆u.V) (many:59000000000<=U.card)
 (inj:Set.InjOn u.wes ↑U)
 (A E':K->K[X]) (divs:∀y∈U,u.u6P y (A y) (E' y*v.t))
 (M G:K[X])
 (ct:ChartNative47 (x.d u.z u.hz.mem).D)
 (s:ubh (x.d u.z u.hz.mem).D)
 (k:∀i,(x.d u.z u.hz.mem).D.k i<=3)
 (a:udI (x.d u.z u.hz.mem).D U A E' (p.r u.z) v.t M G
  (uez.excess v u.z) (zce (x.d u.z u.hz.mem).D ℓ v.t))
 (clean:∀y∈U,IsCoprime (E' y) (x.d u.z u.hz.mem).D.ResY)
 (cut:ℕ) (red:∀y∈U,(E' y).natDegree+cut<=(p.r u.z).natDegree)
 (gain:let D:=(x.d u.z u.hz.mem).D
  ∀y∈U,5*1478981+8*(cut+bonus)+8*(E' y).natDegree<=
   5*((uff D (A y) (E' y*v.t) v.t).card+zce D ℓ v.t)+8*(p.r u.z).natDegree)
 (ok:wwI s (p.r u.z) v.t M (uez.excess v u.z) cut ℓ bonus):
 let D:=(x.d u.z u.hz.mem).D
 ∃ V:Finset RatK,V⊆U.image u.wes/\73000000<=V.card/\U.card<=V.card+1200000/\
  ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
 intro D
 have eq (y:K) (hy:y∈U):φ (A y)=φ (E' y*v.t)*u.wes y:=
  (u.u93 (sub hy) (divs y hy)).1
 have dy (y:K) (hy:y∈U):E(u.wes y) D.f0=E(u.wes y) D.f1*d.d1 (u.wes y):=
  u.zTt N x (sub hy)
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=uAuy NL N a ct s k clean u.wes eq dy
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=Fnh NL N a ok.roof ct ne u.wes eq dy
 obtain ⟨W,W₀,Z₀,width,sw,nw,almost,ss,small,tr,zmax,hw,band,pay⟩:=uD1q a ok f top de many
 have m:(W.image u.wes).card=W.card:=Finset.card_image_of_injOn (inj.mono (show (↑W:Set K)⊆↑U from sw))
 have b:=ok.funds.blo
 obtain ⟨e₀,e₁,dl,_⟩:=u6j a ok hw
 have tax:=jJu a ok tr hw band de c₀ c₁
 have time:7251860+2*wlM D+(zhO D ℓ v.t M G+width)<=Z₀+237000:=by
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have tm:=And.intro ok.capMass ok.time
  dsimp only[D]
  clear*-tm tr e₀ gd hw band
  unfold zhO
  unfold wxq at tr band
  omega
 have n₀:140<=(W₀.image u.wes).card:=by
  rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑U from ss.trans sw))]
  exact small
 let bill71 (y:K):=max Z₀ (T y+J y)
 have d₀:=fun (y:K) (hy:y∈W)=>upo a ok f top de (sw hy) (red y (sw hy)) (gain y (sw hy)) hw
  (show T y+J y<=bill71 y/\Z₀<=T y+J y+width from ⟨le_max_right _ _,(pay y hy).2.1⟩)
 have smallBill71 (y:K) (hy:y∈W) (hy':y∈W₀):bill71 y=Z₀:=max_eq_left ((pay y hy).1 hy')
 have topBill71 (y:K) (hy:y∈W):bill71 y<=12000000:=max_le zmax (pay y hy).2.2
 obtain ⟨V,sv,nv,result⟩:=u.uDhh N NL (cut:=cut) x ch W (sw.trans sub)
  (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) W₀ ss n₀ A (fun j=>E' j*v.t) (fun y hy=>divs y (sw hy))
  (fun y hy=>by
   have small:=red y (sw hy)
   have prod:=natDegree_mul_le (p:=E' y) (q:=v.t)
   clear * - small prod;omega)
  δ (by clear * - de;omega) h' f' view (b.trans (le_trans (show 10400<=1048575 by decide) (Nat.le_add_right _ _))) (F false) (F true) (R false) (R true)
  (wlM D) (uxd D ℓ v.t M G cut width) Z₀ (zhO D ℓ v.t M G+width)
  ok.funds e₀ ((Nat.le_add_right _ (6*cut)).trans_eq e₁.symm) dl time zmax (by
   have gd:=natDegree_le_of_dvd a.gt a.tn
   have tm:=And.intro ok.capMass ok.time
   try dsimp only[D]
   clear*-gd tm tr e₀ de
   unfold wxq at tr
   omega) tax
  (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [Bool.false_eq_true,ite_false] using d₀ y hy false⟩)
  (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [ite_true] using d₀ y hy true⟩)
 have sz:73000000<=V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,by omega,result⟩
end
section
end
end LinearJet.Pencil.Reduced.Equiv
section
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
section
def point (i:I):L:=ι (BinaryIRSProfile.domain i)
def qCk (D:ubN) (A B:L[X]):=
 Finset.univ.filter (fun i:I=>A.eval (point i)=ι (D.y i)*B.eval (point i))
def zzJ (D:ubN) (T:K[X]) (A B:L[X]) (ℓ:ℕ:=D.n0):Prop:=
 1476740<=(qCk D A B \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D T
theorem zbV:Function.Injective point:=fun _ _ h=>
 BinaryIRSProfile.domain.injective ((ι).injective h)
theorem shrink {ℓ:ℕ} {p q A B c T:K[X]} (D:ubN)
 (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
 (many:1476740<=(uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D T):
 zzJ D T (A.map ι) (B.map ι) ℓ:=by
 have sub:uff D p (q*T) T⊆qCk D (A.map ι) (B.map ι):=by
  intro i hi
  obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
  have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[eval_mul];exact mul_ne_zero (usH unit i) tn
  rw[qb,eval_mul] at n
  rw[pa,qb,eval_mul,eval_mul,<-mul_assoc,mul_comm (D.y i),mul_assoc] at a
  apply Finset.mem_filter.mpr
  refine ⟨m,?_⟩
  rw[point,eval_map_apply,eval_map_apply,<-map_mul]
  exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
 unfold zzJ
 refine le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card ?_) _) _)
 intro i hi
 exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
end
section
include N NL in
theorem promote {h f A g:BiPoly K} {y:RatK} {p q:K[X]}
 (qn:q≠0) (eq:φ p=φ q*y)
 (dy:E(y) f=E(y) h*d.d1 y)
 (ok:E(y) g≠0/\E(y) A=(E(y) g)^2*(E(y) h)^3*d.d2 y):
 let r:=ψ (μ p)/ψ (μ q)
 r=liftRat K L y/\
 V(r) (g.map μ)≠0/\
 V(r) (f.map μ)=V(r) (h.map μ)*dL.d1 r/\
 V(r) (A.map μ)=(V(r) (g.map μ))^2*(V(r) (h.map μ))^3*dL.d2 r:=by
 intro r
 have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr qn
 have e:r=liftRat K L y:=by
  unfold r
  rw[<-unS,<-unS,<-map_div₀,eq,mul_div_cancel_left₀ _ n]
 obtain ⟨e₁,e₂⟩:=uAA6 N NL y
 rw[e,<-urU,<-urU,<-urU,<-urU,<-e₁,<-e₂,ok.2,dy]
 simp only[map_mul,map_pow]
 exact ⟨trivial,(_root_.map_ne_zero _).mpr ok.1,trivial,trivial⟩
end
end ugi
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
open ugi
section
theorem one44 {ℓ:ℕ} {U:Finset K} {M:K[X]}
 (pr:ugW D U u.numer p.r (p.r u.z) v.t M
  (uez.excess v u.z) (2241+D.n0+ucL D v.t))
 (strong:∀y∈U,1476740<=(uff D (u.numer y) (p.r y*v.t) v.t \
  (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D v.t)
 (sub:U⊆u.V) {y:K} (hy:y∈U) (limit:ℕ)
 (cut:limit<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree):
 ∃A B:K[X],IsCoprime A B/\B≠0/\φ A=φ B*u.wes y/\
  A.natDegree<=1048575+uez.excess v u.z+B.natDegree/\
  B.natDegree+limit<=(p.r u.z).natDegree+v.t.natDegree/\
  zzJ D v.t (A.map ι) (B.map ι) ℓ/\
  ∃c:K[X],IsCoprime (p.r u.z) c/\u.numer y=c*A/\p.r y*v.t=c*B:=by
 obtain ⟨A,B,c,pa,qb,cp⟩:=uc3.uAAk (u.numer y) (u.denom y) (u.dn (sub hy))
 have n:=u.dn (sub hy)
 rw[qb] at n
 have r:=pr.base y hy
 have k:IsCoprime (p.r u.z) c:=
  (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
 obtain ⟨eq,bn,ad⟩:=u.u93 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
 refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (strong y hy),c,k,pa,qb⟩
 have b:=u.u2I (sub hy)
 rw[qb,natDegree_mul (left_ne_zero_of_mul n) bn] at b
 let h:=EuclideanDomain.gcd (p.r y) (u.numer y)
 have ha:h∣c*A:=by rw[<-pa];exact EuclideanDomain.gcd_dvd_right _ _
 have hb:h∣c*B:=by rw[<-qb,denom];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
 have hc:h∣c:=by
  obtain ⟨a,b,eq⟩:=cp
  have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
  rwa [show a*(c*A)+b*(c*B)=c*(a*A+b*B) by ring,eq,mul_one] at k
 have lim:=cut.trans (natDegree_le_of_dvd hc (left_ne_zero_of_mul n))
 omega
end
end LinearJet.Pencil.Reduced.Equiv
section
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
def target (D:ubN):L->L:=Function.extend point (fun i=>ι (D.y i)) (fun _=>0)
theorem zhK (D:ubN) (i:I):target D (point i)=ι (D.y i):=zbV.extend_apply _ _ _
end ugi
end
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxPushSignal51
section UnitBlockDarbouxVertFiber51
section
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Jet51
variable {h f A B g p:L[X][X]}
section
theorem uDA8 (a b c u v z:L[X]) (p:u^2=(a*c).derivative)
 (q:v^2=(a*b).derivative) (r:z^2=(b*c).derivative) (n:u^2+v*z≠0):
 ∃t:L[X],t≠0/\∃m l:L[X][X],C t=quartic a b c*m+dXBi (quartic a b c)*l:=by
 have e (x y s:L[X]) (a:s^2=(x*y).derivative):
  (C s:L[X][X])^2=C x*C y.derivative-C x.derivative*C y:=by
  rw[<-map_pow,a,derivative_mul,map_add,map_mul,map_mul,CharTwo.sub_eq_add,add_comm]
 have p':=e a c u p
 have q':=e a b v q
 have r':=e b c z r
 let T:L[X][X]:=C u^2-C v^2*X^2
 refine ⟨(u^2+v*z)*(u^2-v*z),mul_ne_zero n (by rw[CharTwo.sub_eq_add];exact n),
  C b.derivative*C v^2-C a.derivative*T,C a*T-C b*C v^2,?_⟩
 rw[quartic_dx,map_mul,map_add,map_sub,map_pow,map_mul]
 rw[show (C u^2+C v*C z)*(C u^2-C v*C z)=
  (C u^2)^2-(C v:L[X][X])^2*C z^2 by ring]
 unfold T quartic
 rw[p',q',r']
 ring
end
section
theorem uDBB (a b c:L[X]):
 hasseDeriv 2 (quartic a b c)=C b:=by
 rw[quartic,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,map_add,map_add,
  hasseDeriv_monomial,hasseDeriv_monomial,hasseDeriv_C _ _ (by decide),
  CharTwo.natCast_eq_mod (Nat.choose 4 2),show Nat.choose 4 2%2=0 by decide,
  Nat.cast_zero,zero_mul,monomial_zero_right,zero_add,add_zero,show Nat.choose 2 2=1 by decide,Nat.cast_one,one_mul]
 rfl
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
section
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
section
def spots:Finset L:=Finset.univ.image point
theorem zok {W:Finset L} (inc:spots⊆W) (a:Option L->ℝ)
 (an:a none=0) (off:∀x,(¬∃i,point i=x)->a (some x)=0):
 ∑x∈places W,a x=∑i,a (some (point i)):=by
 rw[places,Finset.sum_insert (by simp),an,zero_add,Finset.sum_image (show Function.Injective (some:L->Option L) from fun _ _ h=>Option.some.inj h).injOn]
 have e:∑x∈spots,a (some x)=∑x∈W,a (some x):=by
  apply Finset.sum_subset inc
  intro x _ no
  apply off
  rintro ⟨i,rfl⟩
  exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
 rw[<-e,spots,Finset.sum_image zbV.injOn]
end
section
def badge (D:ubN) (i:I):ℕ:=if 2<=D.k i then 1 else 0
def marks (D:ubN):L->ℕ:=Function.extend point (badge D) (fun _=>0)
def wo8 (D:ubN) (T:K[X]) (i:I):ℕ:=
 if 2<=D.k i\/D.k i=1/\T.eval (BinaryIRSProfile.domain i)≠0 then 1 else 0
def wfg (D:ubN) (T:K[X]):L->ℕ:=
 Function.extend point (wo8 D T) (fun _=>0)
theorem u0n (D:ubN) (T:K[X]) (i:I):
 wfg D T (point i)=wo8 D T i:=zbV.extend_apply _ _ _
theorem u7v (D:ubN) (T:K[X]) {x:L} (no:¬∃i,point i=x):
 wfg D T x=0:=Function.extend_apply' _ _ _ no
theorem wnw (D:ubN) (i:I):marks D (point i)=badge D i:=zbV.extend_apply _ _ _
theorem wu1 (D:ubN) {x:L} (no:¬∃i,point i=x):marks D x=0:=
 Function.extend_apply' _ _ _ no
end
section
def token (D:ubN):Option L->ℕ
 | none=>0
 | some x=>marks D x
theorem zGq (D:ubN) (x:Option L):token D x<=1:=by
 cases x with
 | none=>exact Nat.zero_le _
 | some x=>
  rw[token]
  by_cases c:∃i,point i=x
  ·obtain ⟨i,rfl⟩:=c
   rw[wnw,badge]
   split<;> omega
  rw[wu1 D c];omega
end
end ugi
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
open ugi
section
end
end LinearJet.Pencil.Reduced.Equiv
section
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
section
variable {s:ubh D}
theorem det44 (t:Twin s):t.p^2+t.q*t.r≠0:=by
 rw[t.ck]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s) (pow_ne_zero _ (udS _)))
  (pow_ne_zero _ (udS _))) t.cn
theorem VxF (t:Twin s):
 ∃v:K[X],v≠0/\∃m l:BiPoly K,C v=D.f1*m+dXBi D.f1*l:=by
 rw[u7q]
 exact uDA8 _ _ _ _ _ _ t.p2 t.q2 t.r2 (det44 t)
theorem xWj (t:Twin s):∃b:K[X],b≠0/\hasseDeriv 2 D.f1=C b:=by
 refine ⟨D.gj 1,?_,by rw[u7q,uDBB]⟩
 intro z
 apply pow_ne_zero 2 t.qn
 rw[t.q2,z,mul_zero,derivative_zero]
theorem xNd (t:Twin s) (ct:ChartNative47 D)
 {V:Finset RatK} {A a:BiPoly K} {e:ℕ}
 (j:Recovered d D.f1 D.f0 A a 1300 V) (bd:A.natDegree<=e):
 resultant (D.f1.map μ) (A.map μ) 4 e≠0:=by
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have hd:(D.f1.map μ).natDegree=4:=ct.hc
 have fd:(D.f0.map μ).natDegree<=5:=ct.fc
 have rn:resultant (D.f0.map μ) (D.f1.map μ) 5 4≠0:=ct.rn
 rw[natDegree_map_eq_of_injective mi] at hd fd
 rw[resultant_map_map,_root_.map_ne_zero_iff μ mi] at rn ⊢
 exact jDR j.jet j.rel (VxF t) (xWj t) hd fd rn bd
end
section
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
section
structure Survey (D:ubN) (T:K[X]) (ix b:ℕ) (dL:Hasse (FractionRing L[X]))
 (a A:BiPoly L) where
 labels:Finset K
 n:70000000<=labels.card
 P:(↥labels)->L[X]
 Q:(↥labels)->L[X]
 tier:Vert (1048575+ix) (cost D) a A
 frame:Push.Frame (1048575+ix) tier.G (4*(1048575+ix)+cost D) tier.J tier.e
  a (D.f1.map μ) A P Q
 qd:∀i,(Q i).natDegree<=b+T.natDegree
 eq:∀i,let y:=ψ (P i)/ψ (Q i)
  V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y/\
  V(y) A=(V(y) a)^2*(V(y) (D.f1.map μ))^3*dL.d2 y
 hits:∀i,zzJ D T (P i) (Q i)
 clean:∀i,zI4 (D.f1.map μ) a (μ T) (Q i)
 tn:T≠0
 ct:ChartNative47 D
 cap:∀i,D.k i<=3
end
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
section
def W:Finset L:=spots ∪ (μ (D.gj 2)).roots.toFinset ∪ (μ T).roots.toFinset ∪ (a.coeff 0).roots.toFinset ∪
 Finset.univ.biUnion (fun i=>(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset)
theorem inc:spots⊆t.W:=by intro x h;simp[W,h]
theorem uCSC:(μ (D.gj 2)).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ig:(a.coeff 0).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ih (i:↥t.labels):(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset⊆t.W:=by
 intro x h
 exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
include NL in
theorem raw (x:Option L) (i:↥t.labels):
 X^(3*we4 W₀ H₀ 4 h₀ t.P t.Q x i+2*wrp W₀ t.tier.G a x)∣
 X^(2*tord (μ T) x)*Push.form (chart W₀ t.tier.J A x) t.tier.e
  (up W₀ t.P t.Q x i) (dn t.Q x i):=by
 have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
 have r:=t.frame.sheet.qrH NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
  t.tier.low t.frame.hc t.tier.ge t.frame.fn x i
 rw[t.frame.FN5] at r
 exact r
end
section
theorem xbf {ι':Type} [Fintype ι'] (k:ι'->ℕ)
 (n:Fintype.card ι'=2097152):
 let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
 let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
 ∑i:ι',(↑(if 2<=k i then (1:ℕ) else 0):ℝ)=2097152-a-b:=by
 intro a b
 have e (i:ι'):(↑(if 2<=k i then (1:ℕ) else 0):ℝ)=(1:ℝ)-(if k i=0 then (1:ℝ) else 0)-
  (if k i=1 then (1:ℝ) else 0):=by
  split_ifs<;> norm_num<;> omega
 simp_rw[e]
 rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,<-Finset.sum_filter,<-Finset.sum_filter]
 simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
 change (↑(2097152:ℕ):ℝ)*1-a*1-b*1=_
 rw[show (↑(2097152:ℕ):ℝ)=2097152 by norm_num]
 ring
theorem zoP:(∑x∈places t.W,(token D x:ℝ))=2097152-(D.n0:ℝ)-D.n1:=by
 rw[zok t.inc _ (by rw[token,Nat.cast_zero]) (fun x n=>by simp[token,wu1 D n])]
 simp_rw[token,wnw]
 unfold n0 n1
 exact xbf D.k BinaryIRSProfile.card_index
theorem qjX:(∑x∈places t.W,(wrp W₀ t.tier.G a x:ℝ))=(t.tier.G:ℝ):=
 t.frame.qjX t.W t.ig
theorem xOh:(∑x∈places t.W,∑i,(we4 W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))=wz8 H₀ 4 t.Q:=
 t.frame.zjW.qzH t.W t.ih
theorem zGH:(∑x∈places t.W,(wsH W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ))<=
 (t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ):=
 t.frame.zGH t.W
theorem xTH:(∑i,((t.Q i).natDegree:ℝ))<=
 (Fintype.card (↥t.labels):ℝ)*((b:ℝ)+T.natDegree):=by
 have e:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t.qd i
 rw[Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
 exact_mod_cast e
end
end Survey
end
end ugi
end
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucn ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem qJW (hd:h.natDegree<=4) (fd:f.natDegree<=5)
 (x:L) (qn:Q.eval x≠0) (hy:h.map (evalRingHom x)=0)
 (eq:V(φ P/φ Q) f=V(φ P/φ Q) h*d.d1 (φ P/φ Q)):
 (f.map (evalRingHom x)).eval (P.eval x/Q.eval x)=0:=by
 have hn:Q≠0:=by intro z;rw[z,eval_zero] at qn;contradiction
 have fqn:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
 have ye:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ fqn
 have r:form f 5 P Q*Q+form h 4 P Q*hasseDeriv 1 Q*P=
  form h 4 P Q*Q*hasseDeriv 1 P:=by
  apply IsFractionRing.injective L[X] E
  have der:=congrArg d.d1 ye
  rw[d.m1,N.map1,N.map1] at der
  simp only[map_add,map_mul,wsG h 4 hd hn ye,wsG f 5 fd hn ye,eq]
  linear_combination (φ Q^5*V(φ P/φ Q) h)*der-(φ Q^4*V(φ P/φ Q) h*φ (hasseDeriv 1 Q))*ye
 have hn':evalRingHom x (form h 4 P Q)=0:=by
  rw[form_map,hy];simp[form]
 have d₀:=congrArg (evalRingHom x) r
 rw[map_add,map_mul,map_mul,map_mul,map_mul,map_mul,hn',zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at d₀
 rw[form_map,wlv _ _ _ _ (show evalRingHom x Q≠0 from qn)
  (natDegree_map_le.trans fd)] at d₀
 exact (mul_eq_zero.mp ((mul_eq_zero.mp d₀).resolve_right qn)).resolve_left (pow_ne_zero _ qn)
omit [CharP L 2] in
theorem VXS (x:L) (p:BiPoly L):
 (p.map (shifted x)).map (evalRingHom 0)=p.map (evalRingHom x):=by
 apply Polynomial.ext
 intro i
 simp only[coeff_map,coe_evalRingHom]
 exact (show (taylor x (p.coeff i)).eval 0=_ by rw[<-coeff_zero_eq_eval_zero,taylor_coeff_zero])
theorem triple (x α:L) (p:BiPoly L) (a:OrdinaryOrder (shiftBi x α p) 3):
 (X-C α)^3∣p.map (evalRingHom x):=by
 have e:taylor α (p.map (evalRingHom x))=(shiftBi x α p).map (evalRingHom 0):=by
  rw[shiftBi,wxs,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C,
   VXS,taylor_apply,add_comm]
 rw[<-uqU,e]
 apply X_pow_dvd_iff.mpr
 intro i hi
 rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero]
 exact a 0 i (by omega)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end UnitBlockDarbouxVertFiber51
section UnitBlockDarbouxVertEarth51
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
attribute [local irreducible] uhK
open Twin.Cool.Link.Root
theorem uCbZ (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D t) (jet:wsq D t) (ct:ucD.ChartNative47 D)
 (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D t (X-C (BinaryIRSProfile.domain i))))
 {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
 (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2):
 12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+10*D.n3+(off s).card+
  5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=zBq f fc tp jet ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=zoA r cp
 have q:=zoA t (zbe tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (peaks D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (wrN f)
 let o:=off s \ peaks D
 have nco:loc o∣loc (ugY D):=
  LinearJet.Pencil.zjd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.1⟩)
 have no:loc o∣f.E:=by
  refine dvd_trans ?_ (u1a.zsp f)
  rw[<-pow_one (loc o)]
  apply umV
  intro i hi
  rw[pow_one]
  exact loc_factor i _ (Finset.mem_sdiff.mp hi).1
 have np:IsCoprime (loc (peaks D)) (loc o):=by
  apply u1a.xh3
  intro i hi
  unfold loc
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e=>(Finset.mem_sdiff.mp hi).2
   ((BinaryIRSProfile.domain.injective e).symm ▸ hj))
 have p':=cp.of_isCoprime_of_dvd_right nco
 have q':=(zbe tp).of_isCoprime_of_dvd_right nco
 have r4:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc o):=
  (p'.pow_left.mul_left (p'.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q'.pow_left.mul_left (q'.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q'.of_isCoprime_of_dvd_left at').pow_left)
 have div2:=(r4.mul_left np.pow_left).mul_dvd div (dvd_mul_of_dvd_left no _)
 have fee:=natDegree_le_of_dvd div2 (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (udS A))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ (udS _))) (udS _),loc_deg,
  natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (udS _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (udS A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg] at fee
 have pe:(peaks D).card=D.n3:=by unfold peaks n3;congr 1
 rw[pe,ae] at fee
 have many:(off s).card<=o.card+(peaks D).card:=Finset.card_le_card_sdiff_add_card
 rw[pe] at many
 unfold h at fee
 omega
theorem uA95 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D t) (jet:wsq D t) (ct:ucD.ChartNative47 D)
 (nodes:∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->Nonempty (wlA D t (X-C (BinaryIRSProfile.domain i))))
 {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
 (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
 (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
 12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*uhK D ix+10*D.n3+(off s).card+
  5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=uCbZ f fc tp jet ct nodes rn un ur rt cp d
 have b:=uBE1 f H M
 omega
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucn ucD ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
theorem uBV1 (p q:BiPoly L) (hp:OrdinaryOrder q 5)
 (hu:OrdinaryOrder (corrected p q) 7):OrdinaryOrder p 3:=by
 intro i j ij
 have e:=hu (i+1) j (by omega)
 rw[corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
 rcases j with _|k
 ·simpa only [coeff_X_mul_zero,coeff_zero,add_zero] using e
 rw[coeff_X_mul,hp _ _ (by omega),add_zero] at e
 exact e
theorem xGF (x:L) (p q:BiPoly L) (r:ℕ) (u:BiPoly L)
 (eq:p.map (shifted x)=C (X^(r+1))*u)
 (odd:∀j:ℕ,p.coeff (2*j+1)=0)
 (d:∀j:ℕ,q.coeff (2*j+1)=(p.coeff (2*j)).derivative):
 (q.map (evalRingHom x)).derivative=(if r=0 then u.map (evalRingHom 0) else 0):=by
 apply Polynomial.ext
 intro j
 rw[coeff_derivative,coeff_map]
 rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
 ·rw[<-two_mul] at e
  subst j
  rw[d,coe_evalRingHom,Nat.cast_mul,Nat.cast_two,
   CharTwo.two_eq_zero (R:=L),zero_mul,zero_add,mul_one]
  have h:=congrArg (fun z:BiPoly L=>z.coeff (2*k)) eq
  simp only[coeff_map,coeff_C_mul] at h
  change taylor x (p.coeff (2*k))=_ at h
  rw[<-taylor_coeff_zero,taylor_derivative,h,coeff_derivative]
  simp only[zero_add,Nat.cast_zero,mul_one]
  split
  ·rename_i r0
   rw[r0,pow_one,coeff_X_mul,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]
  rename_i ne
  rw[coeff_zero]
  exact X_pow_dvd_iff.mp (dvd_mul_right (X^(r+1)) (u.coeff (2*k))) 1 (by omega)
 ·subst j
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,CharTwo.two_eq_zero,
   zero_mul,zero_add,show (1:L)+1=0 from CharTwo.add_self_eq_zero _,mul_zero]
  split
  ·have h:=congrArg (fun z:BiPoly L=>z.coeff (2*k+1)) eq
   simp only[coeff_map,coeff_C_mul,odd,map_zero] at h
   have t:u.coeff (2*k+1)=0:=(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ X_ne_zero)
   rw[coeff_map,t,map_zero]
  rw[coeff_zero]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
include NL in
theorem geometry (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 (j:I) (kj:2<=D.k j) {r:ℕ} {u:BiPoly L}
 (hfac:chart W₀ H₀ h₀ (some (point j))=C (X^(r+1))*u):
 ∃f₀:L[X],f₀≠0/\f₀.natDegree<=5/\(X-C (ι (D.y j)))^3∣f₀/\
  (r=0->f₀.derivative=u.map (evalRingHom 0))/\(r≠0->f₀.derivative=0)/\
  ∃y:↥t.labels->L,∀i,
   (up W₀ t.P t.Q (some (point j)) i).eval 0=y i*(dn t.Q (some (point j)) i).eval 0/\
   (dn t.Q (some (point j)) i).eval 0≠0/\f₀.eval (y i)=0:=by
 let f:=D.f0.map μ
 let x:=point j
 let α:=ι (D.y j)
 have hp:(h₀).map (shifted x)=C (X^(r+1))*u:=hfac
 have hy:(h₀).map (evalRingHom x)=0:=by
  rw[<-VXS,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
   zero_pow (Nat.succ_ne_zero r),C_0,zero_mul]
 have flat (p:BiPoly L):residue (shiftBi x 0 p)=p.map (evalRingHom x):=by
  rw[shiftBi,wxs,C_0,C_0,zero_add,comp_X]
  exact VXS x p
 have e:f.map (evalRingHom x)≠0:=by
  have m:=t.ct.prim x
  rw[flat,flat] at m
  exact m.resolve_right (not_not.mpr hy)
 have b:OrdinaryOrder (shiftBi x α f) 3:=by
  by_cases k:D.k j=2
  ·exact (t.ct.two j k).2.1
  have l:=t.cap j
  have z:=t.ct.three j (by omega)
  exact uBV1 _ _ z.1 z.2.2
 have l:=xGF x h₀ f r u hp (fun z=>(ug1.native D z).2.2)
  (fun z=>(ug1.native D z).1)
 refine ⟨_,e,natDegree_map_le.trans t.ct.fc,triple x α f b,
  fun y=>by rw[l,if_pos y],fun y=>by rw[l,if_neg y],?_⟩
 have tc:(μ T).eval x≠0:=by
  change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
  rw[eval_map_apply]
  exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
 have nh:((h₀).coeff 4).eval x=0:=by
  have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
  simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
 refine ⟨fun i=>(t.P i).eval x/(t.Q i).eval x,fun i=>?_⟩
 have qn:(t.Q i).eval x≠0:=by
  obtain ⟨R,br,_,_,cp⟩:=t.clean i
  have rn:R.eval x≠0:=(zbo cp x).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
  have bz:(R*μ T).eval x≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
  obtain ⟨m,hm⟩:=br
  rw[hm,eval_mul] at bz
  exact left_ne_zero_of_mul bz
 have z (P:L[X]):eval 0 (uni 0 P (some x))=P.eval x:=by
  change eval 0 (taylor x P)=_
  rw[<-coeff_zero_eq_eval_zero,taylor_coeff_zero]
 refine ⟨(z (t.P i)).trans ?_,(z _).symm ▸ qn,qJW NL t.ct.hc.le t.ct.fc x qn hy (t.eq i).1⟩
 change (t.P i).eval x=_*eval 0 (uni 0 (t.Q i) (some x))
 rw[z,div_mul_cancel₀ _ qn]
end Survey
noncomputable section
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
theorem VIW:
 let p:=wage t.P t.Q (target D) (wfg D T)
 (∑x∈places t.W,∑i,∑j,wos W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)<=
 3*wz8 H₀ 4 t.Q+2*(Fintype.card (↥t.labels):ℝ)*t.tier.G+
  2*wvr t.W p+(Fintype.card (↥t.labels):ℝ)*(2097152-(D.n0:ℝ)-D.n1)+zAi W₀ t.Q:=by
 intro p
 have e:=t.frame.VIW t.W t.ig t.ih p (token D)
 rwa [t.zoP] at e
end Survey
end
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
section
def zMM (j:I):K[X]→+* L[X]:=(shifted (point j)).comp μ
theorem uxO (j:I) (m:ℕ) (u:K[X]):
 X^m∣zMM j u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[uqU,<-Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem u5q (j:I):
 chart W₀ H₀ h₀ (some (point j))=
  C (zMM j (D.gj 2))*X^4+C (zMM j (D.gj 1))*X^2+C (zMM j (D.gj 0)):=by
 rw[Push.chart,ugW.h0]
 simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,zMM,
  RingHom.comp_apply]
theorem uAm0 (j:I):
 (Push.chart W₀ H₀ h₀ (some (point j))).eval (C (ι (D.y j)))=
 zMM j (D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0):=by
 have e:zMM j (C (D.y j))=C (ι (D.y j)):=by
  change taylor _ ((C (D.y j)).map ι)=_
  rw[map_C,taylor_C]
 rw[u5q]
 simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X,_root_.map_add,_root_.map_mul,_root_.map_pow,e]
theorem VNj (j:I) {d:ℕ} {u:BiPoly L}
 (fac:Push.chart W₀ H₀ h₀ (some (point j))=C (X^d)*u):
 ∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k:=by
 intro k
 rw[<-uxO]
 have div(k:ℕ):X^d∣(Push.chart W₀ H₀ h₀ (some (point j))).coeff k:=by
  rw[fac,coeff_C_mul];exact dvd_mul_right _ _
 have c:=div (2*k.val)
 rw[u5q] at c
 fin_cases k<;>simpa [coeff_C_mul,coeff_X_pow,coeff_C] using c
theorem uBPS (j:I) (kj:2<=D.k j):
 X∣zMM j (D.gj 1)/\X∣(Push.chart W₀ H₀ h₀ (some (point j))).eval (C (ι (D.y j))):=by
 rw[uAm0,<-pow_one (X:L[X]),uxO,uxO]
 exact ⟨(pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans
  (ujA.ul2 (D:=D) j),
  (pow_dvd_pow _ (by omega:1<=2*D.k j-1)).trans (recv47 D j)⟩
theorem uBPU (j:I):
 (X^2∣zMM j (D.gj 1)/\X^4∣(Push.chart W₀ H₀ h₀ (some (point j))).eval
  (C (ι (D.y j))))↔utl D j:=by
 rw[uAm0,uxO,uxO]
 rfl
theorem xTB (j:I) (kj:2<=D.k j) (i:↥t.labels):
 wage t.P t.Q (target D) (wfg D T) (some (point j)) i=
 if (t.P i).eval (point j)=ι (D.y j)*(t.Q i).eval (point j) then 1 else 0:=by
 rw[wage,zhK,u0n,wo8,if_pos (Or.inl kj)]
end
section
include NL in
theorem uAZz (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 (j:I) (kj:2<=D.k j):
 let x:=some (point j)
 Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
  (up W₀ t.P t.Q x) (dn t.Q x)
  (we4 W₀ H₀ 4 h₀ t.P t.Q x)
  (wage t.P t.Q (target D) (wfg D T) x) (ι (D.y j)) (wrp W₀ t.tier.G a x):=by
 intro x
 apply t.frame.uApn _ _ _ t.tier.low (t.xTB j kj)
 intro i
 have b:=t.raw NL x i
 have tp:tord (μ T) x=0:=by
  apply rootMultiplicity_eq_zero
  change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
  rw[eval_map_apply]
  exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
 rw[tp,mul_zero,pow_zero,one_mul] at b
 exact b
include NL in
theorem uBAm (clear:∀j:I,2<=D.k j->T.eval (BinaryIRSProfile.domain j)≠0)
 (j:I) (kj:2<=D.k j) {d:ℕ} {u:BiPoly L}
 (fac:Push.chart W₀ H₀ h₀ (some (point j))=C (X^d)*u) (lo:0< d):
 let x:=some (point j)
 Nonempty (Paint (up W₀ t.P t.Q x) (dn t.Q x)
  (wage t.P t.Q (target D) (wfg D T) x) u (ι (D.y j)) d):=by
 intro x
 obtain ⟨r,er⟩:=Nat.exists_eq_succ_of_ne_zero lo.ne'
 subst d
 obtain ⟨f₀,fn,fd,fc,fr,fl,y,yp⟩:=t.geometry NL clear j kj fac
 refine ⟨⟨y,f₀,fn,fd,fc,(fun c=>fr (by omega)),(fun c=>fl (by omega)),yp,?_⟩⟩
 intro i
 simpa only [x,up,dn,uni,taylor_eval,zero_add] using t.xTB j kj i
end
end Survey
end ugi
end
end ubr
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
noncomputable section
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
end Survey
end
end ugi
end
end ubr
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
end Survey
section
variable {ix c:ℕ}
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
section
theorem xlw (ct:ChartNative47 D)
 (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ none)
 (i:Fin 3) (z:D.gj i≠0):
 (D.gj i).natDegree+2*i.val*(1048575+ix)+c<=4*(1048575+ix)+cost D:=by
 have n:(h₀).coeff (2*i.val)≠0:=by
  rw[coeff_map,ukh]
  exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr z
 have l:=(uAaE ct ix).2.2.1 (2*i.val) n
 change ((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀<=H₀ at l
 have hc:=((C_dvd_iff_dvd_coeff _ _).mp div) (2*i.val)
 rw[wry] at hc
 let d:ℕ:=H₀-2*i.val*W₀
 have a:((h₀).coeff (2*i.val)).natDegree<=d:=Nat.le_sub_of_add_le l
 have v:c<=rootMultiplicity 0 (uni d ((h₀).coeff (2*i.val)) none):=by
  rw[le_rootMultiplicity_iff (wjY n d none),C_0,sub_zero];exact hc
 rw[uni,uuo _ _ n a] at v
 have r:((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀+c<=H₀:=by unfold d at a v;omega
 rwa [coeff_map,ukh,coe_mapRingHom,natDegree_map] at r
theorem zIO (ct:ChartNative47 D)
 (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ none)
 (i:Fin 3):
 (D.gj i).natDegree+2*i.val*(1048575+ix)+c<=4*(1048575+ix)+cost D:=by
 by_cases n:D.gj i=0
 ·have d:=xlw ct div 2 D.ucc
  rw[n,natDegree_zero]
  fin_cases i<;>norm_num at d ⊢<;> omega
 exact xlw ct div i n
end
section
open ube ugW
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
theorem zmH (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
 (i:Fin 3):(X-C x)^c∣μ (D.gj i):=by
 have b:=(C_dvd_iff_dvd_coeff _ _).mp div (2*i.val)
 rw[wry,uni,coeff_map,ukh] at b
 exact (uqU _ _ _).mp b
theorem qCQ {x:L} {p q:K[X]} (a:zmap x p=0) (h:p∣q):zmap x q=0:=by
 obtain ⟨r,rfl⟩:=h
 rw[map_mul,a,zero_mul]
theorem xkO (ct:ChartNative47 D) (tp:uh7 D T)
 (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
 (z:zmap x T=0):c<=ordK(x,T):=by
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
 have tn:μ T≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr tp.tn
 have pos:0< ordK(x,T):=(rootMultiplicity_pos tn).mpr z
 by_contra! h
 have l:(X-C x)^2∣μ (D.gj 0):=(pow_dvd_pow _ (by omega:2<=c)).trans (zmH x div 0)
 have nz:zmap x (D.gj 0).derivative≠0:=by
  refine Fgc ct x ?_ ?_ (dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans l)) ?_ ?_
   (qCQ z m1) (qCQ z ((dvd_pow_self _ (by decide:3≠0)).trans m2))
  ·rw[ea,map_mul,map_pow,z];simp
  ·rw[eb,map_mul,map_pow,z];simp
  ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,z];simp
  ·rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,z];simp
 apply nz
 change eval x ((D.gj 0).derivative.map ι)=0
 rw[<-derivative_map]
 obtain ⟨v,k⟩:=l
 change (D.gj 0).map ι=_ at k
 rw[k,derivative_mul,uc9,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self]
 simp
theorem xow {r U:K[X]} (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
 (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
 (z:zmap x r=0):c<=ordK(x,U):=by
 obtain ⟨V,eq,cp⟩:=aux
 have n:μ (D.gj 2)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr D.ucc
 have e:=(le_rootMultiplicity_iff n).mpr (zmH x div 2)
 have vn:(μ V).eval x≠0:=((zcop _ _).mp cp x).resolve_left (not_not.mpr z)
 rw[eq,map_mul] at n e
 rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero vn,add_zero] at e
end
end
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxVertEarth51
end
