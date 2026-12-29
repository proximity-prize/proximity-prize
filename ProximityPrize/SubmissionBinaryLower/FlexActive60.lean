import ProximityPrize.SubmissionBinaryLower.FourthCuts62
import ProximityPrize.SubmissionBinaryLower.ExcRows73
import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
set_option Elab.async false
set_option linter.all false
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
private theorem uCDz {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace udl.Exc73
open ub7.ulB
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
open ueF
private theorem ufr:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1))=469616:=by
 decide +kernel
private theorem uf7:
 (∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=12070166766:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=>196)):ℤ) -
  Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=>196) (fun _=>2))<=
  n*(939232*((T:ℤ)+1)+12070166766*H):=by
 have single:
  (∑ i:Fin 196,(((ugH 2200 25000 T H i.val).card:ℤ)-(ugN 2200 25000 T H 2 i.val).card))<=
   939232*((T:ℤ)+1)+12070166766*H:=by
  have hsum:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
   939232*((T:ℤ)+1)+12070166766*H:=by
   have hsplit:(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H))=
    (2*((T:ℤ)+1))*(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)) +
    (H:ℤ)*(∑ i∈Finset.range 196,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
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
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem u7J {x y u v W R C cheap paid tests er ec:ℕ} {ct dt cost discount miss:ℤ}
 (h1:u<=2*x) (h2:2*y<=v) (h3:2*(cheap:ℤ)<=ct) (h4:(paid:ℤ)+discount<=dt)
 (h5:2*(tests:ℤ)<=cost)
 (h6:(er:ℤ)-ec<=miss)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+miss+dt)+ct+cost-2*discount<(u:ℤ)):
 W+C+er+(tests+(cheap+paid))+y< x+R+ec:=by omega
theorem wwL (q H e β:ℕ):
 2*(Fintype.card (Rows e (β*2200) (260000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=wt5 e (β*2200) (260000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
 (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o d)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=weZ f U L t.natDegree B+11000*e
 let R:=↥(regular f);
  (∑ i,Fintype.card (Seeds (ucC f U i) 2200 q T)) +
   (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 196 13537 (T+2200*H))) +
   Fintype.card (ud2 (Fin (uhu f).card) 2200 25000 T H (fun _=>196))+
   Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 13537 (T+2200*H) 7700 9761) +
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2199 q (T-H) 13532) <
  Fintype.card (TotalSlots wY W 2200 q T 13537) +
   (∑ i,Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H))) +
   Fintype.card (ud7 (Fin (uhu f).card) 2200 25000 T H (fun _=>196) (fun _=>2)):=by
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=weZ f U L t.natDegree B+11000*e
 have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ rfl (part f kcap) pass
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hRegLo:392*1804152<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have part73:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73;omega
 have hd:1048575*13537<=W/\1048575*13532<=W-f.WF/\f.WF<=W:=by
  unfold W weZ ufJ A48
  omega
 obtain ⟨hsr,hcr,hWle⟩:=hd
 have hrt:q*13537<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*13532<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
  uc6 q T H (ucC f U i) (f.k i)=
   (Fintype.card (Seeds (ucC f U i) 2200 q T):ℤ) -
    Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
  have hd:ucC f U i<=9138:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(2200+2*ucC f U i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(2199+2*(ucC f U i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f U i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f U i) 2200 q T hr1
  have b:=udb (ucC f U i-f.k i) 2199 q (T-H) hr2
  unfold uc6
  zify [hT] at a b
  linarith only[a,b]
 have hlow:=(uki wY W 2200 q T 13537 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 2199 q (T-H) 13532 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f U r.val=4765:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have hTestsSum:
  (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 196 13537 (T+2200*H)))=
   (regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):=by
  exact uCDz 4765 2200 196 13537 (T+2200*H) (by decide)
   (by decide) _ (fun r:R=>ucC f U r.val) hRcard hRdepth
 dsimp only
 rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
 have hlin:(linearDimension wY (W-f.WF) 2199 q (T-H) 13532 2:ℤ) +
  2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
   ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
   ((uhu f).card:ℤ)*(939232*((T:ℤ)+1)+12070166766*H)+slot q H (count f.k 0) U.card t.natDegree)+wee q o d+
    uky q H e β-2*ula q H U.card t.natDegree β <
  (linearDimension wY W 2200 q T 13537 1:ℤ):=by
  rw[un7 f U u1 T H kcap]
  change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+_+_+_-_ <
   (linearDimension 1048575 W 2200 q T 13537 1:ℤ)
  rw[hse,hce]
  unfold uhF ueB at hpos
  dsimp only[T,H,W,exceptional,uhu,weZ] at hpos ⊢
  push_cast at hpos ⊢
  linarith only[hpos]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 have hcast:(((regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):ℕ):ℤ)=
  ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1):=by
  push_cast;ring
 rw[<-hcast] at hlin
 exact u7J hlow hhigh cheap rule (wwL q H e β) (tail_debt (uhu f).card T H hT) hlin
end udl.Exc73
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
namespace udl.Exc73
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
 (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o d)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:7000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)+392*((uhu f).card:ℤ)<=390000000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=24405000000)
 (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 2200 22337 wY (weo f U L t.natDegree B)
  (260000000*q+2200*mixed q f.F) 15738 gain):uj2 u₀ u₁ q S P Az:=by
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=weZ f U L t.natDegree B
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
 have room:T+2200*H+H< Fintype.card K:=by
  rw[BF64.card_ext3]
  unfold T H
  omega
 have hsize:T+2200*H+(13537+4*2200)*H< S.card:=by unfold T H;omega
 have joint (z:K) (hz:z∈S):U⊆Az z:=by
  intro i hi
  apply (agree z hz i).mpr
  rw[<-udz]
  exact p.force i hi z hz
 have edge:wY*(13537+4*2200)<=W+2200*(f.WF-(wY-1)):=by
  have hRegLo:392*1804152<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have part73:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73;omega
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
 have max73:(W+11000*e)/(wY-1)<=25000:=by
  change W+2200*(f.WF-1048574)<=_ at eff
  rw[show wY=1048575 by rfl]
  omega
 obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXF
  (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7700)
  (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
  (Subtype.val:R->I) (fun _=>196) (regular f) 196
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
  have:T+2200*H<=260092400*q:=by dsimp only[T,H];omega
  exact (zcap j a).trans this
 have hWmax:ubm Q wY<=24500000000:=by
  change W+2200*(f.WF-1048574)<=_ at eff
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
 have hWint:(W:ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*((uhu f).card:ℤ)+6262*L+
  2200*((three f).card:ℤ)+10384*U.card+8800*t.natDegree+B:=by
  unfold W weZ ufJ A48
  omega
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000:=by
  intro z hz
  have hsite (i:I) (hi:i∈Az z):
   (9138:ℤ)+2200*ucU.charge (f.k i) +
    (if i∈three f then (2200:ℤ) else 0)+(if i∈U then (10384:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0)<=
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
 (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*293000+B+8800*t.natDegree/\B<=120000000)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.Count.ue2 lite d) e β (uhu f).card)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:100000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)+392*((uhu f).card:ℤ)<=390000000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=24405000000)
 (mid:weo f U L t.natDegree B+13008*(count f.k 0+count f.k 1+count f.k 3)<=25160000000+13008*13000)
 (cap:weo f U L t.natDegree B+15776*(count f.k 0+count f.k 1+count f.k 3)<=25430000000+15776*13000)
 (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<=d/\d<=10400/\
  ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=373553/\
   g.Passage A f.F BinaryIRSProfile.domain P t (ub7.Count.ufI lite) gain)):
 FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o (ub7.Count.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 2200 22337 wY (weo f U L t.natDegree B)
  (260000000*q+2200*mixed q f.F) 15738 gain):
  uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.Count.ue2 lite d) e β bl rule bnd73 small E cheap ready pass
   Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.Count.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI lite) 22337 q (ub7.uAQl.height (d+1)))<=wee q 1 (ub7.Count.ue2 lite d):=by
  simp only[wee,Nat.cast_one,mul_one]
  exact ub7.uAQl.u1q lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:23400000000<=weo f U L t.natDegree B:=by
  have part73:=part f kcap
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.uAQl.u7L (ub7.Count.ufI lite) (by cases lite<;>decide) g wY _ 22337 15738 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end udl.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
end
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
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv.Exc73
section
private theorem uow:
 affineMoments 1048575 1860 12150 1861=
  ![1732591,2148412840,0,0x800e21a6abb84,0x2b9ed04e7a367f2d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem FFU:
 affineMoments 1048575 1860 12150 12149=
  ![20873415,136220317120,0,0x1fb75ad3fdfa1ec,0x3f26281b1a7ef7dd4d,0,0,0]:=by
 apply udB 1048575 1860 12150 1861 5144 0 1860 0 1861 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
 affineMoments 1048575 1860 12150 12150=
  ![20875275,136242914260,0,0x1fb8b3a1fac7272,0x3f2a26d19361dbc48b,0,0,0]:=by
 rw[show (12150:ℕ)=12149+1 by decide,momentsNext,FFU]
 decide +kernel
private theorem uoy:
 moments 1048575 1860 12150=
  (20875275,136242914260,0x1fb8b3a1fac7272,0x3f2a26d19361dbc48b):=by
 rw[uj1,uox];rfl
private theorem uot:
 affineMoments 1048575 1859 12145 1860=
  ![1730730,2144951380,0,0x7fd950579f582,0x2b86d44254d7d8a5,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem FFA:
 affineMoments 1048575 1859 12145 12144=
  ![20853828,136035324598,0,0x1fac5411bee2d5a,0x3f0988009dfc9a6e2f,0,0,0]:=by
 apply udB 1048575 1859 12145 1860 5142 0 1859 0 1860 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
 affineMoments 1048575 1859 12145 12145=
  ![20855687,136057900294,0,0x1fadac8bf7b58e7,0x3f0d8552fc755c5edf,0,0,0]:=by
 rw[show (12145:ℕ)=12144+1 by decide,momentsNext,FFA]
 decide +kernel
private theorem uov:
 moments 1048575 1859 12145=
  (20855687,136057900294,0x1fadac8bf7b58e7,0x3f0d8552fc755c5edf):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*12149<=W) (r:q*12149<=T+1):
 (linearDimension 1048575 W 1860 q T 12149 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
   (((T:ℤ)+1)*0x1fb8b3a1fac7272-q*0x3f2a26d19361dbc48b):=by
 have ss:=ulF 1048575 W 1860 q T 12149 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*12144<=W-WF) (r:q*12144<=T-H+1):
 (linearDimension 1048575 (W-WF) 1859 q (T-H) 12144 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
   (((T:ℤ)-H+1)*0x1fadac8bf7b58e7-q*0x3f0d8552fc755c5edf):=by
 have cs:=ulF 1048575 (W-WF) 1859 q (T-H) 12144 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
theorem ulu:
 rankKerD 0 1860=0/\localMoment 0 1860=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ult:
 rankKerD 0 1859=0/\localMoment 0 1859=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulx:
 rankKerD 4072 1860=24881811918/\localMoment 4072 1860=84250754381197:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulw:
 rankKerD 4071 1859=24857656814/\localMoment 4071 1859=84143011667275:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulv:
 rankKerD 4070 1859=24844245635/\localMoment 4070 1859=84081389938975:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulz:
 rankKerD 4426 1860=29866719381/\localMoment 4426 1860=0x624487407c33:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uly:
 rankKerD 4424 1859=29824169840/\localMoment 4424 1859=0x6214e89a9179:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul1:
 rankKerD 4772 1860=35189586668/\localMoment 4772 1860=0x7b0bdad448f1:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul0:
 rankKerD 4769 1859=35125913525/\localMoment 4769 1859=0x7abf9e09ebd7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
noncomputable def uhu {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476740
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 8144*A48+708*(regular f).card+708*(uhu f).card+5580*L+1400*(three f).card+11378*(U).card-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4072)
 else if f.k i=2 then 4426
 else 4772
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 354 else if i∈uhu f then 354 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 1860:ℤ)*(T+1)-q*localMoment m 1860 -
  ((rankKerD (m-k) 1859:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1859)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0 +
 (n₁:ℤ)*uc6 q T H 4072 1 +
 (nₑ:ℤ)*uc6 q T H 4426 2 +
 (nᵣ:ℤ)*uc6 q T H 4426 2 +
 (n₃:ℤ)*uc6 q T H 4772 3 +
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 4072 1)
theorem un7 {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 (∑ i:I,uc6 q T H (ucC f U i) (f.k i))=
  uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  uc6 q T H (ucC f U i) (f.k i)=
  (if i∈s0 then uc6 q T H 0 0 else 0) +
  (if i∈s1 then uc6 q T H 4072 1 else 0) +
  (if i∈s2e then uc6 q T H 4426 2 else 0) +
  (if i∈s2r then uc6 q T H 4426 2 else 0) +
  (if i∈s3 then uc6 q T H 4772 3 else 0) +
  (if i∈U then uc6 q T H 0 1-uc6 q T H 4072 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<=Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
 :
 ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6862 (9761) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
  ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
   (if i∈regular f then (708:ℤ) else 0) +
   (if i∈uhu f then (708:ℤ) else 0) +
   (if i∈three f then (1400:ℤ) else 0) +
   (if i∈Az then (8144:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
   (if i∈U then (11378:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,uhu,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,uhu,ucC,ub7.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=>hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,uhu,hj]<;>split_ifs<;>simp
 have hsum:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
  708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+1400*((three f).card:ℤ)+8144*(Az.card:ℤ) +
  5580*((Az.filter fun i=>f.k i=0).card:ℤ)+11378*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold ufJ A48 at *
 omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=19589/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q)/\
  ubm Q wY<=24500000000/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4072:ℤ)*((Az z).card-(A48:ℤ))<=437000000)
def wtv (q:ℕ):CapWitness:=
 ⟨true,1668,10181809139,154,85,428080,17145777813,(if q=1 then 27325489800 else 46079185999),0,0⟩
open ucb
theorem qaU {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
 (paid:uj2 u₀ u₁ q S P Az):
 FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 4072 19589 (260092400*q) 24500000000 437000000
   (wtv q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48<=ubx.A:=by decide
    omega)
 refine ⟨E,1,fun _=>S \ E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*23546953*((T:ℤ)+15584*H+1)+
 (dt:ℤ)*57490164*((T:ℤ)+1860*H+1)+
 ((dt:ℤ)*930^2+(M:ℤ)*(10691^2-930^2))*((T:ℤ)+21449*H+1)
def wee (q o d:ℕ):ℤ:=
 (q:ℤ)*(0x5f4c34a53635514*o+0x7517f0ce6145d0*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
  (((T:ℤ)+1)*0x1fb8b3a1fac7272-q*0x3f2a26d19361dbc48b)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
  (((T:ℤ)-H+1)*0x1fadac8bf7b58e7-q*0x3f0d8552fc755c5edf)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1) +
  nₑ*(1567512*((T:ℤ)+1)+20614769389*H)+slot q H n₀ M dt)-wee q o d
end
section
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem u1k (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 {β:ℕ} (bl:β<=1) (tight:β=0->p.tight=true):
 (Fintype.card (p.Charge 1860 12149 (260000000*q+1860*mixed q f.F) 6862 9761):ℤ)+
  (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)*(260000000*q+1860*mixed q f.F+1)
  <=slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have le:p.E.natDegree<=t.natDegree:=by omega
 have cap:(Fintype.card (ub7.Fixed.upc p.tight 1860 12149 t.natDegree p.E.natDegree):ℤ)+
  (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)<=57490164*t.natDegree:=by
  rcases (show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.Vd1 _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.zmn 1860 12149 t.natDegree) by rfl,
    ub7.Fixed.uAr3H]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.Vd1 _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)<=260000000*q+1860*mixed q f.F+1 by positivity)
 unfold ub7.wfu.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,zGW,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=930^2*((260000000:ℤ)*q+21449*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6862*(6862+1)/2:ℕ)=23546953 by decide,show (1860/2:ℕ)=930 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def weZ (U:Finset I) (L dt B:ℕ):=ufJ f U L+7440*dt+B
noncomputable def weo (U:Finset I) (L dt B:ℕ):=weZ f U L dt B+1860*(f.WF-1048574)
end
end
open ub7.u3ZH
section
def uky (q H e β:ℕ):ℤ:=
 (147593790+3459600*(β:ℤ))*e*(260000000*q+1860*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1180524*dt+3163056*M)*(260000000*q+1860*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+9300*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
  + 2*ula q H M dt β-uky q H e β
def ugR (t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 31871367476016+118866745*n₃+7915078255*o+607835086*d <
 100000000*t+133911500*n₀+128611622*n₁+524087515*L+208910870*M+139072641*dt+93922*B+3650301*E+
  (if β=0 then 165690299*e+11321572*dt+30334637*M else 149096615*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
 (hp:0<q) (hl:5*q<=H) (hi:H<=42*q)
 (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
 (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
 0 < uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β=
  ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
  ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ)-5*q:=by omega
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
 (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
 (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
 (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
 0 < uhF 1 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
  ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
theorem u7A
 (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
 (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
 (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
 0 < uhF 1 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
  ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
end
section
theorem u7D
 (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
 (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
 (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
 0 < uhF 2 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
  ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
theorem u7C
 (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
 (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
 (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β nₑ):
 0 < uhF 2 (8144*A48-1+708*(nᵣ:ℤ)+708*nₑ+5580*L+1400*n₃+11378*M+7440*dt+B)
  ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>omega
end
section
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
def wiG (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
 (Fintype.card (p.Charge 1860 12149 (260000000*q+1860*mixed q f.F) 6862 9761):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β<=
  slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F)
 (nₑ:ℕ) (cnt:nₑ=(uhu f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nₑ):
 0< uhF q ((ufJ f U L+7440*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
  (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+7440*dt+B:ℕ):ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*nₑ+5580*L+
  1400*(count f.k 3:ℤ)+11378*U.card+7440*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end uiv.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
section UnitInfLedger51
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
open ueX.udl (ugR)
open ucu (nativeExceptional)
def ukC (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β
def Fit (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ueX.udl.Exc73.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β (nativeExceptional D)
def xVV (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ukC D t gain o d i β\/Fit D t gain o d i β
theorem xVV.mono77 {D:ubN} {t:K[X]} {B C o d i β:ℕ}
 (h:xVV D t B o d i β) (le:B<=C):xVV D t C o d i β:=by
 rcases h with ord|exc
 ·left
  unfold ukC ugR at ord ⊢
  exact lt_of_lt_of_le ord (by gcongr)
 ·right
  unfold Fit ueX.udl.Exc73.ugR at exc ⊢
  exact lt_of_lt_of_le exc (by gcongr)
open uby (denominator)
def cold77 (D:ubN) (t:K[X]) (b du i l c ℓ:ℕ):Prop:=
 Cold77 (cost D) D.n0 D.n1 D.n3 b du t.natDegree i (uhK D i) (ucL D t)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (nativeExceptional D)
def coldStart77 (D:ubN) (t:K[X]) (b du i l c ℓ:ℕ):Prop:=
 ColdStart77 (cost D) D.n0 D.n1 D.n3 b du t.natDegree i (uhK D i) (ucL D t)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (nativeExceptional D)
def coldCarry77 (D:ubN) (t:K[X]) (b du i l c ℓ:ℕ):Prop:=
 ColdCarry77 (cost D) D.n0 D.n1 D.n3 b du t.natDegree i (uhK D i) (ucL D t)
  (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (nativeExceptional D)
def coldX77 (D:ubN) (t:K[X]) (b S:ℕ):Prop:=
 108580833*D.n3+591587276*b+6318163*(denominator (D.gj 2)).natDegree+30126268988790 <
 100000000*cost D+131371655*D.n0+122883814*D.n1+63957965*t.natDegree+
 213530466*ucL D t+5059389*nativeExceptional D+80785*S
theorem coldSmall77 {D:ubN} {t:K[X]} {b du i l c ℓ:ℕ}
 (sm:b<=36) (miss:¬Fit D t (6262*l) 0 0 i 0):cold77 D t b du i l c ℓ:=by
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 refine .inl ⟨by clear * - sm;omega,?_⟩
 unfold Fit ueX.udl.Exc73.ugR at miss
 norm_num at miss
 clear * - miss cut
 omega
theorem coldSame77 {D:ubN} {t:K[X]} {b du i l c ℓ:ℕ}
 (eq:c=b) (miss:¬Fit D t (6262*l) 0 0 i 1):cold77 D t b du i l c ℓ:=by
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 refine .inr (.inl ⟨by clear * - eq;omega,?_⟩)
 unfold Fit ueX.udl.Exc73.ugR at miss
 norm_num at miss
 clear * - miss cut
 omega
theorem coldBegin77 {D:ubN} {t:K[X]} {b du i l c ℓ:ℕ}
 (cc:c<=b) (miss:¬Fit D t (6262*l+(8880*b-7104*c)) 1 b i 0)
 (mx:¬coldX77 D t b (6262*l+(8880*b-7104*c))):coldStart77 D t b du i l c ℓ:=by
 constructor
 ·have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
  unfold Fit ueX.udl.Exc73.ugR at miss
  norm_num at miss
  clear * - miss cut cc
  omega
 ·unfold coldX77 at mx
  clear * - mx cc
  omega
theorem coldResume77 {D:ubN} {t:K[X]} {b du i l c ℓ l' c' ℓ':ℕ}
 (carry:coldCarry77 D t b du i l c ℓ) (cc:c'<=b)
 (miss:¬ukC D t (6262*l'+(10270*b-8494*c')) 4 b i 0) :
 cold77 D t b du i l' c' ℓ':=by
 refine Cold77.resume carry ?_
 have cut:cost D=D.W_F-5242874:=by clear * - D;unfold cost;rw[show wY=1048575 from rfl];omega
 unfold ukC ueX.udl.ugR at miss
 norm_num at miss
 clear * - miss cc cut
 omega
def qj7 (D:ubN) (t:K[X]) (db ix:ℕ):Prop:=
 797967*D.n0+878625*D.n3+224912921481<=712170*(D.W_F-5242874)+720783*D.n1+2554875*db+901350*t.natDegree+524160*ix+1748205*ucL D t+3868830*D.n0
def uAn0 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool) (loss gap:ℕ):Prop:=
 ¬ukC D t (6262*loss+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*gap)) 1 (ub7.Count.ue2 lite db) ix 0/\
 (¬Fit D t (6262*loss+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*gap)) 1 (ub7.Count.ue2 lite db) ix 0\/
  qj7 D t db ix/\¬ukC D t (6262*loss+((5*ub7.Count.ufI lite+1390)*db-(4*ub7.Count.ufI lite+1390)*gap)) 4 (ub7.Count.ue2 lite db) ix 0)
theorem ukC.uAnG {D:ubN} {t:K[X]} {B o d i β:ℕ}
 (h:ukC D t B o d i β) (tn:t≠0):
 31788654280121+120384304*D.n3<=
  100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+411614873*t.natDegree+
  176824320*i+81673*B:=by
 have jt:=ulf D tn
 unfold ukC ugR at h
 split_ifs at h<;>omega
structure zjB (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 marked:∀ B o d β:ℕ,ukC D t B o d ix β->
  B<=6262*D.n0+11630*db->
  392*(D.n0+D.n1+D.n3+nativeExceptional D)<=392*293000+B+8800*t.natDegree
 toll:8800*t.natDegree<=57100000\/
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree<=2200*(235920+2*D.n3)+238160000
 pass:31788654280121+120384304*D.n3+6788141128+(if lite then 668842062 else 562117906)*db+1+81673*(8800*t.natDegree)<=
  100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*57100000\/
  31788654280121+120384304*D.n3+6788141128+(if lite then 668842062 else 562117906)*db+1+81673*(8800*t.natDegree)+81673*(2200*(D.W_F-5242874+4*D.n0+2*D.n1))<=
  100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*(2200*(235920+2*D.n3)+238160000)
 joint73:2200*82300+8800*t.natDegree+6262*D.n0+11630*db+392*nativeExceptional D<=390000000
 cost73:6262*D.n0+11630*db<=120000000
 index73:ix<=10240
 degreeMax:db<=10400
 x77:ueX.Grade77.Shape.limits .cold ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) db t.natDegree (ucL D t) (denominator (D.gj 2)).natDegree
 counts73:D.n0+D.n1+D.n3<=112561/\nativeExceptional D<=300000
 eff:9138*1476740+392*2097152+2200*D.n3+10384*ucL D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.W_F-1048574)<=24405000000+1+392*(D.n0+D.n1+D.n3)
 mid:9138*1476740+392*2097152+2200*D.n3+10384*ucL D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.W_F-1048574)+13008*(D.n0+D.n1+D.n3)<=
  25160000000+1+392*(D.n0+D.n1+D.n3)+13008*13000
 blend:9138*1476740+392*2097152+2200*D.n3+10384*ucL D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.W_F-1048574)+15776*(D.n0+D.n1+D.n3)<=
  25430000000+1+392*(D.n0+D.n1+D.n3)+15776*13000
theorem zjB.reduce {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
 (h:zjB D t db i lite) (ps:ukC D t B o (ub7.Count.ue2 lite d) i β)
 (op:o<=4) (dd:d<=db):
 ∃C:ℕ,C<=B/\ukC D t C o (ub7.Count.ue2 lite d) i β/\
  (8800*t.natDegree+C<=57100000\/
   2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(235920+2*D.n3)+238160000):=by
 let allowance68:=max 57100000 ((2200*(235920+2*D.n3)+238160000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have ht:=h.toll
 by_cases ok:8800*t.natDegree+B<=allowance68
 ·exact ⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine ⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 unfold ukC ugR ub7.Count.ue2
 split_ifs at hp ⊢<;>omega
theorem zjB.refused {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
 (h:zjB D t db i lite) (ps:¬ukC D t B o (ub7.Count.ue2 lite d) i β)
 (op:o<=4) (dd:d<=db):
  (8800*t.natDegree+B<=57100000\/
   2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B<=2200*(235920+2*D.n3)+238160000):=by
 have hp:=h.pass
 unfold ukC ugR ub7.Count.ue2 at ps
 split_ifs at hp ps<;>omega
def uAYF (D:ubN) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (lite:Bool) (packet:ℕ->ℕ->Prop) (loss gap:ℕ):Prop:=
 (36<db/\qj7 D t db ix)/\gap<db/\ukC D t (6262*loss+((5*ub7.Count.ufI lite+1390)*db-(4*ub7.Count.ufI lite+1390)*gap)) 4 (ub7.Count.ue2 lite db) ix 0/\
 ∀l c:ℕ,l<=D.n0->c<=db->¬udI.Ledger.uij D cut t U ix (2241+l+ucL D t) c 501->
 ¬ukC D t (6262*l+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*c)) 4 (ub7.Count.ue2 lite db) ix 0->
 ∀c₀ l₀:ℕ,c₀<=c->¬ukC D t (6262*l₀+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*c₀)) 4 (ub7.Count.ue2 lite db) ix 0->
 packet c₀ ((5*(D.n0-l)+8*(c-c₀))/8)/\(ukC D t (6262*l+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*c)) 1 (ub7.Count.ue2 lite db) ix 0->1361000000+8416000*db+113525470*c<=113525470*db)
structure zo5 (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ->ℕ->Prop) (lite:Bool) (packet:ℕ->ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=31200
 small:100*db+150*t.natDegree<=1035408/\t.natDegree<=6000
 few:D.n0+t.natDegree<=12560
 active:∀ (loss gap:ℕ),loss<=D.n0->
  ¬udI.Ledger.uij D cut t U ix (2241+loss+ucL D t) gap 501->zjB D t db ix lite
 mode:lite=decide (db+D.n0<=32)
 offer:∀ (loss gap:ℕ),loss<=D.n0->eligible loss gap->
  ((¬ukC D t (6262*loss) 0 0 ix 0)/\db<=36\/
   (¬ukC D t (6262*loss) 0 0 ix 1)/\gap=db\/
   (36<=db/\uAn0 D t db ix lite loss gap))->
  cold77 D t db du ix loss gap (min D.n0 (loss+10))->
  udI.Ledger.uij D cut t U ix (2241+loss+ucL D t) gap 501\/
  (uAYF D t db ix cut U lite packet loss gap/\
   (coldStart77 D t db du ix loss gap (min D.n0 (loss+10))->
    coldCarry77 D t db du ix loss gap (min D.n0 (loss+10))))
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitInfLedger51
section UnitFlexActive60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem VBK (t n m v e b u z i a J:ℤ) (cold:t<=276900)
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
 (ex75:1000000*t+2460846*n+1230349*m-1146553*v-75293*τ<295894000000)
 (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295248000000)
 (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<301276355165)
 (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<298266541879)
 (zYN:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<441195186362)
 (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295393000000):
 e<=300000/\z<=6000/\(∀B:ℤ,0<=B->B<=6262*n+11630*b->
  31788654280121+120384304*v<=100000000*t+138298658*n+129266102*m+411614873*z+
   176824320*i+81673*B->392*(n+m+v+e)<=392*293000+B+8800*z)/\
 (8800*z<=57100000\/
  2200*(t+4*n+2*m)+8800*z<=2200*(235920+2*v)+238160000)/\
 (31788654280121+120384304*v+6788141128+(if b+n<=32 then 668842062 else 562117906)*b+1+81673*(8800*z)<=
  100000000*t+138298658*n+129266102*m+148440476*z+81673*57100000\/
 31788654280121+120384304*v+6788141128+(if b+n<=32 then 668842062 else 562117906)*b+1+81673*(8800*z)+81673*(2200*(t+4*n+2*m))<=
  100000000*t+138298658*n+129266102*m+148440476*z+81673*(2200*(235920+2*v)+238160000))/\
 9138*1476740+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
  2200*(4194300+t)<=24405000000/\
 9138*1476740+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
  2200*(4194300+t)+13008*(n+m+v)<=25160000000+13008*13000/\
 (820250000*n+5010000000000+2580250000*J<=
  331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
  7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2241+n+J)->
 9138*1476740+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
  2200*(4194300+t)+15776*(n+m+v)<=25430000000+15776*13000)/\
 2200*82300+8800*z+6262*n+11630*b+392*e<=390000000/\
 6262*n+11630*b<=120000000/\
 i<=10240/\
 b<=10400/\
 ueX.Grade77.Shape.limits .cold t n m v e b z J τ:=by
 have zt:z<=6000:=by linarith only[cold,pn,pv,hb,hu,hi,ha,jp,cap,de,mu74]
 refine ⟨?_,zt,?_,.inl (by clear * - zt;omega),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[cold,pn,pv,hz,hi,ha,big,de,ec,zYN]
 ·intro B bp capB hp
  linarith only[pn,pv,hu,hz,hi,ha,jp,cap,de,ec,ra,zYN,capB,hp]
 ·apply or_iff_not_imp_left.mpr
  intro neg
  by_cases side:b+n<=32
  ·rw[if_pos side] at neg ⊢
   linarith only[cold,pn,pv,hu,hi,ha,jp,cap,de,mu74,side,neg]
  rw[if_neg side] at neg ⊢
  linarith only[cold,pn,pv,hu,hz,hi,ha,jp,upz,cap,neg]
 ·linarith only[cold,pn,pv,hu,hz,hi,ha,jt,upz,cap]
 ·linarith only[pn,hu,hz,hi,ha,jt,big,cap,de,ex75,bonus]
 ·intro paid
  linarith only[pv,hu,hz,hi,ha,jt,big,cap,de,ex75,paid]
 ·linarith only[cold,pn,pv,hu,hz,hi,ha,jp,cap,de,ec,ra,zYN]
 ·linarith only[cold,pn,pv,hu,hz,hi,ha,jp,upz,cap]
 ·linarith only[cold,pn,pv,hb,hu,hz,ha,jp,cap,de,mu74]
 ·linarith only[cold,pn,pv,hu,hz,hi,ha,jp,upz,cap]
 ·norm_num [ueX.Grade77.Shape.limits,ueX.Grade77.Shape.liftZero,ueX.Grade77.Shape.liftOne,ueX.Grade77.Shape.lossZero,ueX.Grade77.Shape.base,ueX.Grade77.Shape.order,ueX.Grade77.Shape.reg,ueX.Grade77.Shape.peak,ueX.Grade77.Shape.bad,ueX.Grade77.Shape.tangent,ueX.Grade77.Shape.force,ueX.Grade77.Shape.travel,ueX.Grade77.Shape.post,ueX.Grade77.Shape.deficit,ueX.Grade77.Shape.graph,ueX.Grade77.Shape.cut]
  exact ⟨by linarith only[cold,pm,pv,hn,hu,hi,ha,jn,jt,upz,cap],
   by linarith only[cold,pv,hu,hz,hi,ha,jn,jt,cap,de,ec,ra,zYN],
   by linarith only[cold,pv,hu,hz,hi,ha,jp,big,cap,de,ec,ra,zYN],
   by linarith only[cold,pn,pv,hz,hi,ha,jp,big,de,ec,zYN],
   by linarith only[cold,pn,pv,hz,hi,ha,jp,big,de,ec,zYN]⟩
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
open ubr.LinearJet.Pencil.Reduced.uez ucD.uc3
private theorem uBTy (W e L l R O G d P Q R0 A B C x y z C0 E:ℕ)
 (mm:5242874<=W)
 (k:G+O+l=2097152)
 (a:A+4*e+5242874+L<=W) (b:B+2*e+3145724+L<=W) (c:C+1048574<=W)
 (m0:x<=W)
 (m1:y+2*(1048575+e)+A+4*(1048575+e)+1048575<=2*W+1)
 (m2:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L<=2*W+1)
 (pb:P<=max (A+x) (C+z))
 (qb:Q<=max (A+y) (B+z))
 (rb:R0<=max (B+x) (C+y))
 (h:d+2*G+4*O+C0+5*e+6*1048575<=2*W+1)
 (hr:R=0\/2*(d+2*G+4*O+C0)+2*R<=2*d+max (2*P) (Q+R0))
 (he:4*G+E<=2*A+2097152+max (B+2*R) (C+2*d)):
 E+2*C0+18*e+2*L+2097166<=7*(W-5242874)+8*l:=by
 have hp:A+P+8*e+L+10485750<=3*W+2:=by
  clear*-a c m0 m2 pb
  omega
 have hq:A+Q+10*e+L+12582900<=3*W+2:=by
  clear*-a b m1 m2 qb
  omega
 have hr0:A+R0+6*e+8388600<=3*W+2:=by
  clear*-a b c m0 m1 rb
  omega
 have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500<=6*W+4:=by
  clear*-hp hq hr0
  omega
 clear*-a b c h hr he k mm hu
 omega
private def zjL (D:ubN) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem uAej (D:ubN) (i j:Fin 3):
 (zjL D i j).natDegree<=max ((D.gj i).natDegree+(Mi D j).natDegree)
  ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem uAeh (s:ubh D) (i j:Fin 3) (z:K[X])
 (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*zjL D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=uk2 s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=uk2 s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold zjL
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem uDH0 (f:Twin s):
 s.R.natDegree=0\/2*((delta s).natDegree+2*(ueL s).card+4*(off s).card+f.C0.natDegree)+
  2*s.R.natDegree<=2*(delta s).natDegree+
   max (2*(zjL D 2 0).natDegree) ((zjL D 2 1).natDegree+(zjL D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((zjL D 2 0)^2+zjL D 2 1*zjL D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   uAeh s 2 0 _ f.p2,uAeh s 2 1 _ f.q2,uAeh s 1 0 _ f.r2]
  ring
 rw[f.ck] at id
 have m:=(congrArg natDegree id).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (uiH s) (pow_ne_zero 2 (udS (ueL s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (udS (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (udS _)),
  natDegree_mul (uiH s) (pow_ne_zero _ (udS _))] at m
 simp only[natDegree_pow,loc_deg] at m
 exact m
theorem uBE1 (f:Twin s) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
 (f.E.natDegree:ℤ)+2*f.C0.natDegree+18*ix+2*uhK D ix<=
  7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s)
   (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn
 have h:=uAi1 s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (uiH s)
  (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn,
  natDegree_mul (mul_ne_zero (uiH s) (pow_ne_zero _ (udS _)))
  (pow_ne_zero _ (udS _)),natDegree_mul (uiH s)
  (pow_ne_zero _ (udS _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h
 have ls:=loc_sum s
 rw[low_card] at ls
 let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree<=2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
  ((D.gj 0).natDegree+2*(delta s).natDegree):=by
  refine natDegree_mul_le.trans ?_
  rw[udu]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (OpSite s f.κ).natDegree<=_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (udS _)) f.en,natDegree_pow,loc_deg] at od
 have wh:=D.hWF_lo
 have ha:=H.1
 have hb:=H.2.1
 let L:=uhK D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L<=D.W_F:=by clear*-ha;unfold L uhK;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L<=D.W_F:=by clear*-hb;unfold L uhK;omega
 have ec:=(u07 H 0).1
 have h0:=uvy D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have v:=uBTy D.W_F ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (ueL s).card (delta s).natDegree
  (zjL D 2 0).natDegree (zjL D 2 1).natDegree (zjL D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree
  (by clear*-wh;omega) (by clear*-ls;omega) ea eb (by clear*-ec;omega) h0 M.1 M.2
  (uAej D 2 0) (uAej D 2 1) (uAej D 1 0) (by clear*-h;omega) (uDH0 f) (by clear*-od dj;omega)
 clear*-v
 unfold cost wY
 unfold L at v
 omega
end
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
open ucl
open ucu (nativeExceptional)
open ueX.udl (qal)
theorem uCSh (t n m v e b u z i a J τ c:ℤ)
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
theorem uks (cold:cost D<=276900) (unpaid:ui1 s) (tp:uh7 D t)
 (r U:K[X]) (i:ℕ) (jG:ucL D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
 (H:uj3 D i)
 (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
  5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
 D.n0+D.n1+D.n3<=112561/\
 3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=31200/\
 (100*r.natDegree+150*t.natDegree<=1035408/\t.natDegree<=6000)/\D.n0+t.natDegree<=12560/\
 (∀loss gap:ℕ,loss<=D.n0->
  ¬udI.Ledger.uij D r t U i (2241+loss+ucL D t) gap 501->
  zjB D t r.natDegree i (decide (r.natDegree+D.n0<=32))):=by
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
  clear * - paid;omega
 have ex75:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
  1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<295894000000:=by
  by_contra! paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
  clear * - paid en
  omega
 have en:=xT5 D
 rw[xbV] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap cold
 rw[show wY=1048575 from rfl] at high short lo cap cold
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear*-high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=318339000+1197*(D.n3:ℤ):=by clear*-short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
  5*(ucL D t:ℤ)<=7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear*-cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm⟩:=uCSh ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - mu74;omega) (by clear*-wd lo;omega) (by clear*-ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear*-mp lo;lia) bonus (by clear*-tail;omega)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,blend,joint73,cost73,index73,b77,x77⟩:=VBK ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (by clear*-cold lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear*-wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mu74;omega) (by clear*-mp lo;lia) ex75 bonus ra rb zYN (by clear*-tail;omega)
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
 refine ⟨?_,by clear*-lo tl;lia,by clear*-lo ps;split_ifs at ps ⊢<;>simp_all only [decide_eq_true_eq]<;>omega,
  by exact_mod_cast joint73,by exact_mod_cast cost73,by exact_mod_cast index73,by exact_mod_cast b77,x77,
  by clear*-ct ne73;omega,by clear*-lo eff;lia,
  by clear*-lo mid;lia,by clear*-lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.uAnG tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear*-lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexActive60
end
