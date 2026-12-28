import ProximityPrize.SubmissionBinaryLower.ColdBase73
import ProximityPrize.SubmissionBinaryLower.ExcRows73
set_option Elab.async false
set_option linter.all false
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
private theorem a7 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
open uht
namespace udl.Exc73
open ub7.ulB
variable {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
open ueF
private theorem ufr:(∑ i∈Finset.range 260,((2200:ℤ)+2*i+1))=639600:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 260,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=16590942030:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=> 260)):ℤ) -
   Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=> 260) (fun _=> 2))<=
   n*(1279200*((T:ℤ)+1)+16590942030*H):=by
 have single:
   (∑ i:Fin 260,(((ugH 2200 25000 T H i.val).card:ℤ)-(ugN 2200 25000 T H 2 i.val).card))<=
    1279200*((T:ℤ)+1)+16590942030*H:=by
  have ab:(∑ i∈Finset.range 260,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
    1279200*((T:ℤ)+1)+16590942030*H:=by
   have a9:(∑ i∈Finset.range 260,((2200:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 260,((2200:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 260,((2200:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[a9,ufr,uf7];ring
  rw[← ab,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=25000+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2200:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2200 25000 T H (fun _=> 260)):ℤ) =
   (n:ℤ)*(∑ i:Fin 260,((ugH 2200 25000 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2200 25000 T H (fun _=> 260) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 260,((ugN 2200 25000 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem a8 {x y u v W R C cheap paid tests er ec:ℕ} {ct dt cost discount miss:ℤ}
 (h1:u<=2*x) (h2:2*y<=v) (h3:2*(cheap:ℤ)<=ct) (h4:(paid:ℤ)+discount<=dt)
 (h5:2*(tests:ℤ)<=cost)
 (h6:(er:ℤ)-ec<=miss)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+miss+dt)+ct+cost-2*discount<(u:ℤ)):
 W+C+er+(tests+(cheap+paid))+y< x+R+ec:=by omega
theorem tester_cap (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (260000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=card_bound e (β*2200) (260000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem nv (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5611682)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β:ℕ) (bl:β<=1) (rule:Allowance f U S P t p β)
 (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*102047+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=graphBill q o d)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=workload f U L t.natDegree B+11000*e
 let R:=↥(regular f);
   (∑ i,Fintype.card (YMB (ucC f U i) 2200 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 196 13537 (T+2200*H))) +
    Fintype.card (ud2 (Fin (uhu f).card) 2200 25000 T H (fun _=>260))+
    Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 13537 (T+2200*H) 7700 9761) +
    Fintype.card (JR4 wY (W-wdeg wY f.F) 2199 q (T-H) 13532) <
   Fintype.card (JR4 wY W 2200 q T 13537) +
    (∑ i,Fintype.card (YMB (ucC f U i-f.k i) 2199 q (T-H))) +
    Fintype.card (ud7 (Fin (uhu f).card) 2200 25000 T H (fun _=>260) (fun _=>2)):=by
 let H:=mixed q f.F
 let T:=260000000*q
 let W:=workload f U L t.natDegree B+11000*e
 have ab:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ rfl (part f kcap) pass
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hRegLo:392*1995105<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have ai:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at ai;omega
 have hd:1048575*13537<=W/\1048575*13532<=W-f.WF/\f.WF<=W:=by
  unfold W workload ufJ A48
  omega
 obtain ⟨ao,ap,aq⟩:=hd
 have aC:q*13537<=T+1:=by rcases hq with rfl|rfl<;>decide
 have hrc:q*13532<=T-H+1:=by rcases hq with rfl|rfl<;>omega
 have hloc (i:I):
   uc6 q T H (ucC f U i) (f.k i) =
    (Fintype.card (YMB (ucC f U i) 2200 q T):ℤ) -
     Fintype.card (YMB (ucC f U i-f.k i) 2199 q (T-H)):=by
  have hd:ucC f U i<=9138:=by unfold ucC;split_ifs<;>omega
  have aB:q*(2200+2*ucC f U i)<=T+1:=by rcases hq with rfl|rfl<;>omega
  have aw:q*(2199+2*(ucC f U i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f U i) (f.k i)
   rcases hq with rfl|rfl<;>omega
  have a:=udb (ucC f U i) 2200 q T aB
  have b:=udb (ucC f U i-f.k i) 2199 q (T-H) aw
  unfold uc6
  zify [hT] at a b
  linarith only[a,b]
 have am:=(uki wY W 2200 q T 13537 (by decide) ao).1
 have al:=(uki wY (W-f.WF) 2199 q (T-H) 13532 (by decide) ap).2
 have aF:=un8 W q T ao aC
 have aD:=un5 W f.WF q T H aq hT ap hrc
 let R:= ↥(regular f)
 have aj:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f U r.val=4765:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have a9:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 196 13537 (T+2200*H))) =
    (regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):=by
  exact a7 4765 2200 196 13537 (T+2200*H) (by decide)
   (by decide) _ (fun r:R=> ucC f U r.val) aj hRdepth
 dsimp only
 rw[f.fw,a9,Fintype.card_sum,Fintype.card_sum]
 have hlin:(YQd wY (W-f.WF) 2199 q (T-H) 13532 2:ℤ) +
    2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
     ((uhu f).card:ℤ)*(1279200*((T:ℤ)+1)+16590942030*H)+slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d+
      uky q H e β-2*ula q H U.card t.natDegree β <
    (YQd wY W 2200 q T 13537 1:ℤ):=by
   rw[un7 f U u1 T H kcap]
   change (YQd 1048575 (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+_+_+_-_ <
    (YQd 1048575 W 2200 q T 13537 1:ℤ)
   rw[aF,aD]
   unfold uhF ueB at ab
   dsimp only[T,H,W,exceptional,uhu,workload] at ab ⊢
   push_cast at ab ⊢
   linarith only[ab]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 have ak:(((regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):ℕ):ℤ) =
    ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1):=by
   push_cast;ring
 rw[←ak] at hlin
 exact a8 am al cheap rule (tester_cap q H e β) (tail_debt (uhu f).card T H hT) hlin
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
open uht
namespace udl.Exc73
open ueF
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
variable {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem nk (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5611682)
  (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:Allowance f U S P t p β)
  (bnd73:e<=10000/\(uhu f).card<=397000)
  (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*102047+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=graphBill q o d)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,Jsy (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+520*((uhu f).card:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=390000000)
  (tr:t.natDegree<=5900) (eff:effective f U L t.natDegree B<=24405000000)
  (mov:ub7.kpb E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*mixed q f.F) 15738 gain):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=workload f U L t.natDegree B
  let R:=↥(regular f)
  have aj:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have ab:=nv f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have aC:T+2200*H+(13537+4*2200)*H< S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[←udz]
   exact p.force i hi z hz
  have edge:wY*(13537+4*2200)<=W+2200*(f.WF-(wY-1)):=by
   have hRegLo:392*1995105<=392*(regular f).card+392*(uhu f).card+B+8800*t.natDegree:=by have ak:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at ak;omega
   unfold W workload ufJ A48 wY
   omega
  obtain ⟨ex,he,cover⟩:=uex (uhu f)
  have kh (j:Fin (uhu f).card):f.k (ex j)=2:=(Finset.mem_filter.mp (he j)).2.1
  have bad (j:Fin (uhu f).card):ueK.exceptional f (ex j):=by
   by_contra ok
   exact (Finset.mem_filter.mp (he j)).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
  have xt (j:Fin (uhu f).card):
    ∃L:YN4 K,L≠0/\Bounds L 0 2 H/\
     (localized (BinaryIRSProfile.domain (ex j)) (linePow u₀ u₁ q (ex j)) f.fc).coeff 0=(Polynomial.X:YN4 K)^3*L:=by
   obtain ⟨L,ne,bd,eq⟩:=ukE f (show mixed q f.F<=H from le_rfl) (ex j) (bad j)
   rw[kh j] at bd eq
   exact ⟨L,ne,bd,eq⟩
  choose lg hn hb hx using xt
  have aB:t.natDegree< Fintype.card K:=by rw[BF64.card_ext3];omega
  have aw:(W+11000*e)/(wY-1)<=25000:=by
   change W+2200*(f.WF-1048574)<=_ at eff
   rw[show wY=1048575 by rfl]
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.K93
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7700)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
   (Subtype.val:R->I) (fun _=> 196) (regular f) 196 260
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   ex kh
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact .inl ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    have hm:i∈uhu f:=by by_contra hh;exact hi (by simp[ufg,hr,hh])
    obtain ⟨j,hj⟩:=cover i hm
    exact .inr ⟨j,hj,by simp[ufg,hr,hm]⟩)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) lg hx hn hb bad aw (by decide) U S P t p room
   aB aC (by unfold H;omega) (by decide) (by decide)
   (high f) (by intro i hi;have h:f.k i=2:=(Finset.mem_filter.mp hi).2;simp[ucC,resultantOrder,h]<;>split_ifs<;>decide) mov rfl rfl rfl edge ready ab
  clear ab edge rule ready pass
  have al:E.card<=2097152*(42*q):=by
   have aF:Fintype.card R<=2097152:=by
    rw[aj];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aF height)
  have ao: ∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q:=by
   intro j a
   have:T+2200*H<=260092400*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aq:ubm Q wY<=24500000000:=by
   change W+2200*(f.WF-1048574)<=_ at eff
   rw[show wY-1=1048574 by decide] at wt
   omega
  have am: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   refine roots z he hz (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i) (unitfit z hz) ?_
   have ap:=un6 f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
   unfold W workload
   have hl:=low z hz
   unfold ufJ A48 at ap ⊢
   omega
  have av:(W:ℤ)=9138*A48-1+392*((regular f).card:ℤ)+520*((uhu f).card:ℤ)+6262*L+
    2200*((three f).card:ℤ)+10384*U.card+8800*t.natDegree+B:=by
   unfold W workload ufJ A48
   omega
  have aD: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (9138:ℤ)+2200*ucU.charge (f.k i) +
      (if i∈three f then (2200:ℤ) else 0)+(if i∈U then (10384:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0)<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i (fun hk h=> unitfit z hz i hk hi (by rw[h,eval_zero]))
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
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
   have a9:=Finset.sum_le_sum (fun i hi=> hsite i hi)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at a9
   simp only[nsmul_eq_mul] at a9
   have aJ:=urQ f kcap (Az z)
   have aH:=tl z hz
   rw[←aJ] at aH
   have aK:wY-1<=f.WF:=f.lower
   have ai:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub aK] at ai
   rw[av,show ((wY-1:ℕ):ℤ)=1048574 by decide] at ai
   push_cast at a9 ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
   have bb:=low z hz
   omega
  exact ⟨Q,E,qn,qd,al,ao,aq,am,aD⟩
end
section
open ucb
theorem pay51 (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5611682)
  (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β<=1) (rule:Allowance f U S P t p β)
  (ab:e<=10000/\(uhu f).card<=397000)
  (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*102047+B+8800*t.natDegree/\B<=120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.Count.ue2 lite d) e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,Jsy (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+520*((uhu f).card:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=390000000)
  (tr:t.natDegree<=5900) (eff:effective f U L t.natDegree B<=24405000000)
  (mid:effective f U L t.natDegree B+5000*(count f.k 0+count f.k 1+count f.k 3)<=24580000000+5000*13000)
  (cap:effective f U L t.natDegree B+15776*(count f.k 0+count f.k 1+count f.k 3)<=25350000000+15776*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<=d/\d<=9700/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=368808/\
     g.Passage A f.F BinaryIRSProfile.domain P t (ub7.Count.ufI lite) gain)):
  YNB u₀ u₁ q S P Az (0x3b7045cec4ff8000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=graphBill q o (ub7.Count.ue2 lite d)) (mov:ub7.kpb E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*mixed q f.F) 15738 gain):
   uj2 u₀ u₁ q S P Az:=
  nk f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.Count.ue2 lite d) e β bl rule ab small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,ub7.Count.ue2]) (ub7.kpt _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI lite) 22337 q (ub7.uAQl.height (d+1)))<=graphBill q 1 (ub7.Count.ue2 lite d):=by
  simp only[graphBill,Nat.cast_one,mul_one,if_neg (by decide:¬(2:ℕ)<=1)]
  exact ub7.uAQl.u1q lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:23400000000<=effective f U L t.natDegree B:=by
  have a9:=part f kcap
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at a9
  unfold effective workload ufJ A48
  omega
 rw[←ge]
 exact ub7.uAQl.u7L (ub7.Count.ufI lite) (by cases lite<;>decide) g wY _ 22337 15738 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
theorem pay71 (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5611682)
  (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β<=1) (rule:Allowance f U S P t p β)
  (ab:e<=10000/\(uhu f).card<=397000)
  (small:392*(count f.k 0+count f.k 1+count f.k 3)<=392*102047+B+8800*t.natDegree/\B<=120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.Count.ue2 lite d) e β (uhu f).card)
  (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,Jsy (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+520*((uhu f).card:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=390000000)
  (tr:t.natDegree<=5900) (eff:effective f U L t.natDegree B<=24405000000)
  (mid:effective f U L t.natDegree B+5000*(count f.k 0+count f.k 1+count f.k 3)<=24580000000+5000*13000)
  (cap:effective f U L t.natDegree B+15776*(count f.k 0+count f.k 1+count f.k 3)<=25350000000+15776*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=4/\36<=d/\d<=9700/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=368808/\
     g.uADX A f.F BinaryIRSProfile.domain P t (ub7.Count.ufI lite) gain)):
  YNB u₀ u₁ q S P Az (0x3b7045cec4ff8000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=graphBill q o (ub7.Count.ue2 lite d)) (mov:ub7.kpb E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (effective f U L t.natDegree B)
   (260000000*q+2200*mixed q f.F) 15738 gain):
   uj2 u₀ u₁ q S P Az:=
  nk f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.Count.ue2 lite d) e β bl rule ab small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,ub7.Count.ue2]) (ub7.kpt _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI lite) 22337 q (ub7.uAQl.height (d+1)) ⊕ ub7.Graph.keb q d)<=graphBill q 4 (ub7.Count.ue2 lite d):=by
  have c:=ub7.uAQl.u1q lite q d hlo
  change (2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI lite) 22337 q (ub7.uAQl.height (d+1)))<=(q:ℤ)*(0x8b0d9f584f43280+0x8c3d157172cb80*(ub7.Count.ue2 lite d:ℤ)) at c
  have rd:(d:ℤ)<=(ub7.Count.ue2 lite d:ℤ):=by
   unfold ub7.Count.ue2
   split_ifs<;>omega
  have fee:2*(695*(1391*((q:ℤ)*(90000000000+260114800*d))))<=(q:ℤ)*(0x26a38e6e868c800+502929364652000*(ub7.Count.ue2 lite d:ℤ)):=by
   have r:=mul_le_mul_of_nonneg_left (show 2*(695:ℤ)*1391*(90000000000+260114800*d)<=0x26a38e6e868c800+502929364652000*(ub7.Count.ue2 lite d:ℤ) by linarith only[rd]) (Int.natCast_nonneg q)
   linarith only[r]
  rw[Fintype.card_sum]
  simp only[ub7.Graph.keb,Fintype.card_prod,Fintype.card_fin,graphBill,if_pos (by decide:(2:ℕ)<=4)]
  push_cast
  linarith only[c,fee]
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:23400000000<=effective f U L t.natDegree B:=by
  have a9:=part f kcap
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at a9
  unfold effective workload ufJ A48
  omega
 rw[←ge]
 exact ub7.uAQl.uAen (ub7.Count.ufI lite) (by cases lite<;>decide) g wY _ 22337 15738 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end udl.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
