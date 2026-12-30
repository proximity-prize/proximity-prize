import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.HotBase73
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
private theorem uCDy {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv.Exc73
open ub7.u3ZH
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
open ueF
private theorem ufr:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1))=783756:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1))=20614769389:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=> 354)):ℤ) -
   Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=> 354) (fun _=> 2)) ≤
   n*(1567512*((T:ℤ)+1)+20614769389*H):=by
 have single:
   (∑ i:Fin 354,(((ugH 1860 25000 T H i.val).card:ℤ)-(ugN 1860 25000 T H 2 i.val).card)) ≤
    1567512*((T:ℤ)+1)+20614769389*H:=by
  have hsum:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
    1567512*((T:ℤ)+1)+20614769389*H:=by
   have hsplit:(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(25000+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 354,((1860:ℤ)+2*i+1)*(2*(i:ℤ)+25000+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤25000+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((1860:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1860 25000 T H (fun _=> 354)):ℤ) =
   (n:ℤ)*(∑ i:Fin 354,((ugH 1860 25000 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1860 25000 T H (fun _=> 354) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 354,((ugN 1860 25000 T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem u7J {x y u v W R C cheap paid tests er ec:ℕ} {ct dt cost discount miss:ℤ}
  (h1:u≤2*x) (h2:2*y≤ v) (h3:2*(cheap:ℤ)≤ ct) (h4:(paid:ℤ)+discount≤ dt)
  (h5:2*(tests:ℤ)≤ cost)
  (h6:(er:ℤ)-ec≤miss)
  (p:(v:ℤ)+2*(((W:ℤ)-R)+C+miss+dt)+ct+cost-2*discount<(u:ℤ)):
  W+C+er+(tests+(cheap+paid))+y< x+R+ec:=by omega
theorem tester_cap (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*1860) (260000000*q+1860*H)):ℤ)≤ uky q H e β:=by
 have t:=card_bound e (β*1860) (260000000*q+1860*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5618568)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
  (small:count f.k 0+count f.k 1+count f.k 3≤111987∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card):
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=workload f U L t.natDegree B+9300*e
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
  let W:=workload f U L t.natDegree B+9300*e
  have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ rfl (part f kcap) pass
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:708*1804152≤708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have part73:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73;omega
  have hd:1048575*12149≤ W∧1048575*12144≤ W-f.WF∧f.WF≤ W:=by
   unfold W workload ufJ A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*12149≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*12144≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f U i) (f.k i) =
     (Fintype.card (Seeds (ucC f U i) 1860 q T):ℤ) -
      Fintype.card (Seeds (ucC f U i-f.k i) 1859 q (T-H)):=by
   have hd:ucC f U i≤8144:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(1860+2*ucC f U i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1859+2*(ucC f U i-f.k i))≤ T-H+1:=by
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
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f U r.val=4426:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 1860 354 12149 (T+1860*H))) =
     (regular f).card*(feeRows 4426 1860 354 12149*(T+1860*H+1)):=by
   exact uCDy 4426 1860 354 12149 (T+1860*H) (by decide)
    (by decide) _ (fun r:R=> ucC f U r.val) hRcard hRdepth
  dsimp only
  rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
  have hlin:(linearDimension wY (W-f.WF) 1859 q (T-H) 12144 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1) +
      ((uhu f).card:ℤ)*(1567512*((T:ℤ)+1)+20614769389*H)+slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (linearDimension wY W 1860 q T 12149 1:ℤ):=by
    rw[un7 f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1859 q (T-H) 12144 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 1860 q T 12149 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at hpos
    dsimp only[T,H,W,exceptional,uhu,workload] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 4426 1860 354 12149*(T+1860*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1):=by
    push_cast;ring
  rw[←hcast] at hlin
  exact u7J hlow hhigh cheap rule (tester_cap q H e β) (tail_debt (uhu f).card T H hT) hlin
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv.Exc73
open ueF
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem cert51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5618568)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
  (bnd73:e≤10706 ∧ (uhu f).card≤300000)
  (small:count f.k 0+count f.k 1+count f.k 3≤111987∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β (uhu f).card)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,5580*L+B≤5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000≤ S.card) (tl:∀z∈S,1860*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)≤224000000)
  (tr:t.natDegree≤6198) (eff:effective f U L t.natDegree B≤22500000000)
  (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 1860 19589 wY (effective f U L t.natDegree B)
   (260000000*q+1860*mixed q f.F) 14432 gain):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=260000000*q
  let W:=workload f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+1860*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have hsize:T+1860*H+(12149+4*1860)*H< S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[←udz]
   exact p.force i hi z hz
  have edge:wY*(12149+4*1860)≤ W+1860*(f.WF-(wY-1)):=by
   have hRegLo:708*1804152≤708*(regular f).card+708*(uhu f).card+B+7440*t.natDegree:=by have part73:=part f kcap;change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73;omega
   unfold W workload ufJ A48 wY
   omega
  obtain ⟨ex,he,cover⟩:=uex (uhu f)
  have kh (j:Fin (uhu f).card):f.k (ex j)=2:=(Finset.mem_filter.mp (he j)).2.1
  have bad (j:Fin (uhu f).card):ueK.exceptional f (ex j):=by
   by_contra ok
   exact (Finset.mem_filter.mp (he j)).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
  have xt (j:Fin (uhu f).card):
    ∃L:Fibre K,L≠0∧Bounds L 0 2 H∧
     (localized (BinaryIRSProfile.domain (ex j)) (linePow u₀ u₁ q (ex j)) f.fc).coeff 0=(Polynomial.X:Fibre K)^3*L:=by
   obtain ⟨L,ne,bd,eq⟩:=ukE f (show mixed q f.F≤H from le_rfl) (ex j) (bad j)
   rw[kh j] at bd eq
   exact ⟨L,ne,bd,eq⟩
  choose lg hn hb hx using xt
  have htr73:t.natDegree< Fintype.card K:=by rw[BF64.card_ext3]; omega
  have max73:(W+9300*e)/(wY-1)≤25000:=by
   change W+1860*(f.WF-1048574)≤_ at eff
   rw[show wY=1048575 by rfl]
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXH
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1860) (q:=q) (T:=T) (H:=H) (J:=12149) (d:=6862)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
   (Subtype.val:R→I) (fun _=> 354) (regular f) 354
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
   (fun r=> (Finset.mem_filter.mp r.property).2.2) lg hx hn hb bad max73 (by decide) U S P t p room
   htr73 hsize (by unfold H;omega) (by decide) (by decide)
   (high f) (by intro i hi;have h:f.k i=2:=(Finset.mem_filter.mp hi).2;simp[ucC,resultantOrder,h]<;>decide) mov rfl rfl rfl edge ready hsurp
  clear hsurp edge rule ready pass
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤260092400*q:=by
   intro j a
   have:T+1860*H≤260092400*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY≤24500000000:=by
   change W+1860*(f.WF-1048574)≤_ at eff
   rw[show wY-1=1048574 by decide] at wt
   omega
  have hRoot: ∀z∈S,z∉E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   refine roots z he hz (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i) (unitfit z hz) ?_
   have hload:=un6 f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
   unfold W workload
   have hl:=low z hz
   unfold ufJ A48 at hload ⊢
   omega
  have hWint:(W:ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+11378*U.card+7440*t.natDegree+B:=by
   unfold W workload ufJ A48
   omega
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4072:ℤ)*((Az z).card-(A48:ℤ))≤437000000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (8144:ℤ)+1860*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (11378:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) ≤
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
   have hsumL:=Finset.sum_le_sum (fun i hi=> hsite i hi)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (joint z hz),
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=tl z hz
   rw[←hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at hintW
   rw[hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
   push_cast at hsumL ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card≤ count f.k 0:=by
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
private theorem rowsMono78 (s a b J q:ℕ) (n:ℕ→ℕ) (h:a≤b):
  Fintype.card (ub7.rows s a J q n)≤Fintype.card (ub7.rows s b J q n):=by
 unfold ub7.rows
 rw[Fintype.card_sigma,Fintype.card_sigma]
 apply Finset.sum_le_sum
 intro i _
 simp only[Fintype.card_prod,Fintype.card_fin]
 apply Nat.mul_le_mul_right
 unfold ub7.free
 omega
private theorem graphRow78 (lite:Bool) (q d:ℕ) (lo:36≤d):
  (2:ℤ)*Fintype.card (ub7.rows 1860 (ub7.ufN.ufI lite) 19589 q (ub7.uAQk.height (d+1)))≤
  q*(429182588501054740+32958895297218000*(ub7.ufN.ue2 lite d:ℤ)):=by
 have width:ub7.ufN.ufI lite≤ub7.uAQk.ufI false:=by cases lite<;>decide
 have e:ub7.uAQk.ue2 false d=ub7.ufN.ue2 lite d:=by
  unfold ub7.uAQk.ue2 ub7.ufN.ue2
  split_ifs<;>omega
 have h:=ub7.uAQk.u1q false q d lo
 rw[e] at h
 refine le_trans ?_ h
 exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (rowsMono78 _ _ _ _ _ _ width)) (by decide)
theorem pay51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5618568)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
  (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β≤1) (rule:Allowance f U S P t p β)
  (bnd73:e≤10706 ∧ (uhu f).card≤300000)
  (small:count f.k 0+count f.k 1+count f.k 3≤111987∧B≤120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β (uhu f).card)
  (Az:K→ Finset I) (deg:∀z∈S,(P z).natDegree≤ wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48≤(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ) (low:∀ z∈S,5580*L+B≤5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0→i∈Az z→(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000≤ S.card) (tl:∀z∈S,1860*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+7440*t.natDegree+(5580*L+B:ℕ)≤224000000)
  (tr:t.natDegree≤6198) (eff:effective f U L t.natDegree B≤22450000000)
  (mode:(o=0∧d=0∧gain=0)∨(o=1∧36≤ d∧d≤10659 ∧
    ∃g:ub7.Graph K q d,g.S=S∧∃A:K[X],A≠0∧A.natDegree≤375694 ∧
     g.Passage A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o (ub7.ufN.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 1860 19589 wY (effective f U L t.natDegree B)
   (260000000*q+1860*mixed q f.F) 14432 gain):
   uj2 u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β bl rule bnd73 small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr (by omega) mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,ub7.ufN.ue2]) (ub7.uACV _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 1860 (ub7.ufN.ufI lite) 19589 q (ub7.uAQk.height (d+1)))≤ graphBill q 1 (ub7.ufN.ue2 lite d):=by
  simp only[graphBill,Nat.cast_one,mul_one]
  exact graphRow78 lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000≤ effective f U L t.natDegree B:=by
  have part73:=part f kcap
  change count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152 at part73
  unfold effective workload ufJ A48
  omega
 rw[←ge]
 exact ub7.uAQk.u7L (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 14432 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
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
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem gradedRows77 {A:Type} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (extra:Global K w W s q T →ₗ[K] (A→ K))
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+Fintype.card A+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u))∧extra u=0:=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod (extra.comp sourceRead)))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)→ K)×((ud2 B s JB T H exceptionalDepth→ K)×(A→K))))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p=>p.2.2.2) zero
theorem gradedLift77 {A:Type} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (extra:Global K w W s q T →ₗ[K] (A→ K))
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+Fintype.card A+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u))∧extra u=0 :=
 gradedRows77 hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL bad0 extra surplus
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
theorem capture77 {w W WF s q T H J:ℕ} {bonus:K→ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I)
  (regularSites:Finset I) (depth depthE:ℕ)
  (k m b:I→ℕ) (br:R→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (ex:E→ I)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i) ∨ (∃ j:E,ex j=i∧depthE=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j→j≤ J+4*s →
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→Fibre K)
  (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K)^3*L j)
  (exTests:∀j:E,remainderConditions (localized (x (ex j)) (y (ex j)) fc)
    ((X:Fibre K)^3) (L j) depthE (localSource (x (ex j)) (y (ex j)) u))
  (S:Finset K) (P₀:K→ K[X]) (t:K[X])
  (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) →
    (∀k i,(((resultant F (source q T u) 1 s).coeff k).coeff i).natDegree≤ T+s*H) →
    ubm (F.resultant (source q T u) 1 s) w≤ W+s*(WF-(w-1)) →
    Moved x S P₀ t bonus F (source q T u)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,z∈S → ∀ (fits:Finset I),(P₀ z).natDegree≤ w→evalContact (ubu F z) (P₀ z)=0 →
    (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i)+bonus z →
    BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have wc:ubm Q w≤ W+s*(WF-(w-1)):=by
  simpa only [one_mul] using uu4 F G w WF W 1 s fweight Gw (by simpa using hwf)
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[←hr,←hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have regForm (r:R):ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (reg r)) Finset.univ
  (fun r _=> u1O.uAVn F _ _ (regF r) (regForm r))
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree≤ T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have loss:excluded.card≤ Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree≤ J+4*s:=by
  change Q.natDegree≤ J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)):=by
  have h:ubm Q w≤ W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i):=by
   apply (ordGE_iff proper _ _ _).mp
   exact ordR i
  omega
 ·intro z hz zS fits pd onF agree load
  let P:=P₀ z
  let n (i:I):=if i∈fits then 2*m i else 2*b i
  have div (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈fits
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
     (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=> h ((agree i).mpr eq)
   rcases mark i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depthE=b (ex j):=dE.trans (congrArg b he).symm
    rw[←he,←dep]
    exact u9N.uATK (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depthE (L j) (exForm j) (exTests j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[←hr,←dep]
   exact und.uAWl F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:=uy6 w W hw.le (ubu G z) P pd (urK.uzR w W G Gw z)
  obtain ⟨A,an,ab,_,ac,ad⟩:=law ordR zcap wc z zS onF
  have vanish:evalContact (ubu G z) P=0:=by
   obtain ⟨L,el⟩:=ad
   change evalContact (ubu G z) P=A*L at el
   rw[el] at dG ⊢
   by_cases ln:L=0
   ·simp[ln]
   rw[natDegree_mul an ln] at dG
   have rem (i:I):(X-C (x i))^(n i)∣L:=by
    have r:=div i
    rw[el] at r
    exact (ac i).pow_left.dvd_of_dvd_mul_left r
   change W<(∑ i,n i)+bonus z at load
   exact False.elim (ln (ueP.uAYC x L n rem (by omega)))
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF vanish
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)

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
private theorem mono77 (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem graphGraded77 {A:Type} [Fintype A] {w W WF s q T H J JB h:ℕ} {bonus:K→ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (exDepth:ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧exDepth=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^3*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (S:Finset K) (P₀:K→ K[X]) (t:K[X]) (high:Finset I)
  (highOrd:∀i∈high,h≤resultantOrder (m i) (k i) s)
  (mov:Travel A F x y high S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ud2 E s JB T H (fun _=>exDepth))+Fintype.card A+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H (fun _=>exDepth) db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,z∈S → ∀ (fits:Finset I),(P₀ z).natDegree≤ w→evalContact (ubu F z) (P₀ z)=0 →
    (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i)+bonus z →
    BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨u,v,proper,capG,primary,rtests,etests,hit⟩:=gradedLift77 hw hs hH hJB x y hy k m reg ex br (fun _=>exDepth)
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun _=> (X:Fibre K)^3) L db hd hLne
  (fun _=> mono77 3 (by decide)) hL bad0 (av.comp (raw F w W s q T)) surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 refine capture77 hw hs x y reg regularSites depth exDepth k m b br cover ex mark fc F heq height irr slope inv
  fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests S P₀ t ?_
 intro ho zz wc
 let G:=source q T u
 let Q:=F.resultant G 1 s
 refine lv G gs (unI ((by decide:0<1).trans hw) u).1 Q rfl bound zz ?_ ?_ hit
 ·intro j
  by_cases hj:Q.coeff j=0
  ·simp[hj]
  exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans wc)
 exact fun i hi a b hh=>ho i a b (hh.trans_le (highOrd i hi))
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.GraphPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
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
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem u8s:affineMoments 1048575 1860 12149 1861 = ![1732591,2148412840,0,2252770919496580,3143178625427603245,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbZ:affineMoments 1048575 1860 12149 12149 = ![20873415,136220317120,0,142837200153715180,1164894354016824712525,0,0,0]:=by
 apply udB 1048575 1860 12149 1861 5144 0 1860 0 1861 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDba:affineMoments 1048575 1860 12149 12150 = ![20875275,136242914260,0,142860894948061810,1165182222073341920395,0,0,0]:=by
 rw[show (12150:ℕ)=12149+1 by decide,momentsNext,uDbZ]
 decide +kernel
theorem ufc:affineMoments 1048575 1860 12149 14010 = ![22605075,158331595050,1073340590,166022531262483750,1461293349492327203250,14720407835073133795,14038489695300,998474867390]:=by
 apply udB 1048575 1860 12149 12150 930 1 1860 2 1858 2 (-2) (by decide) _ _ uDba
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 1859 12145 1860 = ![1730730,2144951380,0,2249141320807810,3136427571866491045,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeL:affineMoments 1048575 1859 12145 12146 = ![20857547,136080489994,0,142690580949386877,1163406831311712667669,0,0,0]:=by
 apply udB 1048575 1859 12145 1860 5143 0 1859 0 1860 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeR:affineMoments 1048575 1859 12145 14004 = ![22585487,158137932084,1071610790,165819461147414987,1458998709195173765014,14691627878409701395,14011042960560,996329916010]:=by
 apply udB 1048575 1859 12145 12146 929 1 1858 2 1858 2 (-2) (by decide) _ _ uBeL
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1859 12145 14005 = ![22585487,158137932084,1071610790,165819461147414987,1458998709195173765014,14691627878409701395,14011042960560,996329916010]:=by
 rw[show (14005:ℕ)=14004+1 by decide,momentsNext,uBeR]
 decide +kernel
def g : UgZCore.Cfg :=
  ⟨4072, 1860, 930, 1100, 354, 12149, 19589, 21600000000, 448759000, 260000000, 260078120, 4579999999900000000, true, 78448215755, 2,
   ⟨true,1443,3071982816,450,133,427952,14823457001,17893342665,0,0⟩, ⟨true,1443,3071982816,450,133,427952,14823457001,28376046603,0,0⟩,
   22605075, 158331595050, 1073340590, 166022531262483750, 1461293349492327203250, 14720407835073133795, 14038489695300, 998474867390,
   22585487, 158137932084, 1071610790, 165819461147414987, 1458998709195173765014, 14691627878409701395, 14011042960560, 996329916010,
   24881811918, 84250754381197, 24871071712, 84204663675673, 24857656814, 84143011667275, 29866719381, 108046466448435, 29824169840, 107841941311865, 38974387893, 155734606961907, 38923194320, 155464065696185, 41898363668, 172105798236897, 41826993725, 171714208094935⟩
theorem gCert:UgZCore.Cert g:=by
 refine ⟨ufc,ufa,by decide +kernel,by decide +kernel,.inr (by decide +kernel),by decide +kernel,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact ubt.ubs 4072 1860 24881811918 84250754381197 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 4072 1859 24871071712 84204663675673 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 4071 1859 24857656814 84143011667275 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 4426 1860 29866719381 108046466448435 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 4424 1859 29824169840 107841941311865 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 5002 1860 38974387893 155734606961907 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 5000 1859 38923194320 155464065696185 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 5172 1860 41898363668 172105798236897 (by decide +kernel) (by decide +kernel)
 ·exact ubt.ubs 5169 1859 41826993725 171714208094935 (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.GraphPrice77
namespace ProximityPrize.SubmissionBinaryLower.GraphPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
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
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open UgZCore
def d0 (c:Cfg) (q T H:ℕ):ℤ:=(Cfg.pcVal 49202500668 215079154111697 49180082962 214962743065173 q T H-(Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H))
def d1 (c:Cfg) (q T H:ℕ):ℤ:=(Cfg.pcVal 49202500668 215079154111697 49161089564 214847297581275 q T H-(Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H))
def extraCost (q:ℕ) (b:ℤ):ℤ:=(q:ℤ)*(396223693203836740+32958895297218000*(b+11))
def credit (c:Cfg) (q H h:ℕ) (t n m v E tau B J b:ℤ):ℤ:=
 let W:=c.affineWeight n m v E + 3000*J+B
 c.sourcePart q h W tau - c.cofactorPart q H h W (t+5242874) tau -
  2*(c.groupedDebtVal q H n m v (2097152-n-m-v-E) E + n*d0 c q (c.aux1*q) H + J*d1 c q (c.aux1*q) H) - extraCost q b
def pass77 (t n m v E tau B J b:ℤ):Prop:=
 29502144536363 < 100000000*t+134113685*n+118760653*m-108538470*v+3383363*E-7659408*tau+
   86729*B+107377547*J-561286423*b
theorem vert0 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g 1 5 0 t n m v E tau B J b:=by
 unfold pass77 at pass
 norm_num [credit,d0,d1,Cfg.affineWeight,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.pcVal,extraCost,Cfg.regFee,feeRows,Cfg.ufrV,Cfg.uf7V,g]
 linarith
theorem vert1 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g 1 42 0 t n m v E tau B J b:=by
 unfold pass77 at pass
 norm_num [credit,d0,d1,Cfg.affineWeight,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.pcVal,extraCost,Cfg.regFee,feeRows,Cfg.ufrV,Cfg.uf7V,g]
 linarith
theorem vert2 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g 1 42 37 t n m v E tau B J b:=by
 unfold pass77 at pass
 norm_num [credit,d0,d1,Cfg.affineWeight,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.pcVal,extraCost,Cfg.regFee,feeRows,Cfg.ufrV,Cfg.uf7V,g]
 linarith
theorem vert3 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g 2 10 0 t n m v E tau B J b:=by
 unfold pass77 at pass
 norm_num [credit,d0,d1,Cfg.affineWeight,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.pcVal,extraCost,Cfg.regFee,feeRows,Cfg.ufrV,Cfg.uf7V,g]
 linarith
theorem vert4 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g 2 84 0 t n m v E tau B J b:=by
 unfold pass77 at pass
 norm_num [credit,d0,d1,Cfg.affineWeight,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.pcVal,extraCost,Cfg.regFee,feeRows,Cfg.ufrV,Cfg.uf7V,g]
 linarith
theorem vert5 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g 2 84 74 t n m v E tau B J b:=by
 unfold pass77 at pass
 norm_num [credit,d0,d1,Cfg.affineWeight,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.pcVal,extraCost,Cfg.regFee,feeRows,Cfg.ufrV,Cfg.uf7V,g]
 linarith
theorem pos77 (q H h:ℕ) (hq:q=1∨q=2) (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
 (t n m v E tau B J b:ℤ) (hn:0≤n) (hm:0≤m) (hv:0≤v) (he:0≤E) (ht:0≤tau) (hB:0≤B) (hJ:0≤J) (hb:0≤b)
 (pass:pass77 t n m v E tau B J b) : 0 < credit g q H h t n m v E tau B J b:=by
  have pp : 0 < credit g q (5*q) 0 t n m v E tau B J b ∧ 0 < credit g q (42*q) 0 t n m v E tau B J b ∧ 0 < credit g q (42*q) (37*q) t n m v E tau B J b:=by
   rcases hq with rfl|rfl
   ·exact ⟨vert0 t n m v E tau B J b hn hm hv he ht hB hJ hb pass,vert1 t n m v E tau B J b hn hm hv he ht hB hJ hb pass,vert2 t n m v E tau B J b hn hm hv he ht hB hJ hb pass⟩
   ·exact ⟨vert3 t n m v E tau B J b hn hm hv he ht hB hJ hb pass,vert4 t n m v E tau B J b hn hm hv he ht hB hJ hb pass,vert5 t n m v E tau B J b hn hm hv he ht hB hJ hb pass⟩
  obtain ⟨p0,p1,p2⟩:=pp
  have eq : 37 * (q : ℤ) * credit g q H h t n m v E tau B J b =
      (42 * (q : ℤ) - H) * credit g q (5 * q) 0 t n m v E tau B J b +
      ((H : ℤ) - 5 * q - h) * credit g q (42 * q) 0 t n m v E tau B J b +
      (h : ℤ) * credit g q (42 * q) (37 * q) t n m v E tau B J b := by
    unfold credit d0 d1 Cfg.sourcePart Cfg.cofactorPart Cfg.groupedDebtVal Cfg.pcVal; push_cast; ring
  have qp : 0 < q := by rcases hq with rfl | rfl <;> decide
  have a : 0 ≤ 42 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have hc : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have := mul_pos e p0; have := mul_nonneg b p1.le; have := mul_nonneg hc p2.le; omega
  · have := mul_nonneg a p0.le; have := mul_pos e p1; have := mul_nonneg hc p2.le; omega
  · have := mul_nonneg a p0.le; have := mul_nonneg b p1.le; have := mul_pos e p2; omega

private theorem hAeq : A = 1476660 := rfl
private theorem hApos : 0 < 1476660 := by decide +kernel
private theorem hwYsub : (wY - 1 : ℕ) = 1048574 := by decide +kernel
private theorem hwY1 : 1 < wY := by decide +kernel
private theorem uf1 (c : Cfg) (hb : 1 ≤ c.b) (nr n₀ n₁ n₃ E : ℕ) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (c.b * 1476660 + c.r * nr + c.t * n₃ + c.e * E) - 1 : ℕ) : ℤ) =
     c.affineWeight n₀ n₁ n₃ E := by
  have hbA : 1 ≤ c.b * 1476660 := Nat.mul_pos hb hApos
  have h1 : 1 ≤ 2 * (c.b * 1476660 + c.r * nr + c.t * n₃ + c.e * E) :=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h2 : 1 ≤ 2 * (c.b * 1476660 + c.r * 2097152) :=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold Cfg.affineWeight
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  have hp : (nr : ℤ) = 2097152 - n₀ - n₁ - n₃ - E := by omega
  push_cast; rw [hp]; ring

noncomputable def dep (c:Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 c.primaryDepth f i + (if f.k i=0 then 1500 else 0) + (if i∈U then 1500 else 0)
noncomputable def W77 (c:Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (U:Finset I) (B:ℕ):ℕ:=
 c.weight f + 3000*U.card+B
theorem depth_le (c:Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (U:Finset I) (i:I):
 dep c f U i ≤ c.b + c.r + c.t + c.e + 3000:=by
 unfold dep Cfg.primaryDepth;split_ifs<;>omega
private theorem ugm (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (T H : ℕ) (U:Finset I) (one:∀i∈U,f.k i=1) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, c.localCost q T H (dep c f U i) (f.k i)) =
     (count f.k 0 : ℤ) * c.localCost q T H (c.b+1500) 0 +
     (count f.k 1 : ℤ) * c.localCost q T H c.b 1 +
     (exceptionalCount f : ℤ) * c.localCost q T H (c.b + c.e) 2 +
     ((regular f).card : ℤ) * c.localCost q T H (c.b + c.r) 2 +
     (count f.k 3 : ℤ) * c.localCost q T H (c.b + c.t) 3 +
     (U.card:ℤ)*(c.localCost q T H (c.b+1500) 1-c.localCost q T H c.b 1) := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := excTwo f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      c.localCost q T H (dep c f U i) (f.k i) =
      (if i ∈ s0 then c.localCost q T H (c.b+1500) 0 else 0) +
      (if i ∈ s1 then c.localCost q T H c.b 1 else 0) +
      (if i ∈ s2e then c.localCost q T H (c.b + c.e) 2 else 0) +
      (if i ∈ s2r then c.localCost q T H (c.b + c.r) 2 else 0) +
      (if i ∈ s3 then c.localCost q T H (c.b + c.t) 3 else 0) +
      (if i∈U then c.localCost q T H (c.b+1500) 1-c.localCost q T H c.b 1 else 0) := by
    intro i; have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notexc (h : f.k i ≠ 2) : i ∉ excTwo f := fun he => h (Finset.mem_filter.mp he).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    have nu (ne:f.k i≠1):i∉U:=fun hi=>ne (one i hi)
    interval_cases hki : f.k i
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, dep, Cfg.primaryDepth, nu (by omega)]
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      by_cases hi:i∈U<;>simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,dep,Cfg.primaryDepth,hi]<;>ring
    · have nt := notthree (by decide)
      by_cases hex : exceptional f i
      · have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 hex
        have he : i ∈ excTwo f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        simp [s0, s1, s2e, s2r, s3, hki, nr, he, nt, dep, Cfg.primaryDepth, nu (by omega)]
      · have hr : i ∈ regular f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        have he : i ∉ excTwo f := fun h => hex (Finset.mem_filter.mp h).2.2
        simp [s0, s1, s2e, s2r, s3, hki, hr, he, nt, dep, Cfg.primaryDepth, nu (by omega)]
    · have nr := notreg (by decide); have ne := notexc (by decide)
      have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, ht, dep, Cfg.primaryDepth, nu (by omega)]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  dsimp only [s0, s1, s2e, s2r, s3]
  rw [ud4]; rfl

theorem bump0 (c:Cfg) (hc:c=g):rankKerD (c.b+1500) (c.s)=49202500668∧localMoment (c.b+1500) (c.s)=215079154111697:=by
 subst c;exact ubt.ubs 5572 1860 49202500668 215079154111697 (by decide +kernel) (by decide +kernel)
theorem bump1 (c:Cfg) (hc:c=g):rankKerD (c.b+1500-0) (c.s-1)=49180082962∧localMoment (c.b+1500-0) (c.s-1)=214962743065173:=by
 subst c;exact ubt.ubs 5572 1859 49180082962 214962743065173 (by decide +kernel) (by decide +kernel)
theorem bump2 (c:Cfg) (hc:c=g):rankKerD (c.b+1500-1) (c.s-1)=49161089564∧localMoment (c.b+1500-1) (c.s-1)=214847297581275:=by
 subst c;exact ubt.ubs 5571 1859 49161089564 214847297581275 (by decide +kernel) (by decide +kernel)
theorem setup77 {c : Cfg} (hc:c=g) (cert : Cert c) {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5671495)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (U:Finset I) (one:∀i∈U,f.k i=1) (B b:ℕ)
    (roomS:1048575 * (c.J + c.s) + c.s * d.natDegree ≤ W77 c f U B)
    (roomC:1048575 * ((c.J - 4) + (c.s - 1)) + (c.s - 1) * d.natDegree ≤ W77 c f U B - f.WF)
    (pass : pass77 ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree B U.card b) :
    let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
    H ≤ T ∧
    (2 * (Fintype.card (GradedSlots wY (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ) +
      2 * ((∑ i, (Fintype.card (Seeds (dep c f U i) c.s q T) : ℤ)) -
           (∑ i, (Fintype.card (Seeds (dep c f U i - f.k i) (c.s - 1) q (T - H)) : ℤ)) +
           ((regular f).card : ℤ) * ((c.regFee : ℤ) * ((T : ℤ) + c.s * H + 1) - (if c.isTight then (c.ttB : ℤ) * q else 0)) +
           (exceptionalCount f : ℤ) * (2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H)) + extraCost q b <
     2 * (Fintype.card (GradedSlots wY (W77 c f U B) c.s q T c.J d.natDegree h) : ℤ)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hb : 1 ≤ c.b := ok.1
  have hs2 : 2 ≤ c.s := ok.2.1
  have hJ5 : 5 ≤ c.J := ok.2.2.1
  have haux42 : 42 ≤ c.aux1 := ok.2.2.2.2.2.2.2.1
  have hwf_b : 5671495 ≤ 2 * (c.b * 1476660) - 1 := ok.2.2.2.2.2.2.2.2.1
  have hsr_ok : c.J + 43 * c.s ≤ c.aux1 := ok.2.2.2.2.2.2.2.2.2.1
  have hdep_ok : c.s + 2 * (c.b + c.r + c.t + c.e + 3000) + 42 ≤ c.aux1 := by rw[hc];decide +kernel
  let H := mixed q f.F
  let h := seedDegree d
  let T := c.aux1 * q
  have height : H ≤ 42 * q := window.height
  have hT : H ≤ T := by
    have : 42 * q ≤ c.aux1 * q := Nat.mul_le_mul_right q haux42
    clear * - height this T;omega
  have hseed : h + 5 * q ≤ H :=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  obtain ⟨part, h3⟩ := ugn f kcap
  have hW_eq : (W77 c f U B : ℤ) = c.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)+3000*U.card+B := by
    unfold W77 Cfg.weight; rw [hAeq, h3, ud4]
    push_cast
    rw [uf1 c hb (regular f).card _ _ _ _ part]
  have hWF_le : f.WF ≤ W77 c f U B := by
    have : 1048575 * (c.J+c.s)≥5671495 := by rw[hc];decide +kernel
    clear * - roomS hi this;omega
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> decide
  have sr : q * (c.J + c.s) + h * c.s ≤ T + 1 := by
    clear * - hseed height T hc hq
    simp only[T,hc]
    change q*(12149+1860)+h*1860≤260000000*q+1
    omega
  have cr : q * ((c.J - 4) + (c.s - 1)) + h * (c.s - 1) ≤ T - H + 1 := by
    clear * - hseed height T hc hq
    simp only[T,hc]
    change q*((12149-4)+(1860-1))+h*(1860-1)≤260000000*q-H+1
    omega
  have lowG : rectangleDimension 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (W77 c f U B) c.s q T c.J d.natDegree h) : ℤ) := by
    rw [uf2 _ _ _ _ _ _ _ _ hwY1]
    exact (ufl 1048575 (W77 c f U B) c.s q T c.J d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 := by
    rw [uf2 _ _ _ _ _ _ _ _ hwY1]
    exact (ufl 1048575 (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1 =
      c.sourcePart q h (W77 c f U B) d.natDegree := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by clear * - hs2;omega), cert.hufc]
    dsimp only [Cfg.sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 =
      c.cofactorPart q H h (W77 c f U B) f.WF d.natDegree := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by clear * - hs2;omega), cert.hufa,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [Cfg.cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := pos77 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) pass
  rw[←hc] at pos
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) := by
    clear * - part;omega
  have local_eq (i : I) : c.localCost q T H (dep c f U i) (f.k i) =
      (Fintype.card (Seeds (dep c f U i) c.s q T) : ℤ) -
       Fintype.card (Seeds (dep c f U i - f.k i) (c.s - 1) q (T - H)) := by
    clear * - hdep_ok height T hT
    have hd := depth_le c f U i
    have r1 : q * (c.s + 2 * dep c f U i) ≤ T + 1 := by
      have h1 : c.s + 2 * dep c f U i ≤ c.aux1 := by clear * - hd hdep_ok;omega
      have h2 : q * (c.s + 2 * dep c f U i) ≤ q * c.aux1 := Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2; clear * - h2 T height;omega
    have r2 : q * ((c.s - 1) + 2 * (dep c f U i - f.k i)) ≤ T - H + 1 := by
      have h1 : (c.s - 1) + 2 * (dep c f U i - f.k i) + 42 ≤ c.aux1 := by clear * - hd hdep_ok;omega
      have h2 : q * ((c.s - 1) + 2 * (dep c f U i - f.k i)) + 42 * q ≤ q * c.aux1 := by
        calc q * ((c.s - 1) + 2 * (dep c f U i - f.k i)) + 42 * q
            = q * ((c.s - 1) + 2 * (dep c f U i - f.k i) + 42) := by ring
          _ ≤ q * c.aux1 := Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2; clear * - h2 T height;omega
    have a := udb (dep c f U i) c.s q T r1
    have b := udb (dep c f U i - f.k i) (c.s - 1) q (T - H) r2
    unfold Cfg.localCost; zify [hT] at a b; linarith only [a, b]
  have hpc0 : c.localCost q T H c.b 0 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [Nat.sub_zero, cert.hrkB0s.1, cert.hrkB0s.2, cert.hrkB0c.1, cert.hrkB0c.2, T]; push_cast; ring
  have hpc1 : c.localCost q T H c.b 1 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkB0s.1, cert.hrkB0s.2, cert.hrkB1c.1, cert.hrkB1c.2, T]; push_cast; ring
  have hpcE : c.localCost q T H (c.b + c.e) 2 = Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkE0s.1, cert.hrkE0s.2, cert.hrkE2c.1, cert.hrkE2c.2, T]; push_cast; ring
  have hpcR : c.localCost q T H (c.b + c.r) 2 = Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkR0s.1, cert.hrkR0s.2, cert.hrkR2c.1, cert.hrkR2c.2, T]; push_cast; ring
  have hpc3 : c.localCost q T H (c.b + c.t) 3 = Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1 * q) H := by
    unfold Cfg.localCost Cfg.pcVal; simp only [cert.hrkT0s.1, cert.hrkT0s.2, cert.hrkT3c.1, cert.hrkT3c.2, T]; push_cast; ring
  have bumpA : c.localCost q T H (c.b+1500) 0 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1 * q) H + d0 c q T H := by
    unfold Cfg.localCost d0 Cfg.pcVal; simp only [(bump0 c hc).1,(bump0 c hc).2,(bump1 c hc).1,(bump1 c hc).2,T];push_cast;ring
  have bumpB : c.localCost q T H (c.b+1500) 1 - c.localCost q T H c.b 1 = d1 c q T H := by
    rw[hpc1];unfold Cfg.localCost d1 Cfg.pcVal; simp only [(bump0 c hc).1,(bump0 c hc).2,(bump2 c hc).1,(bump2 c hc).2,T];push_cast;ring
  have budget : rectangleDimension 1048575 (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 +
      2 * ((∑ i, c.localCost q T H (dep c f U i) (f.k i)) +
        ((regular f).card : ℤ) * ((c.regFee : ℤ) * ((T : ℤ) + c.s * H + 1) - (if c.isTight then (c.ttB : ℤ) * q else 0)) +
        (exceptionalCount f : ℤ) * (2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H)) + extraCost q b <
      rectangleDimension 1048575 (W77 c f U B) c.s q T c.J d.natDegree h 1 := by
    rw [se, ce, ugm c f T H U one kcap, bumpA, bumpB, hpc1, hpcE, hpcR, hpc3]
    unfold credit Cfg.groupedDebtVal at pos
    rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos
    dsimp only [T] at pos ⊢
    push_cast at pos ⊢
    linarith only [pos]
  simp only [local_eq] at budget
  rw [Finset.sum_sub_distrib] at budget
  refine ⟨hT, ?_⟩
  linarith only [lowG, highG, budget]
private theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
    (wf : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, ucU.charge (k i) = G_val wf k Az := by
  classical
  have hsum : (∑ i ∈ Az, ucU.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : ucU.charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold ucU.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val; rw [hsum]; ring

private theorem ugs (c : Cfg) (hb : 1 ≤ c.b) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) :
    c.weight f < ∑ i : I, if i ∈ Az then 2 * c.primaryDepth f i else 2 * c.missDepth f i := by
  classical
  have split (i : I) :
      (if i ∈ Az then 2 * c.primaryDepth f i else 2 * c.missDepth f i) =
       (if i ∈ Az then 2 * c.b else 0) +
       (if i ∈ regular f then 2 * c.r else 0) +
       (if i ∈ three f then 2 * c.t else 0) +
       (if i ∈ excTwo f then 2 * c.e else 0) := by
    by_cases hA : i ∈ Az
    · by_cases hR : i ∈ regular f <;> by_cases hT : i ∈ three f <;> by_cases hE : i ∈ excTwo f <;>
       simp only [hA, hR, hT, hE, ite_true, ite_false, Cfg.primaryDepth] <;> ring
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      by_cases hR : i ∈ regular f <;> by_cases hE : i ∈ excTwo f <;>
       simp only [hA, hR, nt, hE, ite_true, ite_false, Cfg.missDepth] <;> ring
  have hsum (S : Finset I) (k : ℕ) : (∑ i : I, if i ∈ S then k else 0) = S.card * k := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  simp only [split, Finset.sum_add_distrib, hsum]
  unfold Cfg.weight; rw [hAeq] at many ⊢
  have hba : c.b * 1476660 ≤ c.b * Az.card := Nat.mul_le_mul_left c.b many
  have hpos : 1 ≤ c.b * 1476660 := Nat.mul_pos hb hApos
  have hmA : Az.card * (2 * c.b) = 2 * (c.b * Az.card) := by ring
  have hmR : (regular f).card * (2 * c.r) = 2 * (c.r * (regular f).card) := by ring
  have hmT : (three f).card * (2 * c.t) = 2 * (c.t * (three f).card) := by ring
  have hmE : (excTwo f).card * (2 * c.e) = 2 * (c.e * (excTwo f).card) := by ring
  rw [hmA, hmR, hmT, hmE]
  exact (fun bA bAz rR tT eE (h1 : bA ≤ bAz) (h2 : 1 ≤ bA) =>
    (by omega : 2 * (bA + rR + tT + eE) - 1 < 2 * bAz + 2 * rR + 2 * tT + 2 * eE))
    _ _ _ _ _ hba hpos

private theorem order_at (b s k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (b + r + t + e) k s ≤ l + 2 * r) :
    (2 * (b : ℤ)) + 2 * t + 2 * e + s * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq ⊢ <;> omega


theorem expanded (c:Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az U: Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) (sub:U⊆Az)
    (B bonus:ℕ) (lift:B≤3000*(Az.filter fun i=>f.k i=0).card+bonus) (hb:1≤c.b):
    W77 c f U B < (∑ i : I, if i ∈ Az then 2 * dep c f U i else 2 * c.missDepth f i)+bonus:=by
  classical
  have mix (i:I) : (if i ∈ Az then 2 * dep c f U i else 2 * c.missDepth f i) =
    (if i ∈ Az then 2 * c.primaryDepth f i else 2 * c.missDepth f i) +
    (if i ∈ Az.filter (fun i=>f.k i=0) then 3000 else 0) + (if i∈U then 3000 else 0):=by
    by_cases az:i∈Az
    ·simp only[Finset.mem_filter,dep,az,true_and,ite_true];split_ifs<;>omega
    ·have nu:i∉U:=fun m=>az (sub m)
     simp [az,nu]
  simp only [mix,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  have:=ugs c hb f Az many forced
  unfold W77
  omega
private theorem gap77 (c : Cfg) (hb : 1 ≤ c.b)
    (hgap : 2 * c.e * 289394 + c.s * 83000 + 8210*10659 ≤ c.pGap + 1)
    {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 289394)
    (U:Finset I) (sub:U⊆Az) (B:ℕ) (lift:B≤3000*(Az.filter fun i=>f.k i=0).card+8210*10659)
    (wt : ubm Q wY + 2 * c.r * (regular f).card ≤ W77 c f U B + c.s * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (dep c f U i) (f.k i) c.s ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))
    (gapHi : G_val f.WF f.k Az < 83001) :
    (ubm Q wY : ℤ) -
     (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
     2 * (c.b : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ c.pGap := by
  classical
  have site (i : I) :
      (if f.k i=0 then (3000:ℤ) else 0)+(if i∈U then (3000:ℤ) else 0)+((2 * (c.b : ℤ)) + (if i ∈ three f then (2 * (c.t : ℤ)) else 0) +
       (if i ∈ excTwo f then (2 * (c.e : ℤ)) else 0) + (c.s : ℤ) * (2 * (f.k i : ℤ) - 1)) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (c.b+(if f.k i=0 then 1500 else 0)+(if i∈U then 1500 else 0)) c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ excTwo f then c.e else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by
        have o:=ordQ i
        unfold dep Cfg.primaryDepth at o
        rw[show (if i∈regular f then 2*c.r else 0) = 2*(if i∈regular f then c.r else 0) by split<;>omega] at o
        have flip (a b c d e f:ℕ):a+b+c+d+e+f=a+e+f+b+c+d:=by omega
        rw [flip] at o
        exact o)
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, mul_ite, mul_zero] at h
    split_ifs at h ⊢ <;> omega
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub,Finset.sum_const,Finset.sum_const,Finset.sum_add_distrib,
     Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, ucU.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, ucU.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold ucU.charge; rw [min_eq_left (kcap i)]
  rw [chEq, hwYsub] at cg
  have wI : (ubm Q wY : ℤ) + 2 * (c.r : ℤ) * ((regular f).card : ℤ) ≤
      2 * ((c.b : ℤ) * 1476660 + c.r * ((regular f).card : ℤ) + c.t * ((three f).card : ℤ) +
        c.e * ((excTwo f).card : ℤ)) - 1 + 3000*(U.card:ℤ)+B + c.s * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt;unfold W77 at h; have hwf := f.lower; rw [hwYsub] at h hwf
    have hpos : 1 ≤ 2 * (c.b * 1476660 + c.r * (regular f).card + c.t * (three f).card + c.e * (excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW : (c.weight f : ℤ) = 2 * ((c.b : ℤ) * 1476660 + c.r * ((regular f).card : ℤ) +
        c.t * ((three f).card : ℤ) + c.e * ((excTwo f).card : ℤ)) - 1 := by
      unfold Cfg.weight; rw [hAeq, Nat.cast_sub hpos]; push_cast; ring
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 83000 := by omega
  have hsG : (c.s : ℤ) * ((f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1))) ≤ (c.s : ℤ) * 83000 :=
    mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg c.s)
  have hEC : 2 * (c.e : ℤ) * ((excTwo f).card : ℤ) ≤ 2 * (c.e : ℤ) * 289394 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hexc) (by positivity)
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) * (2 * (c.e : ℤ)) := by positivity
  have hgapZ : 2 * (c.e : ℤ) * 289394 + (c.s : ℤ) * 83000 + 8210*10659 - 1 ≤ (c.pGap : ℤ) := by
    have := Int.ofNat_le.mpr hgap; push_cast at this; linarith
  have hmulA : (Az.card : ℤ) * (2 * (c.b : ℤ)) = 2 * (c.b : ℤ) * (Az.card : ℤ) := by ring
  have hmulT : ((three f).card : ℤ) * (2 * (c.t : ℤ)) = 2 * (c.t : ℤ) * ((three f).card : ℤ) := by ring
  rw [hAeq]; push_cast at sumL hG hsG hEC hFitExc ⊢
  have add77:=Int.ofNat_le.mpr lift;push_cast at add77
  linarith only [add77,wI, sumL, hsG, hEC, hFitExc, hgapZ, hmulA, hmulT]

theorem finish77 {c : Cfg} (cg:c=g) (cert : Cert c) {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5671495)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 83001)
    (U:Finset I) (B:ℕ) (bonus:K→ℕ)
    (sub:∀z∈S,U⊆Az z) (cap:∀z∈S,bonus z≤8210*10659)
    (lift:∀z∈S,B≤3000*((Az z).filter fun i=>f.k i=0).card+bonus z)
    (low:3000*U.card+B≤3000*111987+8210*10659)
    (Q : BiPoly (Polynomial K)) (E : Finset K)
    (proper : Q ≠ 0) (qcap : Q.natDegree ≤ c.J + 4 * c.s)
    (ec : E.card ≤ Fintype.card (Fin (regular f).card) * mixed q f.F)
    (sc : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ c.aux1 * q + c.s * mixed q f.F)
    (wt : ubm Q wY + 2 * c.r * (regular f).card ≤ W77 c f U B + c.s * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (dep c f U i) (f.k i) c.s ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))
    (capQ : ∀ z ∉ E, z∈S → ∀ (fits:Finset I), (P z).natDegree ≤ wY → evalContact (ubu f.F z) (P z) = 0 →
      (∀ i, i ∈ fits ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
      W77 c f U B < (∑ i, if i ∈ fits then 2 * dep c f U i else 2 * c.missDepth f i)+bonus z →
      BCHKSSubstitutionVanish.triEval Q z (P z) = 0) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hb : 1 ≤ c.b := ok.1
  have hseed1 : c.aux1 + c.s * 42 ≤ c.pSeed1 := ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDeg : c.J + 4 * c.s ≤ c.pDeg := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpWt := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpGap := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height : mixed q f.F ≤ 42 * q := window.height
  have hexc : (excTwo f).card ≤ 289394 := by
    have hc := window.charge; unfold uc1.charge at hc; rw [ue9]
    clear * - hc;omega
  obtain ⟨_, h3⟩ := ugn f kcap
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (42 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ c.pSeed1 * q := fun j a => by
    have h1 := sc j a
    have h2 : c.s * mixed q f.F ≤ c.s * (42 * q) := Nat.mul_le_mul_left c.s height
    have h3' : (c.aux1 + c.s * 42) * q ≤ c.pSeed1 * q := Nat.mul_le_mul_right q hseed1
    have h4 : c.aux1 * q + c.s * (42 * q) = (c.aux1 + c.s * 42) * q := by ring
    omega
  have hcharge : (excTwo f).card + 3 * (three f).card ≤ 289394 := by
    rw [ue9, h3]
    have he : count f.k 3 = (uc1.forced f).card := by unfold count uc1.forced; rfl
    rw [he]; have ch := window.charge; unfold uc1.charge at ch; omega
  have qw : ubm Q wY ≤ c.pWt := by
    clear * - cg hi low hcharge wt
    subst c
    change ubm Q wY+2*930*(regular f).card ≤ 2*(4072*1476660+930*(regular f).card+1100*(three f).card+354*(excTwo f).card)-1+3000*U.card+B+1860*(f.WF-1048574) at wt
    change ubm Q wY ≤ 21600000000
    omega
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨dz⟩ := native z hz; intro i hi'
    rw [← dz.fitSet]; apply dz.forcedFits i; rw [dz.orders]; exact three_mem f hi'
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨dz⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := dz.message ▸ dz.D.hPdeg
    have root : evalContact (ubu f.F z) (P z) = 0 := by
      rw [← dz.message, ← dz.contact]; unfold ubY.ubN.F; exact dz.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [ubx.udz, ← dz.fitSet, dz.fullFits, dz.message, dz.received]
    have many : A ≤ (Az z).card := dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 hzS (Az z) pd root fit (expanded c f (Az z) U many (forced z hzS) (sub z hzS) B _ (lift z hzS) hb)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (ubm Q wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b : ℤ) * ((Az z).card - (A : ℤ)) ≤ c.pGap :=
    gap77 c hb (by rw[cg];decide +kernel) kcap (forced z (Finset.mem_sdiff.mp hz).1) hexc U (sub z (Finset.mem_sdiff.mp hz).1) B
      ((lift z (Finset.mem_sdiff.mp hz).1).trans (Nat.add_le_add_left (cap z (Finset.mem_sdiff.mp hz).1) _)) wt ordQ (gap z (Finset.mem_sdiff.mp hz).1)
  have hpriced : uhe.allowance c.b c.pDeg c.pWt c.pGap q (c.pSeed1 * q) (c.pBud1 * q) (c.pw q) = true := by
    rcases hq with rfl | rfl
    · exact cert.hallow1
    · exact cert.hallow2
  let cost := c.pBud1 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q c.b c.pDeg (c.pSeed1 * q) c.pWt c.pGap
      (c.pw q) hpriced proper (qcap.trans hpDeg) upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost


open UgZUtiCore ub7
theorem link77 {c : Cfg} (cg:c=g) (cert : Cert c) (htight : c.isTight = true) (hstep : c.excStep = 2)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5671495) (_n3 : (three f).card ≤ 96465)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 83001)
    (U:Finset I) (one:∀i∈U,f.k i=1) (B b:ℕ) (bonus:K→ℕ)
    (sub:∀z∈S,U⊆Az z) (cap:∀z∈S,bonus z≤8210*10659)
    (lift:∀z∈S,B≤3000*((Az z).filter fun i=>f.k i=0).card+bonus z)
    (low:3000*U.card+B≤3000*111987+8210*10659)
    (roomS:1048575 * (c.J + c.s) + c.s * d.natDegree ≤ W77 c f U B)
    (roomC:1048575 * ((c.J - 4) + (c.s - 1)) + (c.s - 1) * d.natDegree ≤ W77 c f U B - f.WF)
    (M:Type) [Fintype M] (cheap:(2:ℤ)*Fintype.card M≤extraCost q b)
    (t:K[X]) (high:Finset I) (highOrd:∀i∈high,14432≤resultantOrder (dep c f U i) (f.k i) c.s)
    (mov:Travel M f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) high S P t c.s (c.J+4*c.s) wY
     (W77 c f U B+c.s*(f.WF-(wY-1))) (c.aux1*q+c.s*mixed q f.F) 14432 bonus)
    (pass : pass77 ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree B U.card b) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 ≤ c.s := by omega
  have hJs2 : 2 ≤ c.J + c.s := by omega
  let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
  obtain ⟨hT, hbud⟩ := setup77 cg cert hq f window kcap hi d red U one B b roomS roomC pass
  simp only [htight, ↓reduceIte] at hbud
  have rr := rr_tight cert htight q H
  have td := (tail_debt_uti c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
  have num_surp :
      (∑ i, Fintype.card (Seeds (dep c f U i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) + Fintype.card M +
       Fintype.card (GradedSlots wY (W77 c f U B - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (W77 c f U B) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (dep c f U i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; dsimp only [T, H, h] at hbud td ⊢; push_cast at hbud td ⊢; linarith only [hbud, td, cheap]
  obtain ⟨r, rmem, ronto⟩ := uex (regular f)
  obtain ⟨e, emem, eonto⟩ := uex (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail c f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := ueH c f (r j) (rmem j)
  have reg (j:Fin (regular f).card) : dep c f U (r j) = c.b+c.r:=by
    have eq:= (facts j).1
    have no : r j∉U:=fun jU=>by have:=one _ jU;omega
    simp [dep,(facts j).2.2.1,eq,no]
  have num_full :
      (∑ i, Fintype.card (Seeds (dep c f U i) c.s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (dep c f U (r j)) c.s c.r c.J q (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) + Fintype.card M +
       Fintype.card (GradedSlots wY (W77 c f U B - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (W77 c f U B) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (dep c f U i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    have tc := ugxTight (fun j => dep c f U (r j)) c.s c.r c.J q (T + c.s * H) reg
    have gc := ugk (congrArg (W77 c f U B - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.missDepth f i) ∨ (∃ j, e j = i ∧ c.e = c.missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site c f i he).2.2.symm⟩
    · simp [Cfg.missDepth, hr, he] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := graphGraded77
    (J := c.J) (JB := c.J + c.s) (by decide : 1 < wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (dep c f U) (c.missDepth f)
    (fun _ => c.r) c.e cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => hJs2) Ln Lb Lf (fun j => (exc_site c f (e j) (emem j)).2.1) S P t high highOrd mov num_full
  exact finish77 cg cert hq f window kcap hi S P Az native gap U B bonus sub cap lift low Q E proper qcap ec sc wt ordQ capQ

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
theorem travel77 (a:ℕ) (al:a≤1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤10659) (nz:A≠0) (ad:A.natDegree≤375694)
  (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (low:1985165≤ U.card) (hiU:U.card≤2097152) (wc:W≤25200000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=14432)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top≤260092400*q):
  Travel (rows 1860 a 19589 q (height (d+11))) F x y U g.S P t 1860 j w W top h B:=by
 subst j w h
 refine g.travel 260114800 1860 a 19589 1048575 W top 14432 B A (height (d+11)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 14432-k≤14432 by omega) hiU
  unfold height
  omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (14432-k) low
 have hd:1048575*k≤22500000000:=by omega
 rw[mul_comm _ 1985165] at n
 unfold height
 omega
end
end uAQk
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.GraphPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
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
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open UgZCore
open ub7
theorem high77 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap:∀i,f.k i≤3) (U:Finset I)
  (few:count f.k 0+count f.k 1+count f.k 3≤111987):
  ∃V:Finset I,1985165≤V.card∧V.card≤2097152∧∀i∈V,14432≤resultantOrder (dep g f U i) (f.k i) g.s:=by
 classical
 refine ⟨Finset.univ.filter (fun i=>2≤f.k i),?_,?_,?_⟩
 ·have h:=ucg.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at h
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at h
  suffices count f.k 2 ≤ (Finset.univ.filter (fun i=>2≤f.k i)).card by omega
  exact Finset.card_le_card fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.ge⟩
 ·change _ ≤ ubl.N;rw[←BinaryLargeGap.index_card]
  exact Finset.card_le_univ _
 ·intro i hi
  have lo:2≤f.k i:=(Finset.mem_filter.mp hi).2
  have cap:=kcap i
  have h:4426 ≤ g.primaryDepth f i:=by
    change 4426 ≤ 4072+(if i∈regular f then 930 else 0)+(if i∈three f then 1100 else 0)+(if i∈excTwo f then 354 else 0)
    rcases (show f.k i=2∨f.k i=3 by omega) with r|r
    ·by_cases ex:exceptional f i
     ·have e:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,ex⟩
      rw[if_pos e];omega
     ·have reg:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,ex⟩
      rw[if_pos reg];omega
    ·have hit:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
     rw[if_pos hit];omega
  change 14432≤resultantOrder (dep g f U i) (f.k i) 1860
  unfold dep resultantOrder
  interval_cases f.k i<;>norm_num<;>omega
open ub7
theorem tally77 (n m v r e j B wf:ℕ)
    (ex:e+3*v≤289394) (low:3000*j+B≤3000*111987+8210*10659)
    (part:n+m+v+r+e=2097152) (few:n+m+v≤111987) (hi:wf≤5618568):
    let W:=2*(4072*1476660+930*r+1100*v+354*e)-1+3000*j+B
    15590000000 ≤ W+1860*(n+m) ∧ W+1860*(wf-1048574)≤25200000000:=by
  dsimp
  omega
theorem space77 (w d f n m:ℕ) (dt:d+5242874≤f)
    (wt:15590000000≤w+1860*(n+m)) (hi:f+n+m≤5619000):
   1048575*(12149+1860)+1860*d≤w ∧ 1048575*((12149-4)+(1860-1))+(1860-1)*d≤w-f:=by omega
theorem pay77 {u₀ u₁:I→K} {q b:ℕ} (hq:q=1∨q=2)
    (f:Model u₀ u₁ q) (win:ResidualWindow f) (kcap:∀i,f.k i≤3) (hi:f.WF≤5618568)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d) (dt:d.natDegree≤375694)
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
    (native:∀z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap:∀z∈S,G_val f.WF f.k (Az z) < 83001)
    (U:Finset I) (one:∀i∈U,f.k i=1) (B:ℕ) (bonus:K→ℕ)
    (sub:∀z∈S,U⊆Az z) (cap:∀z∈S,bonus z≤8210*10659)
    (lift:∀z∈S,B≤3000*((Az z).filter fun i=>f.k i=0).card+bonus z)
    (low:3000*U.card+B≤3000*111987+8210*10659)
    (few:count f.k 0+count f.k 1+count f.k 3≤111987)
    (joined78:f.WF+count f.k 0+count f.k 1≤5619000)
    (sz:100000000000≤ S.card) (t:K[X]) (hlo:36≤b) (hhi:b≤10659)
    (p:Graph K q b) (ge:p.S=S) (L:K[X]) (nz:L≠0) (ad:L.natDegree≤375694)
    (pa:p.Passage L f.F BinaryIRSProfile.domain P t 1642 bonus)
    (pass:pass77 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree B U.card b):
    FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
  have ex: (excTwo f).card + 3*(three f).card≤289394:=by
    rw[ue9]
    have e:=win.charge;unfold uc1.charge at e
    change (uc1.exceptions f).card+3*(uc1.forced f).card≤289394
    clear * - e;omega
  obtain ⟨part,th⟩:=ugn f kcap
  rw[← ud4,←th] at part
  rw[←th] at few
  have few0:=few; rw[th] at few0
  have wt:15590000000 ≤ W77 g f U B+1860*(count f.k 0+count f.k 1) ∧ W77 g f U B+1860*(f.WF-1048574)≤25200000000:=
    tally77 _ _ _ _ _ _ _ _ ex low part few hi
  have coeff78:d.natDegree+5242874≤f.WF:=by
    have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.1
    rw[f.fw] at w
    rw[Nat.add_assoc] at w
    exact w
  obtain ⟨roomS,roomC⟩:=space77 _ _ _ _ _ coeff78 wt.1 joined78
  obtain ⟨V,vl,vh,vo⟩:=high77 f kcap U few0
  have cheap:(2:ℤ)*Fintype.card (uAQk.utV q (b+11))≤extraCost q b:=by
    unfold extraCost
    have h:=uAQk.u8F q (b+11) (hlo.trans (Nat.le_add_right _ _))
    push_cast at h
    exact h
  have mov:Travel (uAQk.utV q (b+11)) f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) V S P t
    1860 19589 wY (W77 g f U B+1860*(f.WF-1048574)) (260000000*q+1860*mixed q f.F) 14432 bonus:=by
    rw[←ge]
    exact uAQk.travel77 1642 le_rfl p wY _ 19589 14432 bonus L _ _ V (ubx.ugF _ _ _) hlo hhi nz ad
      (ge.symm ▸ sz) (by rw[BF64.card_ext3];decide) vl vh wt.2 rfl rfl rfl f.F P t f.slope.le f.invariant pa _
      (by have:=win.height;clear * - this;omega)
  obtain ⟨E,N,T,C,ss,cv,pr,total⟩:=link77 rfl gCert rfl rfl hq f win kcap (hi.trans (by decide))
    (by clear * - ex;omega) d red S P Az native gap U one B b bonus sub cap lift low roomS roomC _
    cheap t V vo mov pass
  refine ⟨E,N,T,C,ss,cv,pr,total.trans ?_⟩
  change 4579999999900000000*q+2097152*(42*q)≤4580000000000000000*q
  clear * - hq;omega
end ProximityPrize.SubmissionBinaryLower.GraphPrice77
