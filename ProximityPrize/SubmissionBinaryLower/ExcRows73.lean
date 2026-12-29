import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.PlainSharp60
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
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
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<= J+s) (hi:b<= m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv
open ub7.u3Z
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
private theorem u7J {x y u v W R C cheap paid tests:ℕ} {ct dt cost discount:ℤ}
  (h1:u<=2*x) (h2:2*y<= v) (h3:2*(cheap:ℤ)<= ct) (h4:(paid:ℤ)+discount<= dt)
  (h5:2*(tests:ℤ)<= cost)
  (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
  W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem wwL (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (460000000*q+2200*H)):ℤ)<= uky q H e β:=by
 have t:=wt5 e (β*2200) (460000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o d)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=weZ f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (Seeds (ucC f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 191 10789 (T+2200*H))) +
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 10789 (T+2200*H) 6390 9761) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2199 q (T-H) 10784) <
    Fintype.card (TotalSlots wY W 2200 q T 10789) +
     ∑ i,Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=weZ f U L t.natDegree B+11000*e
  have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
  have hd:1048575*10789<= W/\1048575*10784<= W-f.WF/\f.WF<= W:=by
   unfold W weZ ufJ A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*10789<= T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*10784<= T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f U i) (f.k i) =
     (Fintype.card (Seeds (ucC f U i) 2200 q T):ℤ) -
      Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
   have hd:ucC f U i<=7200:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(2200+2*ucC f U i)<= T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2199+2*(ucC f U i-f.k i))<= T-H+1:=by
    have:=Nat.sub_le (ucC f U i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f U i) 2200 q T hr1
   have b:=udb (ucC f U i-f.k i) 2199 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 2200 q T 10789 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 2199 q (T-H) 10784 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f U r.val=3791:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 191 10789 (T+2200*H))) =
     (regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):=by
   exact uvr 3791 2200 191 10789 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=>ucC f U r.val) hRcard hRdepth
  dsimp only
  rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
  have hlin:(linearDimension wY (W-f.WF) 2199 q (T-H) 10784 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
      slot q H (count f.k 0) U.card t.natDegree)+wee q o d+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (linearDimension wY W 2200 q T 10789 1:ℤ):=by
    rw[un7 f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 10784 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 2200 q T 10789 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at hpos
    dsimp only[T,H,W,exceptional,weZ] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[<-hcast] at hlin
  exact u7J hlow hhigh cheap rule (wwL q H e β) hlin
end uiv
end ProximityPrize.SubmissionBinaryLower.ueX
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem zw1 (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o d)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K-> Finset I) (deg:∀z∈S,(P z).natDegree<= wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<= S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=242000000)
  (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=21805000000)
  (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (weo f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 gain):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=weZ f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have hsize:T+2200*H+(10789+4*2200)*H< S.card:=by unfold T H;omega
  have joint (z:K) (hz:z∈S):U⊆Az z:=by
   intro i hi
   apply (agree z hz i).mpr
   rw[<-udz]
   exact p.force i hi z hz
  have edge:wY*(10789+4*2200)<= W+2200*(f.WF-(wY-1)):=by
   have hRegLo:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   unfold W weZ ufJ A48 wY
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=10789) (d:=6390)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
   (Subtype.val:R->I) (fun _=>191) (regular f) 191
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) U S P t p room
   (by rw[BF64.card_ext3];omega) hsize (by unfold H;omega) (by decide) (by decide)
   (high f) (zWe f U) mov rfl rfl rfl edge ready hsurp
  clear hsurp edge rule ready pass
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=460092400*q:=by
   intro j a
   have:T+2200*H<=460092400*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=24100000000:=by
   have h1:ubm Q wY+382*(regular f).card <=
     W+2200*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   have hRegLo:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   have rg:1330000<=(regular f).card:=by omega
   change W+2200*(f.WF-1048574)<=21805000000 at eff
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
  have hWint:(W:ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+12322*U.card+8800*t.natDegree+B:=by
   unfold W weZ ufJ A48
   omega
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=242000000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (7200:ℤ)+2200*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (12322:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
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
   have hfl:wY-1<= f.WF:=f.lower
   have hintW:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at hintW
   rw[hWint,show ((wY-1:ℕ):ℤ)=1048574 by decide] at hintW
   push_cast at hsumL ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<= count f.k 0:=by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
   have bb:=low z hz
   omega
  exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩
end
section
open ucb
theorem wij (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β)
  (Az:K-> Finset I) (deg:∀z∈S,(P z).natDegree<= wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<= S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=242000000)
  (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=21805000000)
  (mid:weo f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21980000000+4000*13000)
  (cap:weo f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22225000000+13028*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<= d/\d<=10010/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     g.Passage A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o (ub7.ufN.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (weo f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 gain):
   uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.ufN.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.ufN.ufI lite) 19589 q (ub7.ufN.height (d+1)))<= wee q 1 (ub7.ufN.ue2 lite d):=by
  simp only[wee,Nat.cast_one,mul_one,if_neg (by decide:¬(2:ℕ)<=1)]
  exact ub7.ufN.u1q lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000<= weo f U L t.natDegree B:=by
  have:=part f kcap
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.ufN.u7L (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
theorem jBo (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β)
  (Az:K-> Finset I) (deg:∀z∈S,(P z).natDegree<= wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<= S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=242000000)
  (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=21805000000)
  (mid:weo f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21980000000+4000*13000)
  (cap:weo f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22225000000+13028*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=4/\36<= d/\d<=10010/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     g.FVo A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o (ub7.ufN.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (weo f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 gain):
   uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit sz tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.ufN.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.ufN.ufI lite) 19589 q (ub7.ufN.height (d+1)) ⊕ ub7.Graph.qEi q d)<= wee q 4 (ub7.ufN.ue2 lite d):=by
  have c:=ub7.ufN.u1q lite q d hlo
  have rd:ub7.ufN.ue2 lite d=d:=by
    unfold ub7.ufN.ue2
    split_ifs<;>omega
  rw[Fintype.card_sum,rd]
  simp only[ub7.Graph.qEi,Fintype.card_prod,Fintype.card_fin,wee,if_pos (by decide:(2:ℕ)<=4)]
  rw[rd] at c
  push_cast
  linarith only[c]
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000<= weo f U L t.natDegree B:=by
  have:=part f kcap
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.ufN.uAen (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end uiv
end ProximityPrize.SubmissionBinaryLower.ueX
end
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
namespace udl.Exc73
section
noncomputable def uhu {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476820
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+392*(uhu f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then 4765
 else 5669
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 196 else if i∈uhu f then 196 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*localMoment m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2199)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0 +
 (n₁:ℤ)*uc6 q T H 4569 1 +
 (nₑ:ℤ)*uc6 q T H 4765 2 +
 (nᵣ:ℤ)*uc6 q T H 4765 2 +
 (n₃:ℤ)*uc6 q T H 5669 3 +
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 4569 1)
theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f U i) (f.k i) =
   (if i∈s0 then uc6 q T H 0 0 else 0) +
   (if i∈s1 then uc6 q T H 4569 1 else 0) +
   (if i∈s2e then uc6 q T H 4765 2 else 0) +
   (if i∈s2r then uc6 q T H 4765 2 else 0) +
   (if i∈s3 then uc6 q T H 5669 3 else 0) +
   (if i∈U then uc6 q T H 0 1-uc6 q T H 4569 1 else 0):=by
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
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i<=3) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<= Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (392:ℤ) else 0) +
    (if i∈uhu f then (392:ℤ) else 0) +
    (if i∈three f then (2200:ℤ) else 0) +
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0) +
    (if i∈U then (10384:ℤ) else 0):=by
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
 have hsum:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   392*((regular f).card:ℤ)+392*((uhu f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ) +
   6262*((Az.filter fun i=>f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold ufJ A48 at *
 omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=22337/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q)/\
  ubm Q wY<=24500000000/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000)
def wtv (q:ℕ):CapWitness:=
 ⟨true,1490,9116270974,172,95,428150,15301265700,(if q=1 then 24415439522 else 41181341500),0,0⟩
open ucb
theorem qaU {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 4569 22337 (260092400*q) 24500000000 390000000
   (wtv q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48<= ubx.A:=by decide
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
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def wee (q o d:ℕ):ℤ:=
 (q:ℤ)*(0x8b0d9f584f43280*o+0x8c3d157172cb80*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*0x2e88baba7cca2a8-q*0x6754ab415fcd861e9e)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*0x2e7a8a24e123a0b-q*0x672b5e64717710acd0)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
  nₑ*(939232*((T:ℤ)+1)+12070166766*H)+slot q H n₀ M dt)-wee q o d
end
section
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem u1k (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  {β:ℕ} (bl:β<=1) (tight:β=0-> p.tight=true):
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(260000000*q+2200*mixed q f.F+1)
   <= slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have le:p.E.natDegree<= t.natDegree:=by omega
 have cap:(Fintype.card (ub7.Fixed.upc p.tight 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=76761722*t.natDegree:=by
  rcases (show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.VXT _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.zmn 2200 13537 t.natDegree) by rfl,
    ub7.Fixed.qol]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.VXT _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)<=260000000*q+2200*mixed q f.F+1 by positivity)
 unfold ub7.wfu.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,zGW,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)<= t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1100^2*((260000000:ℤ)*q+24537*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def weZ (U:Finset I) (L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def weo (U:Finset I) (L dt B:ℕ):=weZ f U L dt B +2200*(f.WF-1048574)
end
end
open ub7.ulB
section
def uky (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(260000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(260000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*ula q H M dt β-uky q H e β
def ugR (t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 31728571968695+120384519*n₃+8807519647*o+555162605*d <
 100000000*t+138041932*n₀+129266907*n₁+511442709*L+217246502*M+148387888*dt+81674*B+2298235*E+
  (if β=0 then 176774920*e+12129838*dt+32373060*M else 159070331*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<= H) (hi:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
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
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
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
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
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
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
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
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+392*nₑ+6262*L+2200*n₃+10384*M+8800*dt+B)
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
def wiG (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)
   + ula q (mixed q f.F) U.card t.natDegree β <=
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F)
  (nₑ:ℕ) (cnt:nₑ=(uhu f).card) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β nₑ):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*nₑ+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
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
end udl.Exc73
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7
theorem qK1 (F G:ContactPoly (Polynomial K)) (S:Finset K) (W H e β:ℕ)
  (r:Ready F S H e β)
  (gs:G.natDegree<=1860) (gw:wdeg 1048575 G<= W+9300*e)
  (wc:ubm (F.resultant G 1 1860) 1048575<= W+1860*H)
  (z:K) (hz:z∈S) (P:K[X]) (pd:P.natDegree<=1048575)
  (onF:evalContact (ubu F z) P=0):
  (evalContact (ubu G z) P).natDegree<= W:=by
 by_cases zero:e=0
 ·rw[zero,mul_zero,add_zero] at gw
  exact uy6 _ _ (by decide) _ _ pd
   (urK.uzR _ _ _ gw z)
 have ep:0< e:=by omega
 have p:=r z hz ep
 have c:=zw5 _ z _ _ wc
 rw[wmJ] at c
 have d:=qa4 _ _ _ _ pd c
 obtain ⟨hn,hd⟩:=qgR _ _ _ _ _ pd ep p.hn p.hd p.hc
 by_cases n:evalContact (ubu G z) P=0
 ·rw[n,natDegree_zero];exact Nat.zero_le _
 rw[uzM (ubu F z) (ubu G z) P 1860 p.slope (natDegree_map_le.trans gs) onF,
  natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
 omega
end
end ProximityPrize.SubmissionBinaryLower.ub7.ulB
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.ub7.u3ZH
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ulB hiding height index Rows wwU wt5 zcV wl5 wwx truncate raising wwS check row_zero ztU
section
def height (e extra k:ℕ):ℕ:=
 if k<=12149 then 4650*e else ((97945+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 19590,Fin (height e extra k)) × Fin (top+1)
private def ant (e extra k:ℤ):=(2*(97949+extra)-5*(k-1))*k*e
theorem wwU (e extra:ℕ):
  2*(∑k∈Finset.range 19590,height e extra k)<=(147593790+1860*extra)*e:=by
 have p: ∑k∈Finset.range 12150,height e extra k=12150*(4650*e):=by
  calc
   _ = ∑ _k∈Finset.range 12150,4650*e:=by
     refine Finset.sum_congr rfl fun k hk=>?_
     rw[Finset.mem_range] at hk
     simp[height,show k<=12149 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 12150 19590,(height e extra k:ℤ)) <=
   ant e extra (19590:ℕ)-ant e extra (12150:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 12150<=19590 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk=>?_
  rw[Finset.mem_Ico] at hk
  have d:8*(height e extra k)<=(97945+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases ze:e=0
   ·simp[ze]
   omega
  have fit:5*k<=97945+extra:=by omega
  zify [fit] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 12150<=19590 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
theorem wt5 (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((147593790+1860*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (wwU e extra)
theorem zcV (e extra E H k a:ℕ)
  (lo:1048575*k<= E)
  (nz:E< a+1048575*k)
  (even:(a+H*k)%2=0)
  (cap:a+1048575*k<= E+9300*e)
  (tilt:12149< k->4*(a+1048575*k)<=4*E+(97945+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 ·unfold height
  split
  ·omega
  specialize tilt (by omega)
  omega
 ·unfold index
  simp only
  omega
end
section
omit [CharP K 2]
def wl5 (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<1860-> ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0/\
  C u*Q=h^(1860-L)*P+R/\P.natDegree<=12149+extra+4*L/\
  Cap D B R/\B+(L+1)*e<= u.natDegree+E+21449*e
theorem wwx (h Q:K[X][X]) (w e H E k a extra:ℕ)
  (ep:0< e) (corner:Corner Q w (w+e) k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
  (tc:wl5 h Q (w+e) E e extra)
  (kb:k<=19589) (cap:a+(w+e)*k<= E+21449*e):
  4*(a+w*k)<=4*E+(97945+extra-5*k)*e:=by
 let σ:=E+21449*e-(a+(w+e)*k)
 have high:k*e<=19589*e:=Nat.mul_le_mul_right _ kb
 have eq:σ+(a+w*k)+k*e=E+21449*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have sum:k*e<=(12149+extra)*e+4*σ:=by
  by_cases big:1860*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have ll:L<1860:=(Nat.div_lt_iff_lt_mul ep).mpr (by omega)
  have em:L*e<=σ:=Nat.div_mul_le_self _ _
  have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
  obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=tc L ll
  have pw:(h^(1860-L)).coeff 0=(h.coeff 0)^(1860-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have hn':(h^(1860-L)).coeff 0≠0:=by
   rw[pw]
   exact pow_ne_zero _ hn
  have hd':((h^(1860-L)).coeff 0).natDegree=(1860-L)*H:=by
   rw[pw,natDegree_pow,hd]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have kk:=uAu5 _ _ Q _ u _ _ _ B _ _ corner hn' hd' (hc.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (kk.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 97945,add_mul 12149] at *
 omega
end
section
private def Part (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<= J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private theorem wq7 {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private theorem znc {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I-> K[X][X]}
  (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact wq7
 | @insert i S hn ih=>
  obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
  refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private theorem castcap (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<- C_eq_natCast]
 apply Cap.const
 rw[<- C_eq_natCast,natDegree_C]
private theorem castdeg (m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[<- C_eq_natCast,natDegree_C]
private theorem lowDegree {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
  (gs:g.natDegree+j<= J) (dd:δ.natDegree<=5+β) (ad:A.natDegree<=1+β)
  (hd:h.natDegree<=4) (js:j<= s) (lj:l<= j) (ll:l<= L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<= J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ ad))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ dd))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[castdeg,add_zero]
 refine (Nat.add_le_add b (natDegree_pow_le_of_le _ hd)).trans ?_
 have βb:=Nat.mul_le_mul_right β js
 zify [lj,ll] at gs βb ⊢
 linarith only[gs,βb]
private theorem zyF {W D B H U e s j l L:ℕ}
  (de:e<= D-1) (js:j<= s) (lj:l<= j) (ll:L< l) (gb:B+j*(D-1)<= W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H <=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e ll
 zify [js,lj,de] at b gb ⊢
 linarith only[b,gb]
private theorem zvA {f h g:K[X][X]} {W D H e s j J β L:ℕ}
  (t:Shift f h D H e β)
  (hc:Cap D H h) (hd:h.natDegree<=4) (de:e<= D-1) (js:j<= s) (ls:L<= s)
  (gs:g.natDegree+j<= J) (gb:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<= W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel js]]
  ring
 rw[form,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply znc
 intro l hl
 have lj:l<= j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases ll:l<= L
 ·refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    lowDegree gs t.dd t.ad hd js lj ll,Cap.zero⟩
  have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[cp];ring
 ·by_cases gz:g=0
  ·simp only[gz,mul_zero,zero_mul];exact wq7
  have ww:j*(D-1)<= W:=by
   have c:=gb g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr gz)
   omega
  have gc:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (gb i hi)
  refine ⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul gc).mul
   (((t.dc.pow l).mul ((t.ac.mul hc).pow (j-l))).mul (castcap D (j.choose l)))).mul (hc.pow (s-j))
  exact z.mono (zyF de js lj (by omega) (by omega))
end
theorem truncate (F G:K[X][X][X]) (W H e β:ℕ)
  (t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (hc:Cap (1048575+e) H (F.coeff 1)) (hd:(F.coeff 1).natDegree<=4)
  (gw:wdeg (1048575+e) G<= W+21449*e)
  (gt:totalDegree G<=12149):
  wl5 (F.coeff 1) (F.resultant G 1 1860) (1048575+e) (W+1860*H) e (β*1860):=by
 intro L l
 let B:=W+21449*e+1860*H+1860*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 1860 12149 B β L
   (C (t.u^1860)*(F.resultant G 1 1860)):=by
  rw[unr,Finset.mul_sum]
  apply znc
  intro j hj
  by_cases nz:G.coeff j=0
  ·simp only[nz,zero_mul,mul_zero];exact wq7
  refine zvA t hc hd (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
   (u5n (upw.mp gt) j nz) ?_
  intro i hi
  rw[mul_comm (1048575+e) i]
  exact (ug4 _ _ _).mp gw j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
 obtain ⟨P,R,eq,pd,rc⟩:=p
 refine ⟨t.u^1860,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=1860*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
omit [CharP K 2] in
theorem raising (G:K[X][X][X]) (W e:ℕ)
  (gw:wdeg 1048575 G<= W+9300*e) (gt:totalDegree G<=12149):
  wdeg (1048575+e) G<= W+21449*e:=by
 apply (ug4 _ _ _).mpr
 intro l j a n
 have nz:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at nz
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero nz) _).trans
  (u5n (upw.mp gt) l k)
 have w:=(ug4 _ _ _).mp gw l j a n
 have high:=Nat.mul_le_mul_right e d
 rw[add_mul] at high
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have base:a+j*1048575+l*1048574<= W+9300*e:=w
 clear*-base high
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base high
 rw[add_assoc W,<-add_mul 9300] at h
 convert h using 1
 ac_rfl
private theorem FuQ (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
  (lo:1048575*19589<= W+1860*H) (ep:0< e)
  (p:Roof F H e β)
  (old:Cap 1048575 (W+1860*H+9300*e) R)
  (qd:R.natDegree<=19589)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*1860) k),(R.coeff k).coeff
   (index (W+1860*H) H k j)=0)
  (fresh:Cap (1048575+e) (W+1860*H+21449*e) R)
  (tc:wl5 (F.coeff 1) R (1048575+e) (W+1860*H) e (β*1860)):
  Cap 1048575 (W+1860*H) R:=by
 by_contra bad
 obtain ⟨k,a,c,n,_⟩:=zAQ R _ _ _ ep bad
 have kb:=(le_natDegree_of_ne_zero c.nz).trans qd
 have cap:=old k c.nz
 have alt:=fresh k c.nz
 rw[c.deg] at cap alt
 have even:=parity _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 flow0
 have top:=wwx _ R _ _ _ _ _ _ _ ep c p.hn p.hd p.hc tc kb alt
 obtain ⟨j,eq⟩:=zcV e (β*1860) (W+1860*H) H k a (by omega) n even cap (fun _=>top)
 have zz:(R.coeff k).coeff (index (W+1860*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at zz
 exact leadingCoeff_ne_zero.mpr c.nz zz
theorem wwS (F G:K[X][X][X]) (W H e β:ℕ)
  (lo:1048575*19589<= W+1860*H) (ep:0< e)
  (p:Roof F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 1860)
  (gw:wdeg 1048575 G<= W+9300*e) (gt:totalDegree G<=12149)
  (old:Cap 1048575 (W+1860*H+9300*e) R)
  (qd:R.natDegree<=19589)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*1860) k),(R.coeff k).coeff
   (index (W+1860*H) H k j)=0):
  Cap 1048575 (W+1860*H) R:=by
 have w:=raising G W e gw gt
 have fresh:Cap (1048575+e) (W+1860*H+21449*e) R:=by
  apply Cap.zwS
  have d:=uu4 F G (1048575+e) _ _ 1 1860 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[eq]
  omega
 obtain ⟨t⟩:=p.shift
 refine FuQ F R W H e β lo ep p old qd flow0 z fresh ?_
 rw[eq]
 exact truncate F G W H e β t p.hc p.hy w gt
end
section
def check (E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*1860) top-> K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (z:K) (k:Fin 19590) (j:Fin (height e (β*1860) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<= top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[wjN,coeff_map,t,map_zero]
end
theorem ztU (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
  (lo:1048575*19589<= W+1860*H) (m:many F H e β top)
  (lf:F.natDegree<=1) (df:contactDeriv F=0)
  (gs:G.natDegree<=1860) (dg:contactDeriv G=0)
  (gw:wdeg 1048575 G<= W+9300*e) (gt:totalDegree G<=12149)
  (Q:Tri K) (eq:Q=F.resultant G 1 1860)
  (qd:Q.natDegree<=19589)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (old:ubm Q 1048575<= W+1860*H+9300*e)
  (test:check (W+1860*H) H e β top Q=0):
  ubm Q 1048575<= W+1860*H:=by
 by_cases zero:e=0
 ·simpa only [zero,mul_zero,add_zero] using old
 obtain ⟨S,sz,g⟩:=m.resolve_left zero
 refine zBz Q S _ _ _ sz zz ?_
 intro z hz
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=zw5 Q z _ _ old
 have b:(specialize Q z).natDegree<=19589:=natDegree_map_le.trans qd
 have f:=zn1 F G 1860 lf gs df dg (by decide) z
 rw[<-eq] at f
 exact wwS (ubu F z) (ubu G z) W H e β lo (by omega) (g z hz)
  (specialize Q z) (by rw[eq,wmJ])
  (urK.uzR _ _ _ gw z) (zBC G z _ gt) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.u3ZH
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3ZH
open ulB (Ready)
open Polynomial ubi ubw ucq
section
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι-> K[X]} {k:ι->ℕ} {U:Finset ι}
  {S:Finset K} {P:K-> K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace wfu
variable (p:wfu F x y k U S P t H)
set_option maxHeartbeats 2000000 in
theorem uBOuH [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K->ℕ) (h:ℕ)
  (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w) (lf:F.natDegree<=1) (df:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hy:∀i,(y i).natDegree<= q) (hf:mixed q F<= H)
  (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  (ww:w=1048575) (ss:s=1860) (jj:J=12149)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β):
  ∃A:Global K w (W+9300*e) s q T→ₗ[K] (Rows e (β*1860) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b-> K),
   ∀u:Global K w (W+9300*e) s q T,totalDegree (source q T u)<= J->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<= J+4*s->
   (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h)->
   A u=0->wpF F (source q T u) x y k U S P t s d b/\Moved x S P t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
 let c:Tri K→ₗ[K] (Rows e (β*1860) (T+s*H)-> K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av at₁)).comp (raw F w (W+9300*e) s q T),?_⟩
 intro u td qn qd ord tests
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tc,tx⟩:=wrI c (stack av at₁) Q tests
 obtain ⟨tv,tt⟩:=wrI av at₁ Q tx
 obtain ⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=ubo.uv9 F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:ubm Q w<= W+s*(WF-(w-1)):=by
  have old:ubm Q w<= W+s*(WF-(w-1))+9300*e:=by
   rw[add_right_comm]
   simpa only [one_mul] using uu4 F G w WF (W+9300*e) 1 s fweight gw (by simpa using hwf)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact ztU F G W (WF-(1048575-1)) e β (T+1860*H) lo m lf df gs dg gw td Q rfl qd zz old tc
 refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
 intro j
 by_cases hj:Q.coeff j=0
 ·simp[hj]
 exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans h)
end wfu
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end UnitClearShape68
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Fixed
theorem FkR (f:ℕ->ℕ) (n k r a:ℕ) (size:8*n+k=7425) (bound:∀j∈Finset.range 19590,f j<=3720)
  (start:∀i<12165,f i=0)
  (mid:∀i<8*n,f (12165+i)=r*(i/8+1))
  (last:∀i< k,f (12165+(8*n+i))=a):
  (∑i∈Finset.range 19590,(3720-f i))+r*(4*n*(n+1))+k*a=19590*3720:=by
 have eq:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=12165+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 12165) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-uApl,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,<-eq,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 19590,(3720:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem Vd1 (d l:ℕ) (le:l<= d):
  Fintype.card (uru 1860 12149 d l)=56309640*(d-l)+53146584*l:=by
 have lo:(∑i∈Finset.range 19590,(3720-zqh 1860 12149 i))=56309640:=by
  have:=FkR (zqh 1860 12149) 743 1481 5 3720 (by decide)
   (by intros;unfold zqh wk4;omega)
   (by intros;unfold zqh wk4;omega) (by intros;unfold zqh wk4;omega)
   (by intros;unfold zqh wk4;omega)
  exact (show ∀u:ℕ,u+5*(4*743*(743+1))+1481*3720=19590*3720->u=56309640 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 19590,(3720-zqg 1860 12149 i))=53146584:=by
  have:=FkR (zqg 1860 12149) 531 3177 7 3720 (by decide)
   (by intros;unfold zqg wk4;omega)
   (by intros;unfold zqg wk4;omega) (by intros;unfold zqg wk4;omega)
   (by intros;unfold zqg wk4;omega)
  exact (show ∀u:ℕ,u+7*(4*531*(531+1))+3177*3720=19590*3720->u=53146584 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*1860*d-u6i 1860 12149 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-lo,<-hi,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f u6i
 have E:zqh 1860 12149 i<= zqg 1860 12149 i/\zqg 1860 12149 i<=3720:=by
  unfold zqh zqg wk4;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*1860=3720 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
theorem uAr3H (d:ℕ):Fintype.card (zmn 1860 12149 d)=57490164*d:=by
 unfold zmn
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,<-Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*1860-urf 1860 12149 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (12150+(6324+(3+1113))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 12150,f k)=12150*3720:=by
  calc
   _ = ∑_∈Finset.range 12150,3720:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have mid3:(∑k∈Finset.range 3,f (12150+(6324+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1113,f (12150+(6324+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f urf uwe;omega
 have rest:(∑k∈Finset.range 6324,(f (12150+k)+(k+1)/2+(k+1-1876)/8))=6324*3720:=by
  calc
   _ = ∑_∈Finset.range 6324,3720:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 6324,(k+1-1876)/8)+3*556=4*556*556:=by
  rw[show 6324=1876+8*556 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 1876)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,1876+k+1-1876=k+1 by intro k;omega]
  exact uAuJ 556
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
 have tt:(∑k∈Finset.range 6324,(k+1)/2)=3162*3162:=xc0 3162
 omega
end Fixed
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitCountShape68
section ProofsExcRows73
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace uAQl
section
def height (d k:ℕ):ℕ:=
 if k<2768 then
  (24401000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
 else if k<10776 then
  (24301000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
 else
  (24510000000+260114800*d+210000000-1048575*k-2094152*(15776-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 22338,charge d k<=0x253fcf446e6a0e8+0x25eef40de1c4e8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24510000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24301000002+260114800*(d:ℤ)+210000000-2049000*15776
 have t1:=chunk d 4600 8800 5 (-23000) 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 10776 0 21000 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 22337 q (height d)
theorem price (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (Rows q d)<= q*(0x4a7f9e88dcd41d0+0x4bdde81bc389d0*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 22338,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji (d k:ℕ):ℤ:=(8880-free 2200 1776 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8880-free 2200 1776 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 22338,uji d k<=0x3a1fc026478e594+0x461e8ab8b965c0*(d:ℤ):=by
 have z: ∑ k∈Finset.range 1696,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8880-free 2200 1776 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24510000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24401000002+260114800*(d:ℤ)+210000000-2049000*15776
 let g:ℤ:=24301000002+260114800*(d:ℤ)+210000000-2049000*15776
 have t0:=uoq d 1696 2768 5 (-8480) 1000425 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uoq d 2768 8800 5 (-8480) 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uoq d 8800 10776 0 35520 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uoq d 10776 15776 0 35520 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uoq d 15776 22338 0 35520 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 1696<=2768 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev utV (q d:ℕ):=rows 2200 1776 22337 q (height d)
theorem u8F (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (utV q d)<= q*(0x743f804c8f1cb28+0x8c3d157172cb80*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 22338,(8880-free 2200 1776 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
end
section
def uop (d k:ℕ):ℤ:=(10240-free 2200 2048 k:ℕ)*(height d k:ℤ)
theorem uxu (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(10240-free 2200 2048 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,uop d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uop
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem uAmy (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 22338,uop d k<=0x404132e27bb3940+0x536ea567432000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 608,uop d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:10240-free 2200 2048 k=0:=by unfold free;omega
  simp[uop,e]
 let e:ℤ:=24510000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24401000002+260114800*(d:ℤ)+210000000-2049000*15776
 let g:ℤ:=24301000002+260114800*(d:ℤ)+210000000-2049000*15776
 have t0:=uxu d 608 2768 5 (-3040) 1000425 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uxu d 2768 8800 5 (-3040) 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uxu d 8800 10776 0 40960 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uxu d 10776 15776 0 40960 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uxu d 15776 22338 0 40960 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uop d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 608<=2768 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev u6B (q d:ℕ):=rows 2200 2048 22337 q (height d)
theorem uAka (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (u6B q d)<= q*(0x808265c4f767280+0xa6dd4ace864000*(d:ℤ)):=by
 have E:Fintype.card (u6B q d)=(∑ k∈Finset.range 22338,(10240-free 2200 2048 k)*height d k)*q:=by
  unfold u6B rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (uAmy d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uop at h
 linarith only[h]
def ue2 (lite:Bool) (d:ℕ):ℕ:=
 if d=0 then 0 else if lite then (660427630*d+555046127)/555046128 else d
noncomputable def ufI (lite:Bool):ℕ:=if lite then 2048 else 1776
end
section
theorem u1q (lite:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI lite) 22337 q (height (d+1)))<=
   q*(0x8b0d9f584f43280+0x8c3d157172cb80*(ue2 lite d:ℤ)):=by
 cases lite
 ·apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (uAka q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true,if_neg (show d≠0 by omega)]
  omega
private theorem ups (x a b u m W C:ℕ) (ax:a<=x) (xb:x<=b)
  (ha:a*m+W<=C+a*u) (hb:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
 ·have hh:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m ax
  have hu:=Nat.mul_le_mul_right u ax
  omega
 ·have hh:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m xb
  have hu:=Nat.mul_le_mul_right u xb
  omega
theorem u7L (a:ℕ) (al:a<=2048) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι-> K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<= q)
  (lo:36<= d) (hi:d<=10010) (nz:A≠0) (ad:A.natDegree<=371107)
  (sz:100000000000<= g.S.card) (room:0x38d7ea4c68000<= Fintype.card K)
  (hd:W+15776*2097152<=24650000000+690000000+15776*13000+15776*U.card)
  (hm:W+5000*2097152<=24200000000+380000000+5000*13000+5000*U.card)
  (low:1940000<= U.card) (hiU:U.card<=2097152) (wc:W<=24330000000+75000000)
  (hw:w=1048575) (jh:j=22337) (hh:h=15738)
  (F:ContactPoly (Polynomial K)) (P:K-> K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  Travel (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 260114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15738-k<=15776 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15776-k) low
 have loss:(15776-k)*U.card <= (15738-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (15776-k) 5000 15776 U.card 2049000 W (24790000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2049000] at e
  omega
 split
 ·have e:=ups (15776-k) 5000 13008 U.card 2049000 W (24690000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2049000] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 W (24330000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear*-wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
end
end uAQl
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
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
def height (d k:ℕ):ℕ:=
 (22500000000+260114800*d-1048575*k-1991711*(14432-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 1860 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 1860 1050 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 19590,charge d k<=0x1deecf7df1fb252+9729577836825000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 3240,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 1860 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=22500000002+260114800*(d:ℤ)
 let f:ℤ:=e-1991711*14432
 have t1:=chunk d 3240 7440 5 (-16200) 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t2:=chunk d 7440 14432 0 21000 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t3:=chunk d 14432 19590 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 14432<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 7440<=14432 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 3240<=7440 by decide),z]
 unfold ant at t1 t2 t3
 dsimp[e,f] at t1 t2 t3
 linarith only[t1,t2,t3]
end
section
abbrev Rows (q d:ℕ):=rows 1860 1050 19589 q (height d)
theorem price (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (Rows q d)<= q*(0x3bdd9efbe3f64a4+0x4521ffbd8e9350*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5250-free 1860 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji (d k:ℕ):ℤ:=(8210-free 1860 1642 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 1860 1642 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 19590,uji d k<=0x2bfd5acc28107a2+0x3a8bf86730a2e8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 872,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8210-free 1860 1642 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=22500000002+260114800*(d:ℤ)
 let f:ℤ:=e-1991711*14432
 have t1:=uoq d 872 7440 5 (-4360) 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t2:=uoq d 7440 14432 0 32840 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t3:=uoq d 14432 19590 0 32840 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 14432<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 7440<=14432 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 872<=7440 by decide),z]
 unfold ant at t1 t2 t3
 dsimp[e,f] at t1 t2 t3
 linarith only[t1,t2,t3]
end
section
abbrev utV (q d:ℕ):=rows 1860 1642 19589 q (height d)
theorem u8F (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (utV q d)<= q*(0x57fab5985020f44+0x7517f0ce6145d0*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19590,(8210-free 1860 1642 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
def ue2 (lite:Bool) (d:ℕ):ℕ:=
 if lite then d else if d=0 then 0 else d
noncomputable def ufI (lite:Bool):ℕ:=if lite then 1050 else 1642
end
section
theorem u1q (lite:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 1860 (ufI lite) 19589 q (height (d+1)))<=
   q*(0x5f4c34a53635514+0x7517f0ce6145d0*(ue2 lite d:ℤ)):=by
 cases lite
 ·apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (price q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true]
  omega
theorem u7L (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι-> K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<= q)
  (lo:36<= d) (hi:d<=10010) (nz:A≠0) (ad:A.natDegree<=371107)
  (sz:100000000000<= g.S.card) (room:0x38d7ea4c68000<= Fintype.card K)
  (low:1991711<= U.card) (hiU:U.card<=2097152) (wc:W<=22500000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=14432)
  (F:ContactPoly (Polynomial K)) (P:K-> K[X]) (t:K[X])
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
 rw[mul_comm _ 1991711] at n
 unfold height
 omega
end
end uAQk
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end ProofsExcRows73
section ProofsExcCapture73
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial udC ueF ubw
variable {K:Type} [Field K] [CharP K 2]
private theorem uATn (n:ℕ) (h:n<=5):
  Bounds ((Polynomial.X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (Polynomial.X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem uA0D {A:Type*} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<= q)
  (orders primaryOrder:I->ℕ) (reg:R-> I) (bad:B-> I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (total:totalDegree F=5)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Fibre K) (db:B->ℕ)
  (hd:∀ i,db i<= JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀ i,evalXAt (F.coeff 1) (x (bad i))=0)
  (extra:Global K w W s q T→ₗ[K] (A-> K))
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+Fintype.card A+
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J)+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)):
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<= J/\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j-> j<= J+4*s->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u))/\extra u=0:=by
 classical
 let U:=TotalSlots w W s q T J-> K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db-> K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)-> ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)-> K):=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j =>LinearMap.pi fun t =>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i):=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth-> K):=
  LinearMap.pi fun r =>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod (extra.comp sourceRead)))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0-> out u=0-> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (udH.extend w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) eq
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
 have sz:
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)-> ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)-> K)×((ud2 B s JB T H exceptionalDepth-> K)×(A-> K))))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-5)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)-> ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)-> K)×((ud2 B s JB T H exceptionalDepth-> K)×(A-> K))))+
    Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
     (J-totalDegree F)-> K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAAh rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAWX F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 refine ⟨U',v,slope ▸ proper,u5o hw0 u,?_,?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p =>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=
   (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl hJB le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p =>p.2.2.2) zero
end ProximityPrize.SubmissionBinaryLower.udj
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem uArv {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}
  (hw:1< w) (hs:1<= s)
  (x:I↪K) (y:I-> K[X]) (reg:R-> I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (ex:E-> I)
  (mark: ∀ i,b i≠0->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ j:E,ex j=i/\depth=b i))
  (kbad:∀j:E,k (ex j)=2)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (_fweight:wdeg w F<= WF) (_hwf:w-1<= WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w (W+11000*e) s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<= J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<= J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->Fibre K)
  (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K)^3*L j)
  (exTests:∀j:E,remainderConditions (localized (x (ex j)) (y (ex j)) fc)
    ((X:Fibre K)^3) (L j) depth (localSource (x (ex j)) (y (ex j)) u))
  (U:Finset I) (S:Finset K) (P₀:K-> K[X]) (t:K[X])
  (p:wfu F x y k U S P₀ t H)
  (ww:w=1048575) (ss:s=2200) (r:Ready F S (WF-(w-1)) e β)
  (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))->
    wpF F (source q T u) x y k U S P₀ t s d d1/\Moved x S P₀ t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s/\
   excluded.card<= Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
   ∀ z∉excluded,z∈S-> ∀ (fits:Finset I),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 obtain ⟨fp,mv,wc⟩:=law ordR
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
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
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.uAVn F _ _ (regF r) (regForm r))
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have loss:excluded.card<= Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<= J+4*s:=by
  change Q.natDegree<= J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1)):=by
  have h:ubm Q w<= W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i fhn
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i):=by
   apply (ordGE_iff proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (ordR i)
  omega
 ·intro z hz zS fits pd onF agree unitfit load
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
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((agree i).mpr eq)
   rcases mark i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depth=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-dep]
    exact u9N.uATK (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depth (L j) (exForm j) (exTests j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.uAWl F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(evalContact (ubu G z) P).natDegree<= W:=by
   subst w s
   exact qBJ F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have miss (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   rcases mark i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=kbad r;rw[hr,hk] at this;contradiction
   have h:=kreg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF vanish
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4650
local notation (priority:=high) "X" =>Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem FWh {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}
  (hw:1< w) (hs:1<= s)
  (x:I↪K) (y:I-> K[X]) (reg:R-> I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (ex:E-> I)
  (mark: ∀ i,b i≠0->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ j:E,ex j=i/\depth=b i))
  (kbad:∀j:E,k (ex j)=2)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (_fweight:wdeg w F<= WF) (_hwf:w-1<= WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w (W+9300*e) s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<= J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<= J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->Fibre K)
  (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K)^3*L j)
  (exTests:∀j:E,remainderConditions (localized (x (ex j)) (y (ex j)) fc)
    ((X:Fibre K)^3) (L j) depth (localSource (x (ex j)) (y (ex j)) u))
  (U:Finset I) (S:Finset K) (P₀:K-> K[X]) (t:K[X])
  (p:wfu F x y k U S P₀ t H)
  (ww:w=1048575) (ss:s=1860) (r:Ready F S (WF-(w-1)) e β)
  (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))->
    wpF F (source q T u) x y k U S P₀ t s d d1/\Moved x S P₀ t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s/\
   excluded.card<= Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
   ∀ z∉excluded,z∈S-> ∀ (fits:Finset I),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 obtain ⟨fp,mv,wc⟩:=law ordR
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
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
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.uAVn F _ _ (regF r) (regForm r))
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have loss:excluded.card<= Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<= J+4*s:=by
  change Q.natDegree<= J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1)):=by
  have h:ubm Q w<= W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i fhn
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i):=by
   apply (ordGE_iff proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (ordR i)
  omega
 ·intro z hz zS fits pd onF agree unitfit load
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
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((agree i).mpr eq)
   rcases mark i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depth=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-dep]
    exact u9N.uATK (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depth (L j) (exForm j) (exTests j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.uAWl F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(evalContact (ubu G z) P).natDegree<= W:=by
   subst w s
   exact qK1 F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have miss (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   rcases mark i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=kbad r;rw[hr,hk] at this;contradiction
   have h:=kreg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF vanish
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB ukL ueF
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem uBXF
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<= s) (hH:H<= T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<= q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
  (marks: ∀ i,b i≠0-> (∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\extra=b i))
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E'->Fibre K')
  (exForm:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K')^3*L j)
  (hLne:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
  (bad0:∀j:E',evalXAt (F.coeff 1) (x (ex j))=0)
  (cap:(W+11000*e)/(w-1)<=JB) (bj:2<=JB)
  (U:Finset I') (S:Finset K') (P₀:K'-> K'[X]) (t:K'[X])
  (p:wfu F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<= resultantOrder (m i) (k i) s)
  (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ud2 E' s JB T H (fun _=>extra)) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<= Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,z∈S-> ∀ (Az:Finset I'),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 obtain ⟨e,law⟩:=p.uBOt w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,er,ez⟩:=udj.uA0D hw hs hH cap x y hy k m reg
  ex br (fun _=>extra) fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  (fun _=>(X:Fibre K')^3) L (fun _=>2) (fun _=>bj) hLne
  (fun _=>uATn 3 (by decide)) hL bad0 e surplus
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine uArv (W:=W) hw hs x y reg R₀ extra k m b br cover ex marks kbad
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re L exForm er U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3ZH
open ulB (Ready)
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem uBXH
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<= s) (hH:H<= T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<= q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
  (marks: ∀ i,b i≠0-> (∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\extra=b i))
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E'->Fibre K')
  (exForm:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K')^3*L j)
  (hLne:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
  (bad0:∀j:E',evalXAt (F.coeff 1) (x (ex j))=0)
  (cap:(W+9300*e)/(w-1)<=JB) (bj:2<=JB)
  (U:Finset I') (S:Finset K') (P₀:K'-> K'[X]) (t:K'[X])
  (p:wfu F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<= resultantOrder (m i) (k i) s)
  (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=1860) (jj:J=12149)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ud2 E' s JB T H (fun _=>extra)) +
    Fintype.card (Rows e (β*1860) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+9300*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+9300*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<= J+4*s/\
   E.card<= Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,z∈S-> ∀ (Az:Finset I'),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 obtain ⟨e,law⟩:=p.uBOuH w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,er,ez⟩:=udj.uA0D hw hs hH cap x y hy k m reg
  ex br (fun _=>extra) fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  (fun _=>(X:Fibre K')^3) L (fun _=>2) (fun _=>bj) hLne
  (fun _=>uATn 3 (by decide)) hL bad0 e surplus
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine FWh (W:=W) hw hs x y reg R₀ extra k m b br cover ex marks kbad
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re L exForm er U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end ProofsExcCapture73
end
