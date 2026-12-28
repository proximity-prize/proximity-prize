import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.Line60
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
namespace udl
open ub7.ulB
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
private theorem u7J {x y u v W R C cheap paid tests:ℕ} {ct dt cost discount:ℤ}
  (h1:u<=2*x) (h2:2*y<= v) (h3:2*(cheap:ℤ)<= ct) (h4:(paid:ℤ)+discount<= dt)
  (h5:2*(tests:ℤ)<= cost)
  (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
  W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem wwL (q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (470000000*q+2200*H)):ℤ)<= uky q H e β:=by
 have t:=wt5 e (β*2200) (470000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=392*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o d)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=470000000*q
  let W:=weZ f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (Seeds (ucC f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 196 13537 (T+2200*H))) +
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 13537 (T+2200*H) 7700 9761) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2199 q (T-H) 13532) <
    Fintype.card (TotalSlots wY W 2200 q T 13537) +
     ∑ i,Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
  let H:=mixed q f.F
  let T:=470000000*q
  let W:=weZ f U L t.natDegree B+11000*e
  have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:392*1804152<=392*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
  have hd:1048575*13537<= W/\1048575*13532<= W-f.WF/\f.WF<= W:=by
   unfold W weZ ufJ A48
   omega
  obtain ⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*13537<= T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*13532<= T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f U i) (f.k i) =
     (Fintype.card (Seeds (ucC f U i) 2200 q T):ℤ) -
      Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
   have hd:ucC f U i<=9138:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(2200+2*ucC f U i)<= T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2199+2*(ucC f U i-f.k i))<= T-H+1:=by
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
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f U r.val=4765:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 196 13537 (T+2200*H))) =
     (regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):=by
   exact uvr 4765 2200 196 13537 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=>ucC f U r.val) hRcard hRdepth
  dsimp only
  rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
  have hlin:(linearDimension wY (W-f.WF) 2199 q (T-H) 13532 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
      slot q H (count f.k 0) U.card t.natDegree)+wee q o d+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (linearDimension wY W 2200 q T 13537 1:ℤ):=by
    rw[un7 f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 13532 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 2200 q T 13537 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at hpos
    dsimp only[T,H,W,exceptional,weZ] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 4765 2200 196 13537*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[<-hcast] at hlin
  exact u7J hlow hhigh cheap rule (wwL q H e β) hlin
end udl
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
namespace udl
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
section
theorem zw1 (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=392*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o d)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K-> Finset I) (deg:∀z∈S,(P z).natDegree<= wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<= S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=236200000)
  (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=24405000000)
  (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (weo f U L t.natDegree B)
   (470000000*q+2200*mixed q f.F) 15738 gain):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=470000000*q
  let W:=weZ f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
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
  have edge:wY*(13537+4*2200)<= W+2200*(f.WF-(wY-1)):=by
   have hRegLo:392*1804152<=392*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   unfold W weZ ufJ A48 wY
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXE
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=13537) (d:=7700)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
   (Subtype.val:R->I) (fun _=>196) (regular f) 196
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=470092400*q:=by
   intro j a
   have:T+2200*H<=470092400*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=24100000000:=by
   have h1:ubm Q wY+392*(regular f).card <=
     W+2200*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   have hRegLo:392*1804152<=392*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   have rg:1330000<=(regular f).card:=by omega
   change W+2200*(f.WF-1048574)<=24405000000 at eff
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
  have hWint:(W:ℤ)=9138*A48-1+392*((regular f).card:ℤ)+6262*L+
    2200*((three f).card:ℤ)+10384*U.card+8800*t.natDegree+B:=by
   unfold W weZ ufJ A48
   omega
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=236200000:=by
   intro z hz
   have hsite (i:I) (hi:i∈Az z):
     (9138:ℤ)+2200*ucU.charge (f.k i) +
      (if i∈three f then (2200:ℤ) else 0)+(if i∈U then (10384:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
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
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=392*293000+B+8800*t.natDegree/\B<=120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.Count.ue2 lite d) e β)
  (Az:K-> Finset I) (deg:∀z∈S,(P z).natDegree<= wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<= S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=236200000)
  (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=24405000000)
  (mid:weo f U L t.natDegree B+5000*(count f.k 0+count f.k 1+count f.k 3)<=24580000000+5000*13000)
  (cap:weo f U L t.natDegree B+15776*(count f.k 0+count f.k 1+count f.k 3)<=25340000000+15776*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<= d/\d<=10010/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     g.Passage A f.F BinaryIRSProfile.domain P t (ub7.Count.ufI lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o (ub7.Count.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (weo f U L t.natDegree B)
   (470000000*q+2200*mixed q f.F) 15738 gain):
   uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.Count.ue2 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.Count.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI lite) 22337 q (ub7.Count.height (d+1)))<= wee q 1 (ub7.Count.ue2 lite d):=by
  simp only[wee,if_neg (by decide:¬(2:ℕ)<=1),Nat.cast_one,mul_one]
  exact ub7.Count.u1q lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:23400000000<= weo f U L t.natDegree B:=by
  have:=part f kcap
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.Count.u7L (ub7.Count.ufI lite) (by cases lite<;>decide) g wY _ 22337 15738 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
theorem jBo (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F) (kcap:∀i,f.k i<=3)
  (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  (L B o d e β:ℕ) (lite:Bool) (bl:β<=1) (rule:wiG f U S P t p β)
  (small:392*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=392*293000+B+8800*t.natDegree/\B<=120000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.Count.ue2 lite d) e β)
  (Az:K-> Finset I) (deg:∀z∈S,(P z).natDegree<= wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K->ℕ) (low:∀ z∈S,6262*L+B<=6262*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<= S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(6262*L+B:ℕ)<=236200000)
  (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=24405000000)
  (mid:weo f U L t.natDegree B+5000*(count f.k 0+count f.k 1+count f.k 3)<=24580000000+5000*13000)
  (cap:weo f U L t.natDegree B+15776*(count f.k 0+count f.k 1+count f.k 3)<=25340000000+15776*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=4/\36<= d/\d<=10010/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     g.FK2 A f.F BinaryIRSProfile.domain P t (ub7.Count.ufI lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<= wee q o (ub7.Count.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 22337 wY (weo f U L t.natDegree B)
   (470000000*q+2200*mixed q f.F) 15738 gain):
   uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.Count.ue2 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit sz tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.Count.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.Count.ufI lite) 22337 q (ub7.Count.height (d+1)) ⊕ ub7.Graph.qzR q d)<= wee q 4 (ub7.Count.ue2 lite d):=by
  have c:=ub7.Count.u1q lite q d hlo
  have rd:(d:ℤ)<=(ub7.Count.ue2 lite d:ℤ):=by
   unfold ub7.Count.ue2
   split_ifs<;>omega
  have fee:2*(695*(1391*((q:ℤ)*(90000000000+470114800*d))))<=(q:ℤ)*(0x26a38e6e868c800+908962264652000*(ub7.Count.ue2 lite d:ℤ)):=by
   have r:=mul_le_mul_of_nonneg_left (show 2*(695:ℤ)*1391*(90000000000+470114800*d)<=0x26a38e6e868c800+908962264652000*(ub7.Count.ue2 lite d:ℤ) by linarith only[rd]) (Int.natCast_nonneg q)
   linarith only[r]
  rw[Fintype.card_sum]
  simp only[ub7.Graph.qzR,Fintype.card_prod,Fintype.card_fin,wee,if_pos (by decide:(2:ℕ)<=4)]
  push_cast
  linarith only[c,fee]
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:23400000000<= weo f U L t.natDegree B:=by
  have:=part f kcap
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.Count.uAen (ub7.Count.ufI lite) (by cases lite<;>decide) g wY _ 22337 15738 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u eff rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
end
end udl
end ProximityPrize.SubmissionBinaryLower.ueX
end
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ubr.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def gap (y:K):=EuclideanDomain.gcd (p.r y) (u.numer y)
theorem uBO0 (hq:q=1\/q=2) {W:Finset K} (sub:W⊆u.V)
  (short:∀y∈W,(gap u y).natDegree<(p.r u.z).natDegree):
  Set.InjOn u.wes (↑W:Set K):=by
 intro a ha b hb eq
 by_contra ne
 have h:=(u.tags (sub ha) (sub hb)).mp eq
 rw[denom,denom,<-mul_assoc,<-mul_assoc] at h
 have e:=mul_right_cancel₀ v.tn h
 have d:p.r a∣u.numer a:=(p.zS7 hq ne).dvd_of_dvd_mul_right (by rw[e];exact dvd_mul_left _ _)
 have ad:p.r a∣gap u a:=EuclideanDomain.dvd_gcd dvd_rfl d
 have g:gap u a≠0:=ne_zero_of_dvd_ne_zero (u.good a (sub ha)).rn (EuclideanDomain.gcd_dvd_left _ _)
 exact (short a ha).not_ge ((u.same a (sub ha)).trans_le (natDegree_le_of_dvd ad g))
theorem znN {y:K} (hy:y∈u.V): ∃n e:K[X],IsCoprime n e/\
  p.r y=gap u y*e/\u.numer y=gap u y*n:=by
 obtain ⟨e,he⟩:=show gap u y∣p.r y from EuclideanDomain.gcd_dvd_left _ _
 obtain ⟨n,hn⟩:=show gap u y∣u.numer y from EuclideanDomain.gcd_dvd_right _ _
 refine ⟨n,e,?_,he,hn⟩
 have gn:gap u y≠0:=left_ne_zero_of_mul (show gap u y*e≠0 by rw[<-he];exact (u.good y hy).rn)
 refine ⟨EuclideanDomain.gcdB (p.r y) (u.numer y),EuclideanDomain.gcdA (p.r y) (u.numer y),?_⟩
 apply mul_left_cancel₀ gn
 rw[mul_one]
 have z:=EuclideanDomain.gcd_eq_gcd_ab (p.r y) (u.numer y)
 change gap u y=_ at z
 linear_combination-EuclideanDomain.gcdA (p.r y) (u.numer y)*he -
  EuclideanDomain.gcdB (p.r y) (u.numer y)*hn-z
theorem image {y:K} (hy:y∈u.V):
  u.numer y=u.denom u.z*(x.d y (u.good y hy).mem).D.P-v.u u.z y:=by
 rw[<-x.msg,sub_eq_add_neg,CharTwo.neg_eq]
 rfl
theorem bridge {B:K-> K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) (dr:(p.r y).derivative=0):
  Shift (x.d y hy.good.mem).D (x.d u.z u.hz.mem).D (p.r y) v.t
   (u.denom u.z) (v.u u.z y) (j.h u.z) (j.h y):=by
 have z:=hy.sa
 have a:=z
 rw[j.ea _ u.hz.mem] at z
 rw[x.a _ u.hz.mem] at a
 exact ⟨hy.good.rn,dr,v.tn,mul_ne_zero u.hz.rn v.tn,hy.st,hy.sr.mul_right hy.st,
  z.of_mul_right_left,clean,a,x.chart _ _,u.hbridge x hy.mem,u.fbridge x hy.mem⟩
end
section
theorem fa {y:K} (hy:y∈u.V) (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  (f.a y*f.a u.z).derivative=0:=by
 have E:=u.flat y hy
 rw[LinearJet.Pencil.d,LinearJet.Pencil.xh,LinearJet.Pencil.xh,
  show j.h u.z*p.r u.z*(j.h y*p.r y)=j.h y*j.h u.z*(p.r y*p.r u.z) by ring,
  derivative_mul,derivative_mul (f:=p.r y),dr,dz] at E
 simp only[zero_mul,mul_zero,zero_add,add_zero] at E
 have h:=(mul_eq_zero.mp E).resolve_right (mul_ne_zero (u.good y hy).rn u.hz.rn)
 rw[j.ea _ (u.good y hy).mem,j.ea _ u.hz.mem,
  show j.h y*j.A*(j.h u.z*j.A)=j.h y*j.h u.z*j.A^2 by ring,
  derivative_mul,h,uc9]
 ring
def gain (lite:Bool) (y:K):=5*ub7.Count.ufI lite*(p.r u.z).natDegree -
    4*ub7.Count.ufI lite*(gap u y).natDegree
theorem compose (lite:Bool) {B:K-> K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ b e h:K[X],Nonempty (ub7.Frame (p.r y) (f.a u.z) μ (ubu g.F y))/\
  p.r y=b*e/\b∣P y-μ/\IsCoprime (p.r y) h/\
  ((ubu g.F y).coeff 1).eval (P y)=b^4*h/\
  gain u lite y<=ub7.Count.ufI lite*(p.r u.z).natDegree+4*ub7.Count.ufI lite*e.natDegree:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.xct
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw[j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw[<-j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw[x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.wvz x hy.mem
 rw[x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=znN u hy.mem
 rw[image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw[<-(x.d y hy.good.mem).contact]
 rw[(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,gap u y,e,h,fr,re,hit,hc,?_,?_⟩
 ·rw[<-ubN.f1]
  exact he
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw[<-re];exact hy.good.rn
  rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  rw[gain,u.same _ hy.mem]
  cases lite<;>norm_num[ub7.Count.ufI]<;>omega
end
section
theorem valence (hq:q=1\/q=2):p.r₀.natDegree<=(p.r u.z).natDegree/\
  p.r₁.natDegree<=(p.r u.z).natDegree:=by
 obtain ⟨y,hy,ne⟩:=Finset.exists_mem_ne (s:=u.V) (by have:=u.size;omega) u.z
 have n:(y^q-u.z^q)≠0:=by
  intro z
  have e:=uoh hq ne
  rw[zc47,zc47,sub_eq_add_neg,CharTwo.neg_eq,
   <-add_pow_char _ _ 2] at e
  have z':C (y^q)+C (u.z^q)=(0:K[X]):=by
   rw[<-map_add,<-CharTwo.neg_eq (u.z^q),<-sub_eq_add_neg,z,map_zero]
  rw[z',zero_pow (by decide:2≠0)] at e
  exact e.ne_zero rfl
 have c:=natDegree_sub_le (p.r y) (p.r u.z)
 rw[<-u.same _ hy,max_self] at c
 have dif:p.r y-p.r u.z=C (y^q-u.z^q)*p.r₁:=by
  rw[map_sub]
  unfold LinearJet.Pencil.r LinearJet.x
  ring
 rw[dif,natDegree_C_mul n] at c
 refine ⟨?_,c⟩
 have e:p.r₀=p.r u.z-C (u.z^q)*p.r₁:=by
  unfold LinearJet.Pencil.r LinearJet.x
  ring
 rw[e]
 exact (natDegree_sub_le _ _).trans (max_le le_rfl (natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact c)))
def path (hq:q=1\/q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} (sub:U⊆u.V):ub7.Graph K q (p.r u.z).natDegree:=
 ⟨p.r₀,p.r₁,U,hq,hd,(valence u hq).1,(valence u hq).2,m,n,
  fun z hz=>(u.same z (sub hz)).symm,
  fun z _=>p.cop.add_mul_right_left (C (z^q)),fun _ _ _ _ h=>p.zS7 hq h⟩
end
section
theorem subcop {r b t:K[X]} (c:IsCoprime r t) (h:b∣t):IsCoprime r b:=by
 obtain ⟨L,hL⟩:=h
 rw[hL] at c
 exact c.of_mul_right_left
include x in
theorem route (lite:Bool) (hq:q=1\/q=2) (hd:0<(p.r u.z).natDegree) (m:p.r₀.derivative=0)
  (n:p.r₁.derivative=0) {U:Finset K} {B:K-> K[X]} (ok:∀y∈U,u.Admit B g y)
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY):
  ∃G:ub7.Graph K q (p.r u.z).natDegree,G.S=U/\
   ∃A:K[X],A≠0/\A.natDegree<=371107/\
   G.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI lite) (gain u lite):=by
 refine ⟨path u hq hd m n (show U⊆u.V from fun y h=>(ok y h).mem),rfl,
  f.a u.z,f.an _ u.hz.mem,(f.ad _ u.hz.mem).trans (by decide),?_⟩
 intro y hy
 have d (z:K):(p.r z).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C]
  ring
 obtain ⟨μ,b,e,h,fr,re,hit,hc,he,gn⟩:=compose u x lite (ok y hy) (clean y hy) (d y) (d _)
 refine ⟨μ,b,e,h,fr,?_,?_,re,hit,hc,he,gn⟩
 ·exact subcop (ok y hy).st (normalize_associated v.t).dvd
 ·intro i
  have h:(X-C (BinaryIRSProfile.domain i))∣Ndom:=by
   unfold Ndom
   exact Finset.dvd_prod_of_mem (fun j:I=>X-C (BinaryIRSProfile.domain j)) (Finset.mem_univ i)
  exact (subcop (ok y hy).sn h).symm
end
section
theorem qn9 {a b:K[X]} (cp:IsCoprime a b) (h:(a*b).derivative=0):
  a.derivative=0:=by
 rw[derivative_mul] at h
 have dv:a∣a.derivative:=cp.dvd_of_dvd_mul_right ⟨-b.derivative,by linear_combination h⟩
 by_contra n
 have lo:=natDegree_le_of_dvd dv n
 have ne:a≠0:=by intro z;rw[z,map_zero] at n;contradiction
 exact (not_lt_of_ge lo) (natDegree_derivative_lt (by
  by_contra! p
  have hm:a.natDegree=0:=by omega
  exact n (by rw[eq_C_of_natDegree_eq_zero hm,derivative_C])))
theorem zoy (h:(p.r₀*p.r₁).derivative=0):
  p.r₀.derivative=0/\p.r₁.derivative=0:=
 ⟨qn9 p.cop h,qn9 p.cop.symm (by rw[mul_comm];exact h)⟩
theorem qOz {R:ubN} {n e t:K[X]} (cn:IsCoprime n e)
  (an:IsCoprime e (R.gj 2)) (tn:IsCoprime e t)
  (c:liftC R n (e*t)=0) {ξ:L₀} (rt:zmap ξ e=0):zmap ξ e.derivative=0:=by
 have nz:=((zcop _ _).mp cn ξ).resolve_right (not_not.mpr rt)
 have az:=((zcop _ _).mp an ξ).resolve_left (not_not.mpr rt)
 have tz:=((zcop _ _).mp tn ξ).resolve_left (not_not.mpr rt)
 have h:=congrArg (zmap ξ) c
 rw[liftC,derivative_mul] at h
 simp only[weI,map_mul,map_add,map_pow,rt,zero_mul,zero_pow (by decide:2≠0),
  zero_pow (by decide:4≠0),mul_zero,add_zero,zero_add,map_zero] at h
 by_contra ne
 exact mul_ne_zero (mul_ne_zero nz (mul_ne_zero ne tz)) (mul_ne_zero az (pow_ne_zero _ nz)) h
include x in
theorem qbD {B:K-> K[X]} {y:K} (hy:u.Admit B g y)
  (cop:IsCoprime (p.r y) (p.r₀*p.r₁).derivative):
  (gap u y).natDegree=(p.r u.z).natDegree:=by
 obtain ⟨n,e,cp,re,ne⟩:=znN u hy.mem
 have ct:=u.wvz x hy.mem
 have hn:gap u y*e≠0:=by rw[<-re];exact hy.good.rn
 have gn:=left_ne_zero_of_mul hn
 have ea:=hy.sa
 have et:=hy.st
 rw[x.a _ u.hz.mem,re] at ea
 rw[re] at et
 rw[x.cform p _ u.hz.mem,ne,denom,re,mul_assoc,Shift.cscale] at ct
 have val:=(mul_eq_zero.mp ct).resolve_left (pow_ne_zero _ gn)
 have cq:IsCoprime e 0:=by
  apply (zcop _ _).mpr
  intro ξ
  left
  intro ex
  have d:=qOz cp ea.of_mul_left_right et.of_mul_left_right val ex
  have z:=(zcop _ _).mp cop ξ
  have m:(p.r₀*p.r₁).derivative=(p.r y*p.r₁).derivative:=by
   rw[LinearJet.Pencil.r,add_mul,mul_assoc,<-sq,derivative_add,derivative_mul (f:=LinearJet.x q y),
    LinearJet.x,derivative_C,uc9]
   ring
  rw[m,re,derivative_mul,derivative_mul] at z
  simp[map_mul,map_add,ex,d] at z
 have ed:e.natDegree=0:=natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp cq)
 rw[u.same y hy.mem,re,natDegree_mul gn (right_ne_zero_of_mul hn),ed,add_zero]
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ubr.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
section
def uuA (U:Finset K):Prop:=
 ∃N H:K[X],N.natDegree<=1831000/\H.natDegree<=780000/\
 ∀y∈U,∀e:K[X],p.r y=gap u y*e->
   IsCoprime (gap u y) e/\IsCoprime e H/\e∣H*w.P y-N
theorem uuA.mono {U E:Finset K} {u:v.Equiv w} (h:uuA u U) (sub:E⊆U):uuA u E:=by
 obtain ⟨N,H,nd,hd,r⟩:=h
 exact ⟨N,H,nd,hd,fun y hy=>r y (sub hy)⟩
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
open ugi
section
set_option maxHeartbeats 1650000
theorem uAe2 {F:Type} [Field F] {B:F[X][X]} {n:ℕ} (P Q e:F[X]) (dv:e∣Q):
 (Ideal.Quotient.mk (Ideal.span {e})) (Push.form B n P Q)=
 (Ideal.Quotient.mk (Ideal.span {e})) (B.coeff n*P^n):=by
 rw[Push.form,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,map_add]
 have u:e∣∑ i∈Finset.range n,B.coeff i*P^i*Q^(n-i):=by
   apply Finset.dvd_sum
   intro k hk
   exact dvd_mul_of_dvd_right (dv.trans
     (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne')) _
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr u),zero_add]
theorem uDHg {F:Type} [Field F] [CharP F 2]
  {d:Hasse (FractionRing F[X])} (na:Native (F:=F) d)
  (A a h:F[X][X]) (P R T c e:F[X]) (y:FractionRing F[X])
  (ad:a.natDegree=0) (bd:A.natDegree<=14) (hd:h.natDegree<=4)
  (rn:R≠0) (tn:T≠0) (cop:IsCoprime P e) (ct:IsCoprime R T)
  (re:R=c*e) (flat:R.derivative=0)
  (ye:algebraMap F[X] _ (e*T)*y=algebraMap F[X] _ P)
  (ej:eval₂RingHom (algebraMap F[X] _) y A=
    (eval₂RingHom (algebraMap F[X] _) y a)^2*(eval₂RingHom (algebraMap F[X] _) y h)^3*d.d2 y):
  e∣A.coeff 14*(c*P)+(a.coeff 0)^2*(h.coeff 4)^3*T*hasseDeriv 2 R:=by
  let ρ:=algebraMap F[X] (FractionRing F[X])
  let Q:=e*T
  have en:e≠0:=right_ne_zero_of_mul (re ▸ rn:c*e≠0)
  have nz:Q≠0:=mul_ne_zero en tn
  have t:IsCoprime e T:=ct.of_isCoprime_of_dvd_left ⟨c,re.trans (mul_comm _ _)⟩
  have yy:ρ Q*y=ρ P:=ye
  have rt:ρ (R*T^4)*y=ρ (c*P*T^3):=by
   rw[show R*T^4=c*T^3*Q by rw[re];unfold Q;ring,map_mul,mul_assoc,yy,<-map_mul];congr 1;ring
  have eq:=congrArg d.d2 rt
  rw[map_mul ρ R,map_pow ρ T,d.m2,d.m1,d.m2,na.map1,hasseDeriv_one,flat,map_zero,
    (d.pow4 _).1,(d.pow4 _).2.1,na.map2,na.map2] at eq
  simp only [mul_zero,zero_mul,zero_add,add_zero] at eq
  have cl:c*T^3*Push.form A 14 P Q=
   Push.form a 0 P Q ^2*Push.form h 4 P Q ^3*(Q*hasseDeriv 2 (c*P*T^3) - hasseDeriv 2 R*T^4*P):=by
   apply IsFractionRing.injective F[X] (FractionRing F[X])
   change ρ _=ρ _
   have pp:ρ (R*T^4)=ρ (c*T^3*Q):=by rw[re];unfold Q;congr 1;ring
   simp only [map_mul,map_pow] at pp
   simp only [map_mul,map_pow,map_sub]
   rw[wsG _ _ bd nz ye,wsG _ _ ad.le nz ye,wsG _ _ hd nz ye,ej,<-eq,pp,<-yy]
   ring
  rw[CharTwo.sub_eq_add] at cl
  apply (t.pow_right (n:=3) |>.mul_right (cop.symm.pow_right (n:=13))).dvd_of_dvd_mul_left
  let π:=Ideal.Quotient.mk (Ideal.span {e})
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have zz:=congrArg π cl
  have qd:e∣Q:=dvd_mul_right _ _
  have q0:π Q=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr qd)
  simp only [map_mul,map_pow,map_add,q0,zero_mul,zero_add] at zz
  rw[show π (Push.form A 14 P Q)=_ from uAe2 P Q e qd,
     show π (Push.form a 0 P Q)=_ from uAe2 P Q e qd,
     show π (Push.form h 4 P Q)=_ from uAe2 P Q e qd] at zz
  have p0:π (c*T^3*(A.coeff 14*P^14)+(a.coeff 0*P^0)^2*(h.coeff 4*P^4)^3*
    (hasseDeriv 2 R*T^4*P))=0:=by
    rw[<-CharTwo.sub_eq_add,map_sub,sub_eq_zero]
    simpa only [π,map_mul,map_pow] using zz
  change π _=0
  convert p0 using 2
  ring
open udl
def uwL (p:j.Pencil):=p.r₁*hasseDeriv 2 p.r₀-p.r₀*hasseDeriv 2 p.r₁
def xIp (β L₀:K[X]):=β*p.r u.z*v.V+L₀*uwL p
def zPL (β:K[X]):=β*p.r u.z*p.r₁*v.t
theorem uC8N {y:K} (hy:y∈u.V) (β L₀ n e:K[X])
 (re:p.r y=gap u y*e) (ne:u.numer y=gap u y*n)
 (ct:IsCoprime (p.r y) v.t) (cc:IsCoprime (p.r y) (p.r u.z))
 (cb:β=0\/IsCoprime (p.r y) β) (cl:IsCoprime (p.r y) L₀)
 (cw:IsCoprime (p.r y) (uwL p))
 (jet:e∣β*(gap u y*n)+L₀*hasseDeriv 2 (p.r y)):
 IsCoprime (gap u y) e/\IsCoprime e (u.zPL β)/\
 e∣u.zPL β*w.P y-u.xIp β L₀:=by
 have er:e∣p.r y:=⟨_,re.trans (mul_comm _ _)⟩
 have we:uwL p=p.r₁*hasseDeriv 2 (p.r y)-p.r y*hasseDeriv 2 p.r₁:=by
   have lin:hasseDeriv 2 (p.r y)=hasseDeriv 2 p.r₀+LinearJet.x q y*hasseDeriv 2 p.r₁:=by
    unfold Pencil.r LinearJet.x
    rw[C_mul',map_add,map_smul,C_mul']
   rw[lin];unfold uwL Pencil.r;ring
 have co:IsCoprime (p.r y) p.r₁:=p.cop.add_mul_right_left _
 have br:e∣p.r₁*β*(gap u y*n)+L₀*uwL p:=by
  rw[we]
  convert dvd_sub (dvd_mul_of_dvd_right jet p.r₁)
    (dvd_mul_of_dvd_left er (L₀*hasseDeriv 2 p.r₁)) using 1
  ring
 have eh:IsCoprime e (u.zPL β):=by
  rcases cb with rfl|cb
  ·simp only[mul_zero,zero_mul,zero_add] at br
   have cp:=(cl.mul_right cw).of_isCoprime_of_dvd_left er
   exact isCoprime_one_left.of_isCoprime_of_dvd_left (cp.isUnit_of_dvd' (dvd_refl e) br).dvd
  exact (((cb.mul_right cc).mul_right co).mul_right ct).of_isCoprime_of_dvd_left er
 refine ⟨?_,eh,?_⟩
 ·have cp:=(cl.mul_right cw).of_isCoprime_of_dvd_left er
  obtain ⟨a,b,eq⟩:=cp
  obtain ⟨c,ec⟩:=br
  exact ⟨-(b*p.r₁*β*n),a+b*c,by linear_combination eq-b*ec⟩
 ·rw[<-ne] at br
  have eq:p.r₁*u.numer y=p.r u.z*p.r₁*v.t*w.P y+(p.r u.z-p.r y)*v.V:=by
   unfold numer Reduced.u Pencil.r
   rw[show p.r₀+LinearJet.x q u.z*p.r₁-(p.r₀+LinearJet.x q y*p.r₁)=
     (LinearJet.x q u.z+LinearJet.x q y)*p.r₁ by rw[<-CharTwo.sub_eq_add (LinearJet.x q u.z) (LinearJet.x q y)];ring]
   ring
  rw[CharTwo.sub_eq_add]
  unfold zPL xIp
  convert dvd_add br (dvd_mul_of_dvd_left er (β*v.V)) using 1
  linear_combination -β*eq
include N in
theorem uC8K {y:K} (hy:y∈u.V)
 (A a h:BiPoly K) (ad:a.natDegree=0) (bd:A.natDegree<=14) (hd:h.natDegree<=4)
 (flat:(p.r y).derivative=0)
 (ct:IsCoprime (p.r y) v.t) (cc:IsCoprime (p.r y) (p.r u.z))
 (cb:A.coeff 14=0\/IsCoprime (p.r y) (A.coeff 14)) (ca:IsCoprime (p.r y) (a.coeff 0))
 (ch:IsCoprime (p.r y) (h.coeff 4))
 (cw:IsCoprime (p.r y) (uwL p))
 (ej:E(u.wes y) A=(E(u.wes y) a)^2*(E(u.wes y) h)^3*d.d2 (u.wes y))
 (e:K[X]) (re:p.r y=gap u y*e):
 IsCoprime (gap u y) e/\IsCoprime e (u.zPL (A.coeff 14))/\
 e∣u.zPL (A.coeff 14)*w.P y-u.xIp (A.coeff 14) ((a.coeff 0)^2*(h.coeff 4)^3*v.t):=by
 obtain ⟨n,E,cop,ee,ne⟩:=znN u hy
 have rn:=(u.good y hy).rn
 have gn:gap u y≠0:=left_ne_zero_of_mul (show gap u y*e≠0 by rw[<-re];exact rn)
 obtain rfl:=mul_left_cancel₀ gn (ee.symm.trans re)
 have ye:φ (E*v.t)*u.wes y=φ n:=by
  apply mul_left_cancel₀ ((_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr gn)
  rw[<-mul_assoc,<-map_mul,<-map_mul,<-ne,<-mul_assoc,<-ee]
  exact (u.Xgj hy).symm
 exact u.uC8N hy _ _ _ _ ee ne ct cc cb ((ca.pow_right.mul_right ch.pow_right).mul_right ct)
   cw (uDHg N A a h n (p.r y) v.t (gap u y) E _ ad bd hd rn v.tn cop ct ee flat ye ej)
set_option maxHeartbeats 1200000
theorem uDPp (hq:q=1\/q=2) (β a h:K[X])
 (bd:β.natDegree<=752000) (ad:2*a.natDegree+3*h.natDegree<=1800000)
 (hd:h.natDegree<=369000) (td:v.t.natDegree<=4800) (rd:(p.r u.z).natDegree<=10010)
 (ix:uez.excess v u.z<=4700):
 (u.xIp β (a^2*h^3*v.t)).natDegree<=1831000/\
 (u.zPL β).natDegree<=780000/\(uwL p).natDegree<=20020:=by
 obtain ⟨d0,d1⟩:=valence u hq
 have w₀:=Polynomial.natDegree_hasseDeriv_le p.r₀ 2
 have w₁:=Polynomial.natDegree_hasseDeriv_le p.r₁ 2
 have wd:(uwL p).natDegree<=20020:=by
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have vd:v.V.natDegree<=1068100:=by unfold uez.excess wY at ix;omega
 have br:=(natDegree_mul_le (p:=β) (q:=p.r u.z))
 have h₀:=natDegree_mul_le (p:=β*p.r u.z) (q:=p.r₁)
 have h₁:=natDegree_mul_le (p:=a^2) (q:=h^3)
 rw[natDegree_pow,natDegree_pow] at h₁
 have h₂:=natDegree_mul_le (p:=a^2*h^3) (q:=v.t)
 exact ⟨(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))),
  natDegree_mul_le.trans (by omega),wd⟩
include N in
theorem uCea (hq:q=1\/q=2) {U:Finset K} {V:Finset RatK} (sub:U⊆u.V)
 (inj:Set.InjOn u.wes ↑U) (sv:V⊆U.image u.wes)
 (A a:BiPoly K) (ad:a.natDegree=0) (bd:A.natDegree<=14)
 (recov:Recovered d D.f1 D.f0 A a 1300 V)
 (sd:(a.coeff 0).natDegree<=1000000) (sb:(A.coeff 14).natDegree<=752000) (s76:2*(a.coeff 0).natDegree+3*cost D<=1800000)
 (td:v.t.natDegree<=4800) (rd:(p.r u.z).natDegree<=10010)
 (ix:uez.excess v u.z<=4700) (tc:cost D<=369000) (ct:ChartNative47 D)
 (m:p.r₀.derivative=0) (n:p.r₁.derivative=0)
 (cw:uwL p≠0):
 ∃W⊆U,V.card<=W.card+4000000/\uuA u W:=by
 obtain ⟨T,ts,nt,tracked⟩:=recov.clean
 obtain ⟨Y₀,ys,cy,ys'⟩:=labels inj (ts.trans sv)
 have n₀:a.coeff 0≠0:=by
  simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr recov.jet.gn)
 let B:=if A.coeff 14=0 then (1:K[X]) else A.coeff 14
 have an:B≠0:=by unfold B;split_ifs with h;exact one_ne_zero;exact h
 have bn:B.natDegree<=1600000:=by unfold B;split_ifs;simp;exact sb.trans (by decide)
 obtain ⟨nd,dd,wd⟩:=u.uDPp hq (A.coeff 14) (a.coeff 0) (D.gj 2) sb (by have:=(degABC D).1;omega) ((degABC D).1.trans tc) td rd ix
 obtain ⟨Y₀₁,s₁,l₁,c₁⟩:=p.clean hq Y₀ _ an
 obtain ⟨Y₀₂,s₂,l₂,c₂⟩:=p.clean hq Y₀₁ _ n₀
 obtain ⟨Y₀₃,s₃,l₃,c₃⟩:=p.clean hq Y₀₂ _ D.ucc
 obtain ⟨Y₀₄,s₄,l₄,c₄⟩:=p.clean hq Y₀₃ _ v.tn
 obtain ⟨Y₀₅,s₅,l₅,c₅⟩:=p.clean hq Y₀₄ _ u.hz.rn
 obtain ⟨W,sw,lw,cc⟩:=p.clean hq Y₀₅ _ cw
 refine ⟨W,sw.trans (s₅.trans (s₄.trans (s₃.trans (s₂.trans (s₁.trans ys))))),?_,_,_,nd,dd,?_⟩
 ·have:=(degABC D).1
  omega
 intro y hy
 have a₅:=sw hy
 have a₄:=s₅ a₅
 have a₃:=s₄ a₄
 have a₂:=s₃ a₃
 have a₁:=s₂ a₂
 have y₀:=s₁ a₁
 have flat:(p.r y).derivative=0:=by
  rw[LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,m,n,derivative_C];ring
 have hc:=ct.hc
 change (D.f1.map μ).natDegree=4 at hc
 rw[natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective)] at hc
 have eq:D.f1.coeff 4=D.gj 2:=D.ukh 2
 have cb:A.coeff 14=0\/IsCoprime (p.r y) (A.coeff 14):=by
  by_cases k:A.coeff 14=0
  ·exact Or.inl k
  exact Or.inr (by simpa only [B,if_neg k] using c₁ y a₁)
 rw[<-eq]
 exact u.uC8K N (sub (ys y₀)) A a D.f1 ad bd hc.le flat
   (c₄ _ a₄) (c₅ _ a₅) cb (c₂ _ a₂) (eq.symm ▸ c₃ _ a₃) (cc _ hy)
   (tracked _ (ys' y y₀)).2
theorem uDHR (hq:q=1\/q=2) {y z:K} (hy:y∈u.V) (hz:z∈u.V) (neq:y≠z)
 (tag:u.wes y=u.wes z) (e:K[X]) (re:p.r y=gap u y*e):IsUnit e:=by
 have eq:=(u.tags hy hz).mp tag
 unfold denom at eq
 rw[<-mul_assoc,<-mul_assoc] at eq
 have dv:p.r y∣u.numer y:=(p.zS7 hq neq).dvd_of_dvd_mul_right
   (by rw[mul_right_cancel₀ v.tn eq];exact dvd_mul_left _ _)
 have dm:p.r y∣gap u y:=EuclideanDomain.dvd_gcd (dvd_refl _) dv
 have en:e≠0:=right_ne_zero_of_mul (show gap u y*e≠0 by rw[<-re];exact (u.good y hy).rn)
 have gn:gap u y≠0:=left_ne_zero_of_mul (show gap u y*e≠0 by rw[<-re];exact (u.good y hy).rn)
 rw[re] at dm
 exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left gn).mp (by rwa[mul_one]))
theorem uCB8 (hq:q=1\/q=2) {W U:Finset K} (sub:W⊆u.V) (su:U⊆W)
 (pk:uuA u U):
     ∃V⊆W,W.card+(U.image u.wes).card<=V.card+(W.image u.wes).card/\uuA u V:=by
 classical
 let V:=W.filter fun y=>y∈U\/∃z∈W,y≠z/\u.wes y=u.wes z
 have sv:V⊆W:=Finset.filter_subset _ _
 have tidy (y:K) (hy:y∈W\V) (z:K) (hz:z∈W) (nt:u.wes y=u.wes z):y=z:=by
   by_contra no
   have a:=Finset.mem_sdiff.mp hy
   exact a.2 (Finset.mem_filter.mpr ⟨a.1,Or.inr ⟨z,hz,no,nt⟩⟩)
 have inj:Set.InjOn u.wes ↑(W\V):=fun y hy z hz=>tidy y hy z (Finset.mem_sdiff.mp hz).1
 have image:(W\V).image u.wes⊆(W.image u.wes)\(U.image u.wes):=by
  intro z hz
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
  have a:=Finset.mem_sdiff.mp hy
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ a.1,?_⟩
  intro h
  obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp h
  obtain rfl:=tidy y hy b (su hb) eq.symm
  exact a.2 (Finset.mem_filter.mpr ⟨a.1,Or.inl hb⟩)
 refine ⟨V,sv,?_,?_⟩
 ·have sz:=Finset.card_le_card image
  rw[Finset.card_image_of_injOn inj] at sz
  have q₁:=Finset.card_sdiff_add_card_eq_card sv
  have q₂:=Finset.card_sdiff_add_card_eq_card (Finset.image_mono u.wes su)
  omega
 obtain ⟨N,H,nd,hd,r⟩:=pk
 refine ⟨N,H,nd,hd,?_⟩
 intro y hy e re
 obtain ⟨h,s⟩:=Finset.mem_filter.mp hy
 rcases s with good|⟨z,hz,ne,eq⟩
 ·exact r _ good e re
 have unit:=u.uDHR hq (sub h) (sub hz) ne eq e re
 have aux (k:K[X]):IsCoprime e k:=isCoprime_one_left.of_isCoprime_of_dvd_left unit.dvd
 exact ⟨(aux _).symm,aux _,unit.dvd⟩
private theorem uAvC (A:K[X]) {i:ℕ} (hi:0< i) (h:A∣hasseDeriv i A):
 hasseDeriv i A=0:=by
 by_cases d:A.natDegree=0
 ·exact hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)
 by_contra e
 have l:=natDegree_le_of_dvd h e
 have u:=Polynomial.natDegree_hasseDeriv_le A i
 omega
private theorem uDdU {A B:K[X]} (cp:IsCoprime A B) (k:ℕ) (hk:0<k)
 (eq:A*hasseDeriv k B-B*hasseDeriv k A=0):
 hasseDeriv k A=0/\hasseDeriv k B=0:=by
 have e:=sub_eq_zero.mp eq
 exact ⟨uAvC A hk (cp.dvd_of_dvd_mul_left (by rw[<-e];exact dvd_mul_right _ _)),
    uAvC B hk (cp.symm.dvd_of_dvd_mul_left (by rw[e];exact dvd_mul_right _ _))⟩
private theorem uDjF {A:K[X]} (h:hasseDeriv 1 A=0) (s:hasseDeriv 2 A=0):
 ∃w:K[X],A=w^4:=by
 rw[hasseDeriv_one] at h
 obtain ⟨v,hv⟩:=(uiP _).mp h
 rw[hv,ulk] at s
 obtain ⟨w,hw⟩:=(uiP _).mp (eq_zero_of_pow_eq_zero s)
 exact ⟨w,by rw[hv,hw,<-pow_mul]⟩
theorem uD2B (fl:(p.r₀*p.r₁).derivative=0) (wz:uwL p=0):∀y:K,∃w:K[X],p.r y=w^4:=by
 obtain ⟨d₀,d₁⟩:=udl.zoy fl
 obtain ⟨h₁,h₀⟩:=uDdU p.cop.symm 2 (by decide) wz
 intro y
 apply uDjF
 ·rw[hasseDeriv_one,LinearJet.Pencil.r,LinearJet.x,derivative_add,derivative_mul,derivative_C,d₀,d₁]
  ring
 unfold Pencil.r LinearJet.x
 rw[C_mul',map_add,map_smul,h₀,h₁,smul_zero,add_zero]
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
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
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ucl
open ucu (nativeExceptional)
open ucg
open udj (regular three)
open ubx (linePow)
section
open ueX.udl (exceptional)
open ubr.LinearJet.Pencil.Reduced
open ubr.LinearJet.Pencil.Reduced.Equiv
open ucD.uc3 (ucL)
theorem nascent {z:K} (d:NativeAt g z (P z) (Az z)):
  nativeExceptional d.D=ueX.udl.exceptional g:=by
 let B:=Finset.univ.filter fun i:I=>g.k i=2
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (fun i=>i∈regular g)
 have gs:B.filter (fun i=>i∈regular g)=regular g:=by
  ext i
  simp[B,udj.regular]
 have no:B.filter (fun i=>i∉regular g)=Finset.univ.filter (fun i=>g.k i=2/\i∉regular g):=by
  unfold B
  rw[Finset.filter_filter]
 rw[gs,no] at eq
 rw[<-ucu.uss d]
 unfold ucu.exceptionalCount ueX.udl.exceptional
 change B.card-_=_
 omega
theorem jPo {z:K} (d:NativeAt g z (P z) (Az z)) (t:K[X]):
  ucL d.D t=(sites g (normalize t)).card:=by
 unfold ucL sites
 rw[d.orders]
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 apply and_congr_right
 intro _
 change t.IsRoot _↔(normalize t).IsRoot _
 rw[Polynomial.dvd_iff_isRoot.symm,Polynomial.dvd_iff_isRoot.symm,dvd_normalize_iff]
def mass (g:Model u₀ u₁ q) (Az:K-> Finset I) (y:K):=
 ((Az y).filter fun i=>g.k i=0).card
theorem xi5 {y:K} (d:NativeAt g y (P y) (Az y)):d.D.a0=mass g Az y:=by
 unfold ubN.a0 mass
 rw[d.fitSet,d.orders]
theorem wvt {y:K} (Az:K-> Finset I):mass g Az y<= count g.k 0:=by
 exact Finset.card_le_card fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
end
section
open ueX.udl (qal Toll weo weZ ufJ A48)
open ubr.LinearJet.Pencil.Reduced
open ubr.LinearJet.Pencil.Reduced.Equiv
open ucD.uc3 (ucL)
open uht (wxi)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
theorem uAc1:
  (p.r₀*p.r₁).derivative.natDegree<=371107:=by
 by_cases a:p.r₀=0
 ·simp[a]
 by_cases b:p.r₁=0
 ·simp[b]
 have aa:=j.b0d
 have bb:=j.b1d
 rw[p.e0,natDegree_mul p.gn (pow_ne_zero _ a),natDegree_pow] at aa
 rw[p.e1,natDegree_mul p.gn (pow_ne_zero _ b),natDegree_pow] at bb
 have h:=natDegree_derivative_le (p.r₀*p.r₁)
 have t:=natDegree_mul_le (p:=p.r₀) (q:=p.r₁)
 omega
def utR (tariff:ℤ) (u:v.Equiv w) (x:Pin f w g P Az) (U₀:K[X]) (ix:ℕ) (y:K):=
 uc3.udI.Ledger.uij (x.d u.z u.hz.mem).D (p.r u.z) v.t U₀ ix
  (2241+mass g Az y+ucL (x.d u.z u.hz.mem).D v.t) (gap u y).natDegree tariff
def Bill (u:v.Equiv w) (x:Pin f w g P Az) (U₀:K[X]) (ix:ℕ) (y:K):=
 uc3.udI.Ledger.uij (x.d u.z u.hz.mem).D (p.r u.z) v.t U₀ ix
  (2241+mass g Az y+ucL (x.d u.z u.hz.mem).D v.t) (gap u y).natDegree 515
end
section
set_option maxHeartbeats 2000000
theorem uChv (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1\/q=2) (win:ResidualWindow g) (wh:g.WF<=5613981)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ->ℕ->Prop} {lite:Bool} {packet:ℕ->ℕ->Prop} (led:zo5 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:zjB (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:100000000000<= W.card)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<81301)
  (p0:ueX.udl.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree<=(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K->ℕ)
  {β:ℕ} (bl:β<=1) (tight:β=0-> p0.tight=true)
  (ready:ub7.ulB.Ready g.F W (g.WF-1048574) ix β)
  (pass:Fit (x.d u.z u.hz.mem).D v.t B o (ub7.Count.ue2 lite d) ix β)
  (cost:B<=6262*(x.d u.z u.hz.mem).D.n0+11630*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B<=57100000\/
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B<=2200*(236160+2*(x.d u.z u.hz.mem).D.n3)+236200000)
  (low:∀ z∈W,B<=6262*mass g Az z+tax z)
  (mode:(o=0/\d=0/\tax=0)\/(o=1/\36<= d/\d<=10010/\
    ∃a:ub7.Graph K q d,a.S=W/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (0x3f8f6dbbef4a0000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i<=3:=by rw[<-a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=ueQ a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=jPo (P:=P) (Az:=Az) a v.t
 have small:=safe.counts73
 have high:B<=120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold Fit at pass
 rw[n0,n1,n3,ex,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at blend
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine ueX.udl.Exc73.wij g hq win.lower wh (by have:=win.height;omega) (u8I _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (ueX.udl.Exc73.u1k g _ _ _ _ p0 ed dd bl tight) ⟨by have:=led.room;omega,small.2⟩ ⟨by omega,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[<- (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[<-ubN.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[<-(pick y hy).fitSet]
  exact (show A48<= ubx.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[<-(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>wxi (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact ueX.udl.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[<-(pick y hy).fitSet]
   exact (show A48<= ubx.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[<-(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=ueX.udl.part g cap
  have te:(three g).card=count g.k 3:=rfl
  change count g.k 0+count g.k 1+count g.k 3+(regular g).card+(ueX.udl.Exc73.uhu g).card=2097152 at eq
  unfold ueX.udl.Exc73.weo ueX.udl.Exc73.weZ ueX.udl.Exc73.ufJ ueX.udl.Exc73.A48
  rw[natDegree_normalize,te]
  omega
theorem uChs (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1\/q=2) (win:ResidualWindow g) (wh:g.WF<=5613981)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ->ℕ->Prop} {lite:Bool} {packet:ℕ->ℕ->Prop} (led:zo5 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:zjB (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:100000000000<= W.card)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<81301)
  (p0:ueX.udl.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree<=(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K->ℕ)
  {β:ℕ} (bl:β<=1) (tight:β=0-> p0.tight=true)
  (ready:ub7.ulB.Ready g.F W (g.WF-1048574) ix β)
  (pass:ukC (x.d u.z u.hz.mem).D v.t B o (ub7.Count.ue2 lite d) ix β)
  (cost:B<=6262*(x.d u.z u.hz.mem).D.n0+11630*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B<=57100000\/
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B<=2200*(236160+2*(x.d u.z u.hz.mem).D.n3)+236200000)
  (low:∀ z∈W,B<=6262*mass g Az z+tax z)
  (mode:(o=0/\d=0/\tax=0)\/(o=1/\36<= d/\d<=10010/\
    ∃a:ub7.Graph K q d,a.S=W/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     a.Passage A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (0x3f8f6dbbef4a0000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i<=3:=by rw[<-a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=ueQ a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=jPo (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B<=120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold ukC at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at blend
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine ueX.udl.wij g hq win.lower wh (by have:=win.height;omega) (u8I _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (ueX.udl.u1k g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[<- (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[<-ubN.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[<-(pick y hy).fitSet]
  exact (show A48<= ubx.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[<-(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>wxi (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact ueX.udl.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[<-(pick y hy).fitSet]
   exact (show A48<= ubx.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[<-(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=ueX.udl.part g cap
  have te:(three g).card=count g.k 3:=rfl
  unfold weo weZ ufJ A48
  rw[natDegree_normalize,te]
  omega
theorem uChu (u:v.Equiv w) (x:Pin f w g P Az)
  (hq:q=1\/q=2) (win:ResidualWindow g) (wh:g.WF<=5613981)
  {U₀:K[X]} {ix:ℕ} {eligible:ℕ->ℕ->Prop} {lite:Bool} {packet:ℕ->ℕ->Prop} (led:zo5 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite packet)
  (safe:zjB (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree ix lite)
  {W:Finset K} (sub:W⊆S) (sz:7000000000<= W.card)
  (gap52:∀z∈W,udD.G_val g.WF g.k (Az z)<81301)
  (p0:ueX.udl.Data g (sites g (normalize v.t)) W P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree<=(normalize v.t).natDegree)
  (o d B:ℕ) (tax:K->ℕ)
  {β:ℕ} (bl:β<=1) (tight:β=0-> p0.tight=true)
  (ready:ub7.ulB.Ready g.F W (g.WF-1048574) ix β)
  (pass:ukC (x.d u.z u.hz.mem).D v.t B o (ub7.Count.ue2 lite d) ix β)
  (cost:B<=6262*(x.d u.z u.hz.mem).D.n0+11630*(p.r u.z).natDegree)
  (tl:8800*v.t.natDegree+B<=57100000\/
   2200*((x.d u.z u.hz.mem).D.W_F-5242874+4*(x.d u.z u.hz.mem).D.n0+2*(x.d u.z u.hz.mem).D.n1)+
   8800*v.t.natDegree+B<=2200*(236160+2*(x.d u.z u.hz.mem).D.n3)+236200000)
  (low:∀ z∈W,B<=6262*mass g Az z+tax z)
  (mode:(o=0/\d=0/\tax=0)\/(o=4/\36<= d/\d<=10010/\
    ∃a:ub7.Graph K q d,a.S=W/\∃A:K[X],A≠0/\A.natDegree<=371107/\
     a.FK2 A g.F BinaryIRSProfile.domain P (normalize v.t) (ub7.Count.ufI lite) tax)):
  FamilyPayment u₀ u₁ q W P Az (0x3f8f6dbbef4a0000*q):=by
 let a:=x.d u.z u.hz.mem
 have cap:∀ i,g.k i<=3:=by rw[<-a.orders];exact x.kcap _ _
 obtain ⟨n0,n1,_,n3⟩:=ueQ a cap
 have ex:=nascent (P:=P) (Az:=Az) a
 have js:=jPo (P:=P) (Az:=Az) a v.t
 have small:=safe.marked B o _ β pass cost
 have high:B<=120000000:=by have:=led.room;omega
 have blend:=safe.blend
 have mid:=safe.mid
 have tr:=led.small
 have eff:=safe.eff
 unfold ukC at pass
 rw[n0,n1,n3,a.weight,js] at pass
 rw[n0,n1,n3,a.weight] at tl
 rw[n0,n1,n3,a.weight,js] at eff
 rw[n0,n1,n3,a.weight,js] at blend
 rw[n0,n1,n3,a.weight,js] at mid
 rw[n0,n1,n3,ex] at small
 rw[n0] at cost
 let pick (y:K) (hy:y∈W):NativeAt g y (P y) (Az y):=x.d y (sub hy)
 refine ueX.udl.jBo g hq win.lower wh (by have:=win.height;omega) (u8I _ _ g.quartic) cap
  _ W P _ p0 (fun i h=>(Finset.mem_filter.mp h).2.1) ed dd 0 B o d ix β lite bl
  (ueX.udl.u1k g _ _ _ _ p0 ed dd bl tight) ⟨by rw[natDegree_normalize];exact small,high⟩ ready ?_ Az
  ?_ ?_ ?_ ?_ ?_ tax ?_ ?_ sz ?_ ?_ ?_ ?_ ?_ mode
 ·rw[natDegree_normalize]
  exact pass
 ·intro y hy
  rw[<- (pick y hy).message]
  exact (pick y hy).D.hPdeg
 ·intro y hy
  have h:=(pick y hy).D.hFvan
  rw[<-ubN.F,(pick y hy).contact,(pick y hy).message] at h
  exact h
 ·intro y hy
  rw[<-(pick y hy).fitSet]
  exact (show A48<= ubx.A by decide).trans (pick y hy).D.hAz_card
 ·intro y hy i
  have h:=(pick y hy).fullFits i
  rw[(pick y hy).fitSet,(pick y hy).message,(pick y hy).received] at h
  exact h
 ·intro y hy i hi
  rw[<-(pick y hy).fitSet]
  exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2)
 ·simpa only [mul_zero,zero_add,mass] using low
 ·exact fun y hy i hk hit=>wxi (pick y hy) i hk hit
 ·intro y hy
  rw[natDegree_normalize]
  rcases tl with tl|tl
  ·have:=gap52 y hy
   omega
  exact ueX.udl.toll g win.lower cap _ _ (by unfold Toll;omega) _ (by
   rw[<-(pick y hy).fitSet]
   exact (show A48<= ubx.A by decide).trans (pick y hy).D.hAz_card)
   (fun i hi=>by
    rw[<-(pick y hy).fitSet]
    exact (pick y hy).forcedFits i (by rw[(pick y hy).orders];exact (Finset.mem_filter.mp hi).2))
 ·rw[natDegree_normalize]
  omega
 all_goals
  have eq:=ueX.udl.part g cap
  have te:(three g).card=count g.k 3:=rfl
  unfold weo weZ ufJ A48
  rw[natDegree_normalize,te]
  omega
end
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
section
theorem qEh (a b:K):
  u.numer a*p.r b+u.numer b*p.r a=p.r u.z*u.wnV a b:=by
 apply mul_right_cancel₀ v.tn
 calc
  _=u.numer a*u.denom b+u.numer b*u.denom a:=by rw[add_mul,mul_assoc,mul_assoc];rfl
  _=u.denom u.z*u.wnV a b:=u.detspec a b
  _=_:=by unfold denom;ring
theorem VjJ {a:K} (ha:a∈u.V):
  (u.numer a).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree+excess v u.z:=by
 have e:(v.u u.z a).natDegree<= v.V.natDegree:=by
  change ((C (u.z^q)+C (a^q))*v.V).natDegree<=_
  rw[<-map_add]
  exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add])
 unfold numer excess
 apply (natDegree_add_le _ _).trans
 refine max_le ?_ ?_
 ·have:=w.pd _ (u.good a ha).mem
  apply natDegree_mul_le.trans
  have d:=natDegree_mul_le (p:=p.r u.z) (q:=v.t)
  norm_num[wY] at *
  omega
 ·norm_num[wY] at *;omega
theorem VrY (x:Pin f w g P Az) (ch:Chosen u g B):
  let D:=(x.d u.z u.hz.mem).D
  (D.gj 2).natDegree+4*excess v u.z+5242874<= D.W_F/\
  (D.gj 1).natDegree+2*excess v u.z+2+5242874<=2097152+D.W_F:=by
 dsimp only
 obtain ⟨a,b⟩:=ch.safe
 have t:=(x.d u.z u.hz.mem).D.hWF_lo
 rw[<-x.a u.z u.hz.mem,<-x.b u.z u.hz.mem,(x.d u.z u.hz.mem).weight]
 rw[(x.d u.z u.hz.mem).weight] at t
 norm_num[wY] at *
 omega
theorem qS5 (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B):
  uh7 (x.d u.z u.hz.mem).D v.t:=by
 refine ⟨v.tn,?_,?_⟩
 ·rw[<-x.m2 u.z u.hz.mem,<-x.m1 u.z u.hz.mem,<-x.a u.z u.hz.mem,<-x.b u.z u.hz.mem,<-x.c u.z u.hz.mem]
  exact u.VIu x hq ch.rt
 ·rw[(x.d u.z u.hz.mem).orders]
  exact fun i hi=>u.uAmk x hq i hi ch.rt
theorem qBo (hq:q=1\/q=2) (ch:Chosen u g B) {a b:K} (ne:a≠b):
  IsCoprime v.t (u.numer a*p.r b+u.numer b*p.r a):=by
 rw[u.qEh,wnV,denom,denom,<-mul_assoc,<-mul_assoc,<-add_mul]
 have gu:IsUnit (gap (q:=q) a b):=(unit47 (gapn hq ne)).mpr (gapd _ _)
 have ug:IsCoprime v.t (v.u a b):=((isCoprime_zero_left.mpr gu).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right v.cop
 exact ch.rt.symm.mul_right (ug.mul_add_right_right _)
set_option maxHeartbeats 480000 in
theorem zVQ (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6<= W.card) (inj:Set.InjOn u.wes W)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  {loss:ℕ} (lostB:∀y∈W,2241+(u.lost x y).card<= loss):
  ugW (x.d u.z u.hz.mem).D W u.numer p.r (p.r u.z) v.t U (excess v u.z) loss:=by
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 refine ⟨u.hz.rn,v.tn,un,ur,ch.rt,ch.rn,(u.qS5 x hq ch).clear,
  u.xkH x (all l hl).mem (all l hl).rx ⟨_,hu⟩ ur,?_,?_,?_,?_,?_⟩
 ·intro y hy
  have d:=all y hy
  exact ⟨d.good.rn,(u.same y d.mem).symm,d.sn,by rw[<-x.a u.z u.hz.mem];exact d.sa,d.st,d.sr⟩
 ·exact fun y hy=>u.VjJ (all y hy).mem
 ·intro y hy
  refine ⟨?_,u.hprofile x ch (all y hy).mem (all y hy).rg hu hc⟩
  rw[<-x.cform p u.z u.hz.mem]
  exact u.wvz x (all y hy).mem
 ·intro y hy
  have hs:=u.many x y (all y hy).mem
  have hm:=lostB y hy
  unfold denom at hs
  omega
 ·intro y hy z hz ne
  rw[u.qEh]
  have n:u.wes y≠u.wes z:=fun eq=>ne (inj hy hz eq)
  exact ⟨mul_ne_zero u.hz.rn (u.detne (all y hy).mem (all z hz).mem n),dvd_mul_right _ _⟩
end
section
open uc3 uc3.udI uc3.udI.Ledger N47 ug2
open ugW (zcop zmap zapply)
local notation "L" =>AlgebraicClosure K
variable {A R:K-> K[X]} {a b c i l:K} {n:ℕ} {o:L}
def umI (A R:K-> K[X]) (a i:K):Prop:=
 a∈u.V/\∃d:K[X],u.numer a=d*A i/\p.r a=d*R i
theorem VR6 (a b:K):u.wnV a b=
 w.P b*u.denom a-w.P a*u.denom b+C (b^q-a^q)*v.V:=by
 rw[sub_eq_add_neg,CharTwo.neg_eq,map_sub,sub_eq_add_neg,CharTwo.neg_eq,add_comm (w.P b*_)]
 unfold wnV Reduced.u LinearJet.x
 rw[add_comm (C (b^q))]
theorem uBPY (a b c:K):
 u.denom a*uhC (fun y=>y^q) w.P a b c=
 C (b^q-a^q)*u.wnV a c-C (c^q-a^q)*u.wnV a b:=by
 rw[u.VR6,u.VR6]
 unfold uhC denom
 simp only[map_sub,Pencil.r,LinearJet.x]
 ring
theorem uAkW (hq:q=1\/q=2) {a b:K} (ne:a≠b):a^q≠b^q:=by
 intro e
 exact gapn hq ne (by change C (a^q)+C (b^q)=0;rw[e,CharTwo.add_self_eq_zero])
theorem uBkq (hq:q=1\/q=2) (ha:a∈u.V) (hb:b∈u.V) (ne:a≠b)
 (bad:excess v u.z≠0):
 (u.wnV a b).natDegree=1048575+(p.r u.z).natDegree+v.t.natDegree+excess v u.z:=by
 have d (s:K) (hs:s∈u.V):(u.denom s).natDegree=(p.r u.z).natDegree+v.t.natDegree:=by
  rw[denom,natDegree_mul (u.good _ hs).rn v.tn,u.same s hs]
 have da:=w.pd _ (u.good a ha).mem
 have db:=w.pd _ (u.good b hb).mem
 have e:(w.P b*u.denom a-w.P a*u.denom b).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  ·rw[d a ha];omega
  ·rw[d b hb];omega
 rw[u.VR6]
 have nc:=sub_ne_zero.mpr (uAkW hq ne.symm)
 have lv:1048575+(p.r u.z).natDegree+v.t.natDegree<v.V.natDegree:=by
  unfold excess wY at bad
  omega
 rw[natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul nc]
 ·unfold excess wY;omega
 rw[natDegree_C_mul nc]
 exact e.trans_lt lv
theorem uAtL {d e:K[X]} (pa:u.numer a=d*A i) (sa:p.r a=d*R i)
 (pb:u.numer b=e*A l) (sb:p.r b=e*R l):
 p.r u.z*u.wnV a b=d*e*dif A R i l:=by
 rw[<-u.qEh,pa,sa,pb,sb,dif]
 ring
theorem uBlU (hq:q=1\/q=2) (ea:u.umI A R a i) (eb:u.umI A R b l)
 (ne:a≠b) (nn:0<n)
 (ok:i≠l->n<=width R v.t (excess v u.z) i l-(dif A R i l).natDegree):
 u.wnV a b≠0->(u.wnV a b).natDegree+n<=1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 intro nz
 obtain ⟨ha,d,pa,sa⟩:=ea
 obtain ⟨hb,e,pb,sb⟩:=eb
 have mul:=u.uAtL pa sa pb sb
 have nd:(d*e)*dif A R i l≠0:=mul ▸ mul_ne_zero u.hz.rn nz
 have dn:=left_ne_zero_of_mul nd
 have df:=right_ne_zero_of_mul nd
 have il:i≠l:=by
  rintro rfl
  exact df (by rw[dif,CharTwo.add_self_eq_zero])
 have o:=ok il
 have dd:=congrArg natDegree mul
 rw[natDegree_mul u.hz.rn nz,natDegree_mul dn df,
    natDegree_mul (left_ne_zero_of_mul dn) (right_ne_zero_of_mul dn)] at dd
 have eh (y:K) (hy:y∈u.V) (m s:K[X]) (h:p.r y=m*s):
   m.natDegree+s.natDegree=(p.r u.z).natDegree:=by
  have h0:m*s≠0:=h ▸ (u.good _ hy).rn
  rw[<-natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),<-h,u.same _ hy]
 have sa':=eh a ha d _ sa
 have sb':=eh b hb e _ sb
 unfold width at o
 by_cases bad:excess v u.z=0
 ·omega
 have:=u.uBkq hq ha hb ne bad
 omega
end
end LinearJet.Pencil.Reduced.Equiv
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
set_option maxHeartbeats 2000000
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
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
private theorem uBBE {D:K[X]} (h:IsCoprime D Ndom) (i:I):
  D.eval (BinaryIRSProfile.domain i)≠0:=by
 intro e
 obtain ⟨a,b,c⟩:=h
 have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
 simp only[eval_add,eval_mul,e,ujw,mul_zero,add_zero,eval_one,zero_ne_one] at t
theorem uArq (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6<= W.card) (y:K) (hy:y∈W):
  1476820<=((uff (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)\
    (Finset.univ.filter fun i=>g.k i=0)).card+
   udl.mass g Az y+ucL (x.d u.z u.hz.mem).D v.t/\
  (udD.G_val g.WF g.k (Az y)<81301->
   let D:=(x.d u.z u.hz.mem).D
   4*1476820+cost D <= (∑i∈uff D (u.numer y) (u.denom y) v.t,ugI.uma D i)+
     4*(udl.mass g Az y+ucL D v.t)+(317461+2*D.n3)):=by
 let d:=x.d y (all y hy).good.mem
 let A:=Finset.univ.filter fun i=>g.k i=0
 let H:=(Az y).filter fun i:I=>g.k i=0
 let T:=Finset.univ.filter fun i:I=>g.k i=1/\v.t.eval (BinaryIRSProfile.domain i)=0
 have n:1476820<= d.D.Az.card:=by have:=d.D.hAz_card;unfold ubx.A at this;omega
 have h:d.D.Az⊆(uff (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t\A)∪(H∪T):=by
  intro i hi
  have sub:W⊆u.V:=fun z h=>(all z h).mem
  by_cases zero:g.k i=0
  ·exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨d.fitSet ▸ hi,zero⟩))
  by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
  ·have low:¬2<= g.k i:=fun hi=>u.uAmk x hq i hi ch.rt t
   exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,t⟩))
  have yn (z:K) (h:z∈W):(u.denom z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (uBBE (all z h).sn i) t
  have zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (uBBE ch.rn i) t
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,?_⟩,by simp[A,zero]⟩)
  have a:=u.rigid x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y
  unfold aligned at a
  rw[numer,x.msg y (all y hy).good.mem,eval_add,eval_mul,d.D.hagree i hi,
   d.received,(x.d u.z u.hz.mem).received]
  change (u.denom u.z).eval _*(_+_)+_=_
  linear_combination a+(u.denom u.z).eval (BinaryIRSProfile.domain i)*
   (u₀ i+y^q*u₁ i)*CharTwo.two_eq_zero (R:=K) -
   (u.denom y).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)*CharTwo.two_eq_zero (R:=K)
 constructor
 ·unfold ucL
  rw[(x.d u.z u.hz.mem).orders,Nat.add_assoc]
  exact n.trans ((Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left (Finset.card_union_le H T) _)))
 intro gap D
 let F:=uff D (u.numer y) (u.denom y) v.t
 have inc:d.D.Az⊆F∪(H∪T):=by
  intro i hi
  rcases Finset.mem_union.mp (h hi) with p|p
  ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mp p).1
  ·exact Finset.mem_union_right _ p
 have gl:udD.G_val D.W_F D.k d.D.Az<81301:=by
  unfold D
  rw[(x.d u.z u.hz.mem).weight,(x.d u.z u.hz.mem).orders,d.fitSet]
  exact gap
 have paid:=ugI.uAz5 D d.D.Az n (x.kcap u.z u.hz.mem) gl
 have pay:(∑i∈d.D.Az,ugI.uma D i)<=∑i∈F∪(H∪T),ugI.uma D i:=
   Finset.sum_le_sum_of_subset inc
 have span:=Finset.sum_union_inter (s₁:=F) (s₂:=H∪T) (f:=ugI.uma D)
 have fee:(∑i∈H∪T,ugI.uma D i)<=4*(H.card+T.card):=by
  apply le_trans (b:=∑_i∈H∪T,(4:ℕ))
  ·apply Finset.sum_le_sum
   intro i _
   unfold ugI.uma
   split_ifs<;>decide
  rw[Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
 have tx:ucL D v.t=T.card:=by unfold ucL D;rw[(x.d u.z u.hz.mem).orders]
 rw[tx]
 change 4*1476820+cost D<=(∑i∈F,ugI.uma D i)+4*(H.card+T.card)+(317461+2*D.n3)
 omega
theorem uxw (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6<= W.card) (y:K) (hy:y∈W):
  1476820<=((uff (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)\
    (Finset.univ.filter fun i=>g.k i=0)).card+
   udl.mass g Az y+ucL (x.d u.z u.hz.mem).D v.t:=
 (u.uArq x hq ch all sz y hy).1
theorem uAwA (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (pa:udK.ueG S 84 f.a)
  (all:∀y∈W,u.Admit B g y) (sz:6<= W.card) (inj:Set.InjOn u.wes W)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (room:v.t.natDegree+excess v u.z<=10000)
  (diag:let D:=(x.d u.z u.hz.mem).D
   uz2 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(2241+D.n0+ucL D v.t)))
  (cheap:let D:=(x.d u.z u.hz.mem).D
   ∀ l c:ℕ,l<=D.n0-> 102875<=D.n0+D.n1+D.n3->
   udI.Ledger.uij D (p.r u.z) v.t U (excess v u.z)
    (2241+l+ucL D v.t) c (uwJ D.n0 D.n1 D.n3))
  (tariff:ℤ) (small:tariff<=515)
  (mid:let D:=(x.d u.z u.hz.mem).D
       42000 < D.n0+D.n1+D.n3-> tariff<=504)
  (bill:∀y∈W,udl.utR tariff u x U (excess v u.z) y):
  (let D:=(x.d u.z u.hz.mem).D
   W.card<=wcM (D.n0+D.n1+D.n3)):=by
 let d:=x.d u.z u.hz.mem
 have fee:=ulf d.D (u.qS5 x hq ch).tn
 have ls (y:K) (hy:y∈W):
   (u.lost x y).card<= udl.mass g Az y+ucL d.D v.t:=by
  have:=u.zU9 x hq ch all sz y hy
  rw[udl.xi5 (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at this
  exact this
 have lm (y:K):udl.mass g Az y<= d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact cp i
  exact (udl.wvt (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge
 have data:=u.zVQ x hq ch all sz inj hu ur hc (loss:=2241+d.D.n0+ucL d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have pair:∀i∈W,∀l∈W,i≠l-> IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
  fun _ _ _ _ ne=>u.qBo hq ch ne
 obtain ⟨ha,hb⟩:=u.VrY x ch
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have tjet50:=u.zCz x hq ch.rt
 refine le_trans (uDK2 (by omega) (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
  data (u.qS5 x hq ch) (fun n=>uhr.uAmf σ n tjet50 (u.qS5 x hq ch)
   (x.chart u.z u.hz.mem) (u.uw8 x hq ch.rt pa (u.qS5 x hq ch))) pair (by lia) diag ha hb (uwJ d.D.n0 d.D.n1 d.D.n3) (wcM (d.D.n0+d.D.n1+d.D.n3)-900000)
  rfl rfl (Finset.univ.filter fun i=>g.k i=0)
  (by unfold ubN.n0;rw[(x.d u.z u.hz.mem).orders])
  (fun i hi=>by rw[(x.d u.z u.hz.mem).orders];exact (Finset.mem_filter.mp hi).2) ?_) (by unfold wcM;split_ifs<;>decide)
 intro y hy
 refine ⟨2241+udl.mass g Az y+ucL d.D v.t,?_,by omega,by have:=lm y;lia,?_⟩
 ·by_cases edge:102875<=d.D.n0+d.D.n1+d.D.n3
  ·exact cheap _ _ (lm y) edge
  ·have outer:¬103000<=d.D.n0+d.D.n1+d.D.n3:=by omega
   have h:=bill y hy
   unfold uwJ
   rw[if_neg outer,if_neg edge]
   unfold udl.utR udI.Ledger.uij at h
   unfold udI.Ledger.uij
   dsimp only at mid
   unfold d at *
   unfold udl.gap at h;clear*-small mid h;split<;>omega
 have h:=u.uxw x hq ch all sz y hy
 unfold denom at h
 have:=ls y hy
 lia
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
