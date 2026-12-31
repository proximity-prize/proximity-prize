import ProximityPrize.SubmissionBinaryLower.GainJet80
import ProximityPrize.SubmissionBinaryLower.RowsJet80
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
private theorem uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (lo:2*m<=J+s)(hi:b<=m)(n:ℕ)(g:R→ℕ)
  (cnt:Fintype.card R=n)(eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace Beam80
open ub7.JetRows80
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
private theorem u7J{x y u v W R C cheap paid tests:ℕ}{ct dt cost discount:ℤ}
 (h1:u<=2*x)(h2:2*y<=v)(h3:2*(cheap:ℤ)<=ct)(h4:(paid:ℤ)+discount<=dt)
 (h5:2*(tests:ℤ)<=cost)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
 W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem tester_cap(q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2700) (430000000*q+2700*H)):ℤ)<=uky q H e β:=by
 have t:=card_bound e (β*2700) (430000000*q+2700*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β=0)(rule:Allowance f U S P t p β)
  (small:464*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=464*418694+B+10800*t.natDegree/\B<=122000000)(E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o d (2*count f.k 0+t.natDegree))
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=430000000*q
  let W:=workload f U L t.natDegree B+13500*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (Seeds (ucC f U i) 2700 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2700 232 10870 (T+2700*H))) +
     Fintype.card (Rows e (β*2700) (T+2700*H)⊕E⊕p.Charge 2700 10870 (T+2700*H) 6390 10300) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2699 q (T-H) 10865) <
    Fintype.card (TotalSlots wY W 2700 q T 10870) +
     ∑ i,Fintype.card (Seeds (ucC f U i-f.k i) 2699 q (T-H)):=by
  let H:=mixed q f.F
  let T:=430000000*q
  let W:=workload f U L t.natDegree B+13500*e
  have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:464*1678458<=464*(regular f).card+B+10800*t.natDegree:=by have:=part f kcap;omega
  have hd:1048575*10870<=W/\1048575*10865<=W-f.WF/\f.WF<=W:=by
   unfold W workload ufJ A48
   omega
  obtain⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*10870<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*10865<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f U i) (f.k i) =
     (Fintype.card (Seeds (ucC f U i) 2700 q T):ℤ) -
      Fintype.card (Seeds (ucC f U i-f.k i) 2699 q (T-H)):=by
   have hd:ucC f U i<=7200:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(2700+2*ucC f U i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2699+2*(ucC f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f U i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f U i) 2700 q T hr1
   have b:=udb (ucC f U i-f.k i) 2699 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 2700 q T 10870 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 2699 q (T-H) 10865 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f U r.val=3832:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2700 232 10870 (T+2700*H))) =
     (regular f).card*(feeRows 3832 2700 232 10870*(T+2700*H+1)):=by
   exact uvr 3832 2700 232 10870 (T+2700*H) (by decide)
    (by decide) _ (fun r:R=>ucC f U r.val) hRcard hRdepth
  dsimp only
  rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
  have hlin:(linearDimension wY (W-f.WF) 2699 q (T-H) 10865 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 3832 2700 232 10870:ℤ)*((T:ℤ)+2700*H+1) +
      slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d (2*count f.k 0+t.natDegree)+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (linearDimension wY W 2700 q T 10870 1:ℤ):=by
    rw[un7 f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2699 q (T-H) 10865 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 2700 q T 10870 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at hpos
    dsimp only[T,H,W,exceptional,workload] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 3832 2700 232 10870*(T+2700*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 3832 2700 232 10870:ℤ)*((T:ℤ)+2700*H+1):=by
    push_cast;ring
  rw[<-hcast] at hlin
  exact u7J hlow hhigh cheap rule (tester_cap q H e β) hlin
end Beam80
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace Beam80
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
theorem cert51(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β=0)(rule:Allowance f U S P t p β)
  (small:464*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=464*418694+B+10800*t.natDegree/\B<=122000000)(E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o d (2*count f.k 0+t.natDegree))
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ)(low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2700*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+10800*t.natDegree+(5580*L+B:ℕ)<=330000000)
  (tr:t.natDegree<=6565)(eff:effective f U L t.natDegree B<=24600000000)
  (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2700 21670 wY (effective f U L t.natDegree B)
   (430000000*q+2700*mixed q f.F) 15300 gain):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=430000000*q
  let W:=workload f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+2700*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have hsize:T+2700*H+(10870+4*2700)*H< S.card:=by unfold T H;omega
  have joint (z:K)(hz:z∈S):U⊆Az z:=by
   intro i hi
   apply(agree z hz i).mpr
   rw[<-udz]
   exact p.force i hi z hz
  have edge:wY*(10870+4*2700)<=W+2700*(f.WF-(wY-1)):=by
   have hRegLo:464*1678458<=464*(regular f).card+B+10800*t.natDegree:=by have:=part f kcap;omega
   unfold W workload ufJ A48 wY
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXG80
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2700) (q:=q) (T:=T) (H:=H) (J:=10870) (d:=6390)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
   (Subtype.val:R->I) (fun _=>232) (regular f) 232
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) U S P t p room
   (by rw[BF64.card_ext3];omega) hsize (by unfold H;omega) (by decide) (by decide)
   (high f) (high_ord f U) mov rfl rfl rfl edge ready hsurp
  clear hsurp edge rule ready pass
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=430113400*q:=by
   intro j a
   have:T+2700*H<=430113400*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have hWmax:ubm Q wY<=26000000000:=by
   have h1:ubm Q wY+464*(regular f).card <=
     W+2700*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   have hRegLo:464*1678458<=464*(regular f).card+B+10800*t.natDegree:=by have:=part f kcap;omega
   change W+2700*(f.WF-1048574)<=24600000000 at eff
   omega
  have hRoot: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   refine roots z he hz (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i) (unitfit z hz) ?_
   have hload:=un6 f U u1 kcap wfLo wfHi _ (Az z) (le_refl _) (many z hz) (forced z hz) (joint z hz)
   unfold W workload
   have hl:=low z hz
   unfold ufJ A48 at hload ⊢
   omega
  have hWint:(W:ℤ)=7200*A48-1+464*((regular f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+13400*U.card+10800*t.natDegree+B:=by
   unfold W workload ufJ A48
   omega
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=330000000:=by
   intro z hz
   have hsite (i:I)(hi:i∈Az z):
     (7200:ℤ)+2700*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (13400:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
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
  exact⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩
end
section
open ucb
theorem pay71(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β=0)(rule:Allowance f U S P t p β)
  (small:464*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=464*418694+B+10800*t.natDegree/\B<=122000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ)(low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2700*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+10800*t.natDegree+(5580*L+B:ℕ)<=330000000)
  (tr:t.natDegree<=6565)(eff:effective f U L t.natDegree B<=24600000000)
  (sparse:count f.k 0+count f.k 1+count f.k 3<=118694)
  (mode:o<=2600/\36<=d/\d<=11315/\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=380289 /\
     g.Credit80 o A f.F BinaryIRSProfile.domain P t 1970 gain):
  FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o d (2*count f.k 0+t.natDegree))(mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2700 21670 wY (effective f U L t.natDegree B)
   (430000000*q+2700*mixed q f.F) 15300 gain):
   uj2 u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit sz tl tr eff mov
 obtain⟨kl,hlo,hhi,g,ge,A,nz,ad,pa⟩:=mode
 have hc:(2:ℤ)*Fintype.card (ub7.Price80.utV q d ⊕ ub7.Graph.Tail80 q d o)<=graphBill q o d (2*count f.k 0+t.natDegree):=by
  have c:=ub7.Price80.u8F q d hlo
  rw[Fintype.card_sum]
  simp only[ub7.Graph.Tail80,Fintype.card_prod,Fintype.card_fin,graphBill]
  push_cast
  linarith only[c]
 apply enough _ hc
 obtain⟨l,u⟩:=floor f kcap
 have H:1048575*21670<=effective f U L t.natDegree B:=by
  have:=part f kcap
  unfold effective workload ufJ A48
  omega
 rw[<-ge]
 exact ub7.Price80.travel o kl g _ gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) u eff H f.F P t f.slope.le f.invariant pa _ (by omega)
end
end Beam80
end ProximityPrize.SubmissionBinaryLower.ueX
end
