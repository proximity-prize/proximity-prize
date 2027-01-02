import ProximityPrize.SubmissionBinaryLower.GainJet80
import ProximityPrize.SubmissionBinaryLower.RowsJet80
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
private lemma uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)
  (a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (DG.acV (g j) s b J T)) =
  n*(MY m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  DG.aUG m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace bdG
open DC.dyi
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
private lemma u7J{x y u v W R C b paid c:ℕ}{e dt d a:ℤ}
 (h1:u<=2*x)(h2:2*y<=v)(h3:2*(b:ℤ)<=e)(h4:(paid:ℤ)+a<=dt)
 (h5:2*(c:ℤ)<=d)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+e+d-2*a<(u:ℤ)):
 W+C+(c+(b+paid))+y< x+R:=by omega
lemma bOs(q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2700) (430000000*q+2700*H)):ℤ)<=uky q H e β:=by
 have t:=byJ e (β*2700) (430000000*q+2700*H)
 zify at t
 unfold uky
 linarith only[t]
lemma u8x(y:q=1\/q=2)(C:5242874<=f.WF)(wb:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(v:5*q<=mixed q f.F)(l:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β=0)(A:aUI f U S P t p β)
  (wa:464*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=464*422483+B+10800*t.natDegree/\B<=122000000)(E:Type) [Fintype E](n:(2:ℤ)*Fintype.card E<=amx q o d (2*count f.k 0+t.natDegree))
  (z:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=430000000*q
  let W:=amA f U L t.natDegree B+13500*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (FC (tY f U i) 2700 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 2700 232 10870 (T+2700*H))) +
     Fintype.card (Rows e (β*2700) (T+2700*H)⊕E⊕p.aBU 2700 10870 (T+2700*H) 6390 10300) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 2699 q (T-H) 10865) <
    Fintype.card (Tg wY W 2700 q T 10870) +
     ∑ i,Fintype.card (FC (tY f U i-f.k i) 2699 q (T-H)):=by
  let H:=mixed q f.F
  let T:=430000000*q
  let W:=amA f U L t.natDegree B+13500*e
  have g:=u8B f y C U L t.natDegree B o d e β bl height v _ (part f l) z
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have G:464*1674669<=464*(regular f).card+B+10800*t.natDegree:=by have:=part f l;omega
  have hd:1048575*10870<=W/\1048575*10865<=W-f.WF/\f.WF<=W:=by
   unfold W amA ufJ A48
   omega
  obtain⟨hsr,hcr,hWle⟩:=hd
  have Q:q*10870<=T+1:=by rcases y with rfl | rfl<;>decide
  have O:q*10865<=T-H+1:=by rcases y with rfl | rfl<;>omega
  have w (i:I):
    Ka q T H (tY f U i) (f.k i) =
     (Fintype.card (FC (tY f U i) 2700 q T):ℤ) -
      Fintype.card (FC (tY f U i-f.k i) 2699 q (T-H)):=by
   have hd:tY f U i<=7200:=by unfold tY;split_ifs<;>omega
   have M:q*(2700+2*tY f U i)<=T+1:=by rcases y with rfl | rfl<;>omega
   have N:q*(2699+2*(tY f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f U i) (f.k i)
    rcases y with rfl | rfl<;>omega
   have a:=TB (tY f U i) 2700 q T M
   have b:=TB (tY f U i-f.k i) 2699 q (T-H) N
   unfold Ka
   zify [hT] at a b
   linarith only[a,b]
  have x:=(uki wY W 2700 q T 10870 (by decide) hsr).1
  have u:=(uki wY (W-f.WF) 2699 q (T-H) 10865 (by decide) hcr).2
  have V:=un8 W q T hsr Q
  have J:=un5 W f.WF q T H hWle hT hcr O
  let R:= ↥(regular f)
  have m:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have h (r:R):tY f U r.val=3832:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have c:
    (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 2700 232 10870 (T+2700*H))) =
     (regular f).card*(MY 3832 2700 232 10870*(T+2700*H+1)):=by
   exact uvr 3832 2700 232 10870 (T+2700*H) (by decide)
    (by decide) _ (fun r:R=>tY f U r.val) m h
  dsimp only
  rw[f.fw,c,Fintype.card_sum,Fintype.card_sum]
  have j:(aay wY (W-f.WF) 2699 q (T-H) 10865 2:ℤ) +
     2*((∑ i,Ka q T H (tY f U i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 3832 2700 232 10870:ℤ)*((T:ℤ)+2700*H+1) +
      agh q H (count f.k 0) U.card t.natDegree)+amx q o d (2*count f.k 0+t.natDegree)+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (aay wY W 2700 q T 10870 1:ℤ):=by
    rw[un7 f U u1 T H l]
    change (aay 1048575 (W-f.WF) 2699 q (T-H) 10865 2:ℤ)+_+_+_-_ <
     (aay 1048575 W 2700 q T 10870 1:ℤ)
    rw[V,J]
    unfold uhF RF at g
    dsimp only[T,H,W,exceptional,amA] at g ⊢
    push_cast at g ⊢
    linarith only[g]
  simp only[w,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
  have s:(((regular f).card*(MY 3832 2700 232 10870*(T+2700*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 3832 2700 232 10870:ℤ)*((T:ℤ)+2700*H+1):=by
    push_cast;ring
  rw[<-s] at j
  exact u7J x u n A (bOs q H e β) j
end bdG
end ProximityPrize.SubmissionBinaryLower.ueX
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace bdG
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
lemma bAC(hq:q=1\/q=2)(wd:5242874<=f.WF)(wc:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(c:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β=0)(wb:aUI f U S P t p β)
  (wm:464*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=464*422483+B+10800*t.natDegree/\B<=122000000)(E:Type) [Fintype E](we:(2:ℤ)*Fintype.card E<=amx q o d (2*count f.k 0+t.natDegree))
  (C:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (wa:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(wy:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (wq:∀z∈S,A48<=(Az z).card)
  (u:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (n:∀z∈S,three f⊆Az z)
  (V:K->ℕ)(wp:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+V z)
  (l:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2700*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+10800*t.natDegree+(5580*L+B:ℕ)<=330000000)
  (tr:t.natDegree<=6755)(ws:effective f U L t.natDegree B<=24600000000)
  (wx:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2700 21670 wY (effective f U L t.natDegree B)
   (430000000*q+2700*mixed q f.F) 15300 V):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=430000000*q
  let W:=amA f U L t.natDegree B
  let R:=↥(regular f)
  have M:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have y:=u8x f hq wd wc height lower c U S P t p u1 ed dd L B o d e β bl wb wm E we wa
  have wr:T+2700*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have wl:T+2700*H+(10870+4*2700)*H< S.card:=by unfold T H;omega
  have A (z:K)(g:z∈S):U⊆Az z:=by
   intro i v
   apply(u z g i).mpr
   rw[<-udz]
   exact p.force i v z g
  have O:wY*(10870+4*2700)<=W+2700*(f.WF-(wY-1)):=by
   have N:464*1674669<=464*(regular f).card+B+10800*t.natDegree:=by have:=part f c;omega
   unfold W amA ufJ A48 wY
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=DC.jdC
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2700) (q:=q) (T:=T) (H:=H) (J:=10870) (d:=6390)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (tY f U) (ufg f)
   (Subtype.val:R->I) (fun _=>232) (regular f) 232
   (fun i v=>⟨⟨i,v⟩,rfl,rfl⟩)
   (fun i v=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(v (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) U S P t p wr
   (by rw[BF64.card_ext3];omega) wl (by unfold H;omega) (by decide) (by decide)
   (high f) (cRK f U) wx rfl rfl rfl O C y
  clear y O wb C wa
  have G:E.card<=2097152*(42*q):=by
   have wo:Fintype.card R<=2097152:=by
    rw[M];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wo height)
  have wg: ∀ j a,((Q.coeff j).coeff a).natDegree<=430113400*q:=by
   intro j a
   have:T+2700*H<=430113400*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wi:tG Q wY<=26000000000:=by
   have h1:tG Q wY+464*(regular f).card <=
     W+2700*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   have N:464*1674669<=464*(regular f).card+B+10800*t.natDegree:=by have:=part f c;omega
   change W+2700*(f.WF-1048574)<=24600000000 at ws
   omega
  have wf: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z g he
   refine roots z he g (Az z) (deg z g) (wy z g)
    (fun i=>by rw[udz];exact u z g i) (l z g) ?_
   have wj:=un6 f U u1 c wd wc _ (Az z) (le_refl _) (wq z g) (n z g) (A z g)
   unfold W amA
   have hl:=wp z g
   unfold ufJ A48 at wj ⊢
   omega
  have wh:(W:ℤ)=7200*A48-1+464*((regular f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+13400*U.card+10800*t.natDegree+B:=by
   unfold W amA ufJ A48
   omega
  have wn: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=330000000:=by
   intro z g
   have wk (i:I)(v:i∈Az z):
     (7200:ℤ)+2700*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (13400:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i (fun hk h=>l z g i hk v (by rw[h,eval_zero]))
    have hk:=c i
    have b (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold DC.OZ UL tY at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hj:i∈U
    ·have h:=u1 i hj
     have nr:=b (by omega)
     simp[h,hj,three,nr] at o ⊢
     omega
    interval_cases h:f.k i
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
   have m:=Finset.sum_le_sum (fun i v=>wk i v)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (n z g),
    <- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (A z g),
    <- Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at m
   simp only[nsmul_eq_mul] at m
   have wu:=urQ f c (Az z)
   have ww:=tl z g
   rw[<-wu] at ww
   have wv:wY-1<=f.WF:=f.lower
   have x:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wv] at x
   rw[wh,show ((wY-1:ℕ):ℤ)=1048574 by decide] at x
   push_cast at m ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    intro i v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp v).2⟩
   have bb:=wp z g
   omega
  exact⟨Q,E,qn,qd,G,wg,wi,wf,wn⟩
end
section
open ucb
lemma c0H(T:q=1\/q=2)(N:5242874<=f.WF)(M:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(v:5*q<=mixed q f.F)(j:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(W:β=0)(J:aUI f U S P t p β)
  (x:464*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=464*422483+B+10800*t.natDegree/\B<=122000000)
  (w:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (G:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(R:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (C:∀z∈S,A48<=(Az z).card)
  (s:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (r:∀z∈S,three f⊆Az z)
  (a:K->ℕ)(Q:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+a z)
  (m:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (V:7000000000<=S.card)(tl:∀z∈S,2700*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+10800*t.natDegree+(5580*L+B:ℕ)<=330000000)
  (tr:t.natDegree<=6755)(y:effective f U L t.natDegree B<=24600000000)
  (O:count f.k 0+count f.k 1+count f.k 3<=122083)
  (mode:o<=2600/\36<=d/\d<=11650/\
    ∃g:DC.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=382597 /\
     g.cQY o A f.F BinaryIRSProfile.domain P t 1970 a):
  PC u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply bBT T
 have n (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=amx q o d (2*count f.k 0+t.natDegree))(mov:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2700 21670 wY (effective f U L t.natDegree B)
   (430000000*q+2700*mixed q f.F) 15300 a):
   uj2 u₀ u₁ q S P Az:=
  bAC f T N M height v j U S P t p u1 ed dd L B o d e β W J x E cheap w G
    Az deg R C s r a Q m V tl tr y mov
 obtain⟨kl,hlo,hhi,g,ge,A,nz,ad,pa⟩:=mode
 have hc:(2:ℤ)*Fintype.card (DC.aS2.utV q d ⊕ DC.Graph.hYo q d o)<=amx q o d (2*count f.k 0+t.natDegree):=by
  have c:=DC.aS2.u8F q d hlo
  rw[Fintype.card_sum]
  simp only[DC.Graph.hYo,Fintype.card_prod,Fintype.card_fin,amx]
  push_cast
  linarith only[c]
 apply n _ hc
 obtain⟨l,u⟩:=floor f j
 have H:1048575*21670<=effective f U L t.natDegree B:=by
  have:=part f j
  unfold effective amA ufJ A48
  omega
 rw[<-ge]
 refine DC.aS2.bH2 o kl g _ a A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ V)
  (by rw[BF64.card_ext3];decide) (by omega) u y H f.F P t f.slope.le f.invariant pa _ (by omega) f.quartic.le ?_ ?_
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra h
  have b:=(ug4 _ _ _).mp f.fw.le 1 4 i h
  omega
 intro i
 by_cases c:(((f.F.coeff 1).coeff 4).coeff i)=0
 ·simp[c]
 have b:=(ujW _ _ _).mp height 1 4 i c
 omega
