import ProximityPrize.SubmissionBinaryLower.FourthCuts62
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
import ProximityPrize.SubmissionBinaryLower.BlendStamp60
import ProximityPrize.SubmissionBinaryLower.PlainSharp60
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ucF udH
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
local notation (priority := high) "X" => Polynomial.X
/-- The two ordinate bounds before and after the shear control total degree.
Undo the shear on each diagonal separately, before taking the resultant. -/
theorem shearTotal77 {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
 {G:Polynomial (Polynomial R)} {s J:ℕ} (r:F) (hs:G.natDegree<=s)
 (cap:(changedOrdinate r G).natDegree<=J) :
 ∀ k j,J+s<k+j->(G.coeff k).coeff j=0:=by
 let P:=shift r (baseChange (F:=F) G)
 have vert:P.natDegree<=s:=by
  change (taylor (C r*X) (baseChange (F:=F) G)).natDegree<=s
  rw[natDegree_taylor,uASA]
  exact hs
 have horiz:∀k,(P.coeff k).natDegree≤J:=(u97 r G J).mp cap
 have diag:∀ k j,k+j>J+s->(P.coeff k).coeff j=0:=by
  intro k j large
  by_cases hk:s<k
  ·rw[coeff_eq_zero_of_natDegree_lt (vert.trans_lt hk),coeff_zero]
  ·exact coeff_eq_zero_of_natDegree_lt ((horiz k).trans_lt (by clear * - hk large;omega))
 have undo:shift (-r) P=baseChange (F:=F) G:=by
  change taylor (C (-r)*X) (taylor (C r*X) (baseChange (F:=F) G))=_
  rw[taylor_taylor,map_neg,neg_mul,neg_add_cancel,taylor_zero]
 have eq:baseChange (F:=F) G=∑n∈Finset.range (J+s+1),shift (-r) (piece n P):=by
  rw[<-map_sum,piece_sum P (J+s) diag,undo]
 intro k j large
 apply IsFractionRing.injective R F
 rw[map_zero,<-Polynomial.coeff_map,<-baseCoeff,eq]
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n hn
 have dim:=Finset.mem_range.mp hn
 exact uAUP (u2e n P) (-r) k j (by clear * - dim large;omega)
end ProximityPrize.SubmissionBinaryLower.udR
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
namespace uiv
open ub7.u3Z
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
def pass77 (t n m v J z i B price:ℕ):Prop:=
 31751832596176+121346493*v+price <
 100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*B
private theorem endpoints77 (q H t n m v R E J z i B price:ℕ)
 (part:n+m+v+R+E=2097152) (pass:pass77 t n m v J z i B price)
 (hq:q=1\/q=2) (ht:H=5*q\/H=42*q) :
 (q:ℤ)*(97996242*(price+100)) <
 uhF q (7200*A48-1+382*(R:ℤ)+1400*v+12322*J+8800*z+B) ((t:ℤ)+5242874)
  H n m v R E J z 0 0 i 0:=by
 have nr:(R:ℤ)=2097152-(n:ℤ)-m-v-E:=by clear * - part;omega
 rcases ht with rfl|rfl <;> rcases hq with rfl|rfl <;>
  norm_num [pass77,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,wee,
   ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,
   ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,nr] at pass ⊢ <;>
  (clear * - pass;omega)
theorem graph77 (q H t n m v R E J z i B k d:ℕ)
 (part:n+m+v+R+E=2097152) (pass:pass77 t n m v J z i B (ub7.Graph.toll77 k d))
 (hk:k<=1500) (hq:q=1\/q=2) (lo:5*q<=H) (hi:H<=42*q) :
 (q:ℤ)*(ub7.Graph.fee77 k d:ℤ) <
 uhF q (7200*A48-1+382*(R:ℤ)+1400*v+12322*J+8800*z+B) ((t:ℤ)+5242874)
  H n m v R E J z 0 0 i 0:=by
 let V (h:ℕ):=uhF q (7200*A48-1+382*(R:ℤ)+1400*v+12322*J+8800*z+B) ((t:ℤ)+5242874)
  h n m v R E J z 0 0 i 0
 let C:ℤ:=(q:ℤ)*(97996242*((ub7.Graph.toll77 k d:ℤ)+100))
 have left:C<V (5*q):=endpoints77 _ _ _ _ _ _ _ _ _ _ _ _ _ part pass hq (.inl rfl)
 have right:C<V (42*q):=endpoints77 _ _ _ _ _ _ _ _ _ _ _ _ _ part pass hq (.inr rfl)
 have linear:37*(q:ℤ)*(V H-C)=
  (42*(q:ℤ)-H)*(V (5*q)-C)+((H:ℤ)-5*q)*(V (42*q)-C):=by
  unfold V uhF ueB ula uky uhE uc6 slot
  push_cast
  ring
 have bound:(q:ℤ)*(ub7.Graph.fee77 k d:ℤ)<=C:=by
  unfold C
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  exact_mod_cast ub7.Graph.fee77_le k d hk
 refine lt_of_le_of_lt bound ?_
 change C<V H
 have a:0<=42*(q:ℤ)-H:=by clear * - hi;omega
 have b:0<=(H:ℤ)-5*q:=by clear * - lo;omega
 have strict:0<37*(q:ℤ)*(V H-C):=by
  rw [linear]
  rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q by clear * - hq;omega) with l|r
  ·exact add_pos_of_pos_of_nonneg (mul_pos l (sub_pos.mpr left)) (mul_nonneg b (sub_nonneg.mpr right.le))
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg a (sub_nonneg.mpr left.le)) (mul_pos r (sub_pos.mpr right))
 exact sub_pos.mp (pos_of_mul_pos_right strict (by positivity))
def spend77 (q o d k:ℕ):ℤ:=
 (q:ℤ)*(if 2<=o then 0x793d5f33b1e2ed0+0xbcdfb06eb725d0*d+
  2*(k:ℤ)*(2*(k:ℤ)+1)*(38000000000+460114800*d)
  else 0x793d5f33b1e2ed0*o+0xbcdfb06eb725d0*d)
def invoice77 (t n m v L J z B o d e β k:ℕ):Prop:=
 (k=ub7.Graph.k76 d/\ugR t n m v L J z B o d e β)\/
 (o=4/\β=0/\L=0/\k<=1500/\pass77 t n m v J z e B (ub7.Graph.toll77 k d))
theorem spend77_four (q d k:ℕ) :
 spend77 q 4 d k=(q:ℤ)*(ub7.Graph.fee77 k d:ℤ):=by
 simp only [spend77,if_pos (show 2<=(4:ℕ) by decide),ub7.Graph.fee77]
 push_cast
 rfl
theorem toll77_bound {d j k:ℕ} (h:(j,k)∈ub7.Graph.steps77 d) (cap:d<=10400) :
 ub7.Graph.toll77 k d<=184500000000+545000000*d:=by
 unfold ub7.Graph.steps77 at h
 split_ifs at h with r1 r2 r3 <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
 ·rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [ub7.Graph.toll77] <;> (clear * - r1;omega)
 ·rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   norm_num [ub7.Graph.toll77] <;> (clear * - r2;omega)
 ·rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   norm_num [ub7.Graph.toll77] <;> (clear * - r3;omega)
 ·rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   norm_num [ub7.Graph.toll77] <;> (clear * - cap;omega)
theorem mark77 (t n m v L J z B o d e β k:ℕ) (jt:J<=z) (l0:L=0)
 (h:invoice77 t n m v L J z B o d e β k) :
 31751832596176+121346493*v<=100000000*t+130003752*n+125922976*m+
  478575429*z+226996932*e+91946*B:=by
 rcases h with ⟨_,h⟩|⟨_,_,_,_,h⟩
 ·unfold ugR wya at h
  clear * - jt l0 h
  split_ifs at h <;> omega
 ·unfold pass77 at h
  clear * - jt h
  omega
theorem receipt77 (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (U:Finset I) (L dt B o d e β k:ℕ)
 (bl:β<=1) (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F)
 (E:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+E=2097152)
 (pass:invoice77 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β k):
 spend77 q o d k < uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
  (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card E U.card dt 0 0 e β:=by
 rcases pass with ⟨rfl,paid⟩|⟨rfl,rfl,rfl,hk,paid⟩
 ·have good:=u8B f hq wfLo U L dt B o d e β bl height lower E part paid
  change wee q o d < _
  unfold uhF ueB at good ⊢
  rw [show wee q 0 0=0 by simp [wee],sub_zero]
  exact (show ∀a b c d:ℤ,0<a-b+c-d->b<a+c-d by
   intro a b c d h
   clear * - h
   omega) _ _ _ _ good
 rw [spend77_four]
 have good:=graph77 q (mixed q f.F) (f.WF-5242874) _ _ _ _ _ _ _ _ _ k d part paid hk hq lower height
 have wt:((ufJ f U 0+8800*dt+B:ℕ):ℤ)=7200*A48-1+382*((regular f).card:ℤ)+
  1400*(count f.k 3:ℤ)+12322*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  clear * - hc
  omega
 have wf:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by clear * - wfLo;omega
 rw [wf] at good
 rw [wt]
 exact good
private theorem u7J {x y u v W R C cheap paid tests:ℕ} {ct dt cost discount:ℤ}
 (h1:u<=2*x) (h2:2*y<=v) (h3:2*(cheap:ℤ)<=ct) (h4:(paid:ℤ)+discount<=dt)
 (h5:2*(tests:ℤ)<=cost)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
 W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem wwL (q H e β:ℕ):
 2*(Fintype.card (Rows e (β*2200) (460000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=wt5 e (β*2200) (460000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β k:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
 (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=spend77 q o d k)
 (pass:invoice77 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β k):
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
 have hpos:=receipt77 f hq wfLo U L t.natDegree B o d e β k bl height lower _ (part f kcap) pass
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hRegLo:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
 have hd:1048575*10789<=W/\1048575*10784<=W-f.WF/\f.WF<=W:=by
  unfold W weZ ufJ A48
  omega
 obtain ⟨hsr,hcr,hWle⟩:=hd
 have hrt:q*10789<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*10784<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
  uc6 q T H (ucC f U i) (f.k i)=
   (Fintype.card (Seeds (ucC f U i) 2200 q T):ℤ) -
    Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
  have hd:ucC f U i<=7200:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(2200+2*ucC f U i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(2199+2*(ucC f U i-f.k i))<=T-H+1:=by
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
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f U r.val=3791:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have hTestsSum:
  (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 191 10789 (T+2200*H)))=
   (regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):=by
  exact uvr 3791 2200 191 10789 (T+2200*H) (by decide)
   (by decide) _ (fun r:R=>ucC f U r.val) hRcard hRdepth
 dsimp only
 rw[f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
 have hlin:(linearDimension wY (W-f.WF) 2199 q (T-H) 10784 2:ℤ) +
  2*((∑ i,uc6 q T H (ucC f U i) (f.k i)) +
   ((regular f).card:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
   slot q H (count f.k 0) U.card t.natDegree)+spend77 q o d k+
    uky q H e β-2*ula q H U.card t.natDegree β <
  (linearDimension wY W 2200 q T 10789 1:ℤ):=by
  rw[un7 f U u1 T H kcap]
  change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 10784 2:ℤ)+_+_+_-_ <
   (linearDimension 1048575 W 2200 q T 10789 1:ℤ)
  rw[hse,hce]
  unfold uhF ueB at hpos
  rw [show wee q 0 0=0 by simp [wee],sub_zero] at hpos
  dsimp only[T,H,W,exceptional,weZ] at hpos ⊢
  push_cast at hpos ⊢
  linarith only[hpos]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 have hcast:(((regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):ℕ):ℤ)=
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
theorem zw1 (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β k:ℕ) (bl:β<=1) (rule:wiG f U S P t p β)
 (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=spend77 q o d k)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:invoice77 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β k)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:7000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=244660000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=21805000000)
 (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 2200 19589 wY (weo f U L t.natDegree B)
  (460000000*q+2200*mixed q f.F) 12990 gain):uj2 u₀ u₁ q S P Az:=by
 let H:=mixed q f.F
 let T:=460000000*q
 let W:=weZ f U L t.natDegree B
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β k bl rule small E cheap pass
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
 have edge:wY*(10789+4*2200)<=W+2200*(f.WF-(wY-1)):=by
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
  have h1:ubm Q wY+382*(regular f).card<=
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
  2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=244660000:=by
  intro z hz
  have hsite (i:I) (hi:i∈Az z):
   (7200:ℤ)+2200*ucU.charge (f.k i) +
    (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (12322:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0)<=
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
 (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:100000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=244660000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=21805000000)
 (mid:weo f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21980000000+4000*13000)
 (cap:weo f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22225000000+13028*13000)
 (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<=d/\d<=10400/\
  ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=373553/\
   g.Passage A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain)):
 FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=wee q o (ub7.ufN.ue2 lite d)) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 2200 19589 wY (weo f U L t.natDegree B)
  (460000000*q+2200*mixed q f.F) 12990 gain):
  uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β (ub7.Graph.k76 (ub7.ufN.ue2 lite d)) bl rule small E cheap ready (.inl ⟨rfl,pass⟩)
   Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[wee,ub7.ufN.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.ufN.ufI lite) 19589 q (ub7.ufN.height (d+1)))<=wee q 1 (ub7.ufN.ue2 lite d):=by
  simp only[wee,Nat.cast_one,mul_one,if_neg (by decide:¬(2:ℕ)<=1)]
  exact ub7.ufN.u1q lite q d hlo
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000<=weo f U L t.natDegree B:=by
  have:=part f kcap
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.ufN.u7L (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
theorem jBo (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F) (kcap:∀i,f.k i<=3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 (L B o d e β:ℕ) (lite:Bool) (k:ℕ) (hk:k<=2600) (bl:β<=1) (rule:wiG f U S P t p β)
 (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=120000000)
 (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
 (pass:invoice77 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β k)
 (Az:K->Finset I) (deg:∀z∈S,(P z).natDegree<=wY) (van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
 (many:∀z∈S,A48<=(Az z).card)
 (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced:∀z∈S,three f⊆Az z)
 (gain:K->ℕ) (low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
 (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (sz:7000000000<=S.card) (tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=244660000)
 (tr:t.natDegree<=6000) (eff:weo f U L t.natDegree B<=21805000000)
 (mid:weo f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21980000000+4000*13000)
 (cap:weo f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22225000000+13028*13000)
 (mode:(o=0/\d=0/\gain=0)\/(o=4/\36<=d/\d<=10400/\
  ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=373553/\
   g.FVo A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain k)):
 FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 apply qaU hq
 have enough (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E<=spend77 q o (ub7.ufN.ue2 lite d) k) (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) S P t 2200 19589 wY (weo f U L t.natDegree B)
  (460000000*q+2200*mixed q f.F) 12990 gain):
  uj2 u₀ u₁ q S P Az:=
  zw1 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β k bl rule small E cheap ready pass
   Az deg van many agree forced gain low unitfit sz tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[spend77,ub7.ufN.ue2]) (ub7.FdD _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.ufN.ufI lite) 19589 q (ub7.ufN.height (d+1)) ⊕ ub7.Graph.qEiAt k q d)<=spend77 q 4 (ub7.ufN.ue2 lite d) k:=by
  have c:=ub7.ufN.u1q lite q d hlo
  have rd:ub7.ufN.ue2 lite d=d:=by
   unfold ub7.ufN.ue2
   split_ifs<;>omega
  rw[Fintype.card_sum,rd]
  simp only[ub7.Graph.qEiAt,Fintype.card_prod,Fintype.card_fin,spend77,if_pos (by decide:(2:ℕ)<=4)]
  rw[rd] at c
  push_cast
  linarith only[c]
 apply enough _ hc
 obtain ⟨l,u⟩:=floor f kcap
 have H:20500000000<=weo f U L t.natDegree B:=by
  have:=part f kcap
  unfold weo weZ ufJ A48
  omega
 rw[<-ge]
 exact ub7.ufN.uAenAt k hk (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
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
def A48:ℕ:=1476740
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
 (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5616427)
 (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<=Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
 :
 ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
  ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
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
 have hsum:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ)=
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
 ⟨true,1489,9619623359,163,94,428071,15304085991,(if q=1 then 24921612198 else 42192276707),0,0⟩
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
theorem u1k (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
 {β:ℕ} (bl:β<=1) (tight:β=0->p.tight=true):
 (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
  (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(260000000*q+2200*mixed q f.F+1)
  <=slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have le:p.E.natDegree<=t.natDegree:=by omega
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
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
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
noncomputable def weo (U:Finset I) (L dt B:ℕ):=weZ f U L dt B+2200*(f.WF-1048574)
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
 31791271968695+120384519*n₃+8807519647*o+555162605*d <
 100000000*t+138041932*n₀+129266907*n₁+511442709*L+217246502*M+148387888*dt+81674*B+2298235*E+
  (if β=0 then 176774920*e+12129838*dt+32373060*M else 159070331*e)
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
def wiG (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
 (Fintype.card (p.Charge 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β<=
  slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<=f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
 (height:mixed q f.F<=42*q) (lower:5*q<=mixed q f.F)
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
 (gs:G.natDegree<=1860) (gw:wdeg 1048575 G<=W+9300*e)
 (wc:ubm (F.resultant G 1 1860) 1048575<=W+1860*H)
 (z:K) (hz:z∈S) (P:K[X]) (pd:P.natDegree<=1048575)
 (onF:evalContact (ubu F z) P=0):
 (evalContact (ubu G z) P).natDegree<=W:=by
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
   _=∑ _k∈Finset.range 12150,4650*e:=by
    refine Finset.sum_congr rfl fun k hk=>?_
    rw[Finset.mem_range] at hk
    simp[height,show k<=12149 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 12150 19590,(height e extra k:ℤ))<=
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
 (lo:1048575*k<=E)
 (nz:E< a+1048575*k)
 (even:(a+H*k)%2=0)
 (cap:a+1048575*k<=E+9300*e)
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
 ∀ L:ℕ,L<1860->∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0/\
  C u*Q=h^(1860-L)*P+R/\P.natDegree<=12149+extra+4*L/\
  Cap D B R/\B+(L+1)*e<=u.natDegree+E+21449*e
theorem wwx (h Q:K[X][X]) (w e H E k a extra:ℕ)
 (ep:0< e) (corner:Corner Q w (w+e) k a)
 (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
 (tc:wl5 h Q (w+e) E e extra)
 (kb:k<=19589) (cap:a+(w+e)*k<=E+21449*e):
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
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<=J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private theorem wq7 {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private theorem znc {h:K[X][X]} {D s J B β L:ℕ}
 {I:Type} {S:Finset I} {f:I->K[X][X]}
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
 (gs:g.natDegree+j<=J) (dd:δ.natDegree<=5+β) (ad:A.natDegree<=1+β)
 (hd:h.natDegree<=4) (js:j<=s) (lj:l<=j) (ll:l<=L):
 (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<=J+β*s+4*L:=by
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
 (de:e<=D-1) (js:j<=s) (lj:l<=j) (ll:L< l) (gb:B+j*(D-1)<=W):
 (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H<=
  W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e ll
 zify [js,lj,de] at b gb ⊢
 linarith only[b,gb]
private theorem zvA {f h g:K[X][X]} {W D H e s j J β L:ℕ}
 (t:Shift f h D H e β)
 (hc:Cap D H h) (hd:h.natDegree<=4) (de:e<=D-1) (js:j<=s) (ls:L<=s)
 (gs:g.natDegree+j<=J) (gb:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<=W):
 Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel js]]
  ring
 rw[form,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply znc
 intro l hl
 have lj:l<=j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases ll:l<=L
 ·refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
   lowDegree gs t.dd t.ad hd js lj ll,Cap.zero⟩
  have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[cp];ring
 ·by_cases gz:g=0
  ·simp only[gz,mul_zero,zero_mul];exact wq7
  have ww:j*(D-1)<=W:=by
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
 (gw:wdeg (1048575+e) G<=W+21449*e)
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
 (gw:wdeg 1048575 G<=W+9300*e) (gt:totalDegree G<=12149):
 wdeg (1048575+e) G<=W+21449*e:=by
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
 have base:a+j*1048575+l*1048574<=W+9300*e:=w
 clear*-base high
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base high
 rw[add_assoc W,<-add_mul 9300] at h
 convert h using 1
 ac_rfl
private theorem FuQ (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
 (lo:1048575*19589<=W+1860*H) (ep:0< e)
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
 (lo:1048575*19589<=W+1860*H) (ep:0< e)
 (p:Roof F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 1860)
 (gw:wdeg 1048575 G<=W+9300*e) (gt:totalDegree G<=12149)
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
def check (E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*1860) top->K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
 (test:check E H e β top Q=0)
 (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
 (z:K) (k:Fin 19590) (j:Fin (height e (β*1860) k)):
 ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<=top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[wjN,coeff_map,t,map_zero]
end
theorem ztU (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
 (lo:1048575*19589<=W+1860*H) (m:many F H e β top)
 (lf:F.natDegree<=1) (df:contactDeriv F=0)
 (gs:G.natDegree<=1860) (dg:contactDeriv G=0)
 (gw:wdeg 1048575 G<=W+9300*e) (gt:totalDegree G<=12149)
 (Q:Tri K) (eq:Q=F.resultant G 1 1860)
 (qd:Q.natDegree<=19589)
 (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
 (old:ubm Q 1048575<=W+1860*H+9300*e)
 (test:check (W+1860*H) H e β top Q=0):
 ubm Q 1048575<=W+1860*H:=by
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
 {S:Finset K} {P:K->K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace wfu
variable (p:wfu F x y k U S P t H)
set_option maxHeartbeats 2000000 in
theorem gradedRows77 [Fintype K] {E:Type} (w W WF s q T J d b:ℕ) (bonus:K->ℕ) (h:ℕ)
 (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
 (hw:1< w) (lf:F.natDegree<=1) (df:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (hy:∀i,(y i).natDegree<=q) (hf:mixed q F<=H)
 (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
 (size:T+s*H+(J+s+4*s)*H< S.card) (qh:q<=H) (even:s%2=0):
 ∃A:Global K w W s q T→ₗ[K] (E⊕p.Charge s (J+s) (T+s*H) d b->K),
  ∀u:Global K w W s q T,totalDegree (source q T u)<=J+s->
  F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s->
  (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h)->
  A u=0->wpF F (source q T u) x y k U S P t s d b/\Moved x S P t bonus F (source q T u)/\
   ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨at₁,lt⟩:=p.gate s (J+s) (T+s*H) d b q lf df hy hf room tr size qh (Nat.le_add_left _ _) even
 refine ⟨(stack av at₁).comp (raw F w W s q T),?_⟩
 intro u td qn qd ord tests
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tv,tt⟩:=wrI av at₁ Q tests
 obtain ⟨dg,gs,gw,gz⟩:=unI ((by decide:0<1).trans hw) u
 have wt:=ubo.uv9 F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  clear * - hh hl
  omega
 have h:ubm Q w<=W+s*(WF-(w-1)):=by
  simpa only [one_mul] using uu4 F G w WF W 1 s fweight gw (by simpa using hwf)
 have lax:Q.natDegree<=J+s+4*s:=by
  change Q.natDegree<=J+4*s at qd
  clear * - qd
  omega
 refine ⟨lt G gs dg td Q rfl qn lax zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
 intro j
 by_cases hj:Q.coeff j=0
 ·simp[hj]
 exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans h)
set_option maxHeartbeats 2000000 in
theorem uBOuH [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K->ℕ) (h:ℕ)
 (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
 (hw:1< w) (lf:F.natDegree<=1) (df:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (hy:∀i,(y i).natDegree<=q) (hf:mixed q F<=H)
 (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
 (size:T+s*H+(J+4*s)*H< S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
 (ww:w=1048575) (ss:s=1860) (jj:J=12149)
 (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β):
 ∃A:Global K w (W+9300*e) s q T→ₗ[K] (Rows e (β*1860) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b->K),
  ∀u:Global K w (W+9300*e) s q T,totalDegree (source q T u)<=J->
  F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s->
  (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h)->
  A u=0->wpF F (source q T u) x y k U S P t s d b/\Moved x S P t bonus F (source q T u)/\
   ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
 let c:Tri K→ₗ[K] (Rows e (β*1860) (T+s*H)->K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av at₁)).comp (raw F w (W+9300*e) s q T),?_⟩
 intro u td qn qd ord tests
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tc,tx⟩:=wrI c (stack av at₁) Q tests
 obtain ⟨tv,tt⟩:=wrI av at₁ Q tx
 obtain ⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=ubo.uv9 F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:ubm Q w<=W+s*(WF-(w-1)):=by
  have old:ubm Q w<=W+s*(WF-(w-1))+9300*e:=by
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
   _=∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,<-eq,<-Finset.sum_add_distrib]
 calc
  _=∑_∈Finset.range 19590,(3720:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem Vd1 (d l:ℕ) (le:l<=d):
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
 have E:zqh 1860 12149 i<=zqg 1860 12149 i/\zqg 1860 12149 i<=3720:=by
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
   _=∑_∈Finset.range 12150,3720:=Finset.sum_congr rfl fun k hk=>by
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
   _=∑_∈Finset.range 6324,3720:=Finset.sum_congr rfl fun k hk=>by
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
  (24501000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
 else if k<10776 then
  (24321000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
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
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
 (bound:∀k∈Finset.Ico i j,
  (4:ℤ)*(5250-free 2200 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
 48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<=d):
 ∑ k∈Finset.range 22338,charge d k<=0x253fcf446e6a0e8+0x25eef40de1c4e8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24510000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24321000002+260114800*(d:ℤ)+210000000-2049000*15776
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
theorem price (q d:ℕ) (lo:36<=d):
 (2:ℤ)*Fintype.card (Rows q d)<=q*(0x4a7f9e88dcd41d0+0x4bdde81bc389d0*(d:ℤ)):=by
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
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
 (bound:∀k∈Finset.Ico i j,
  (4:ℤ)*(8880-free 2200 1776 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
 48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<=d):
 ∑ k∈Finset.range 22338,uji d k<=0x3a1fc026478e594+0x461e8ab8b965c0*(d:ℤ):=by
 have z: ∑ k∈Finset.range 1696,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8880-free 2200 1776 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24510000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24501000002+260114800*(d:ℤ)+210000000-2049000*15776
 let g:ℤ:=24321000002+260114800*(d:ℤ)+210000000-2049000*15776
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
theorem u8F (q d:ℕ) (lo:36<=d):
 (2:ℤ)*Fintype.card (utV q d)<=q*(0x743f804c8f1cb28+0x8c3d157172cb80*(d:ℤ)):=by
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
theorem uxu (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
 (bound:∀k∈Finset.Ico i j,
  (4:ℤ)*(10240-free 2200 2048 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
 48*(∑k∈Finset.Ico i j,uop d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uop
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem uAmy (d:ℕ) (lo:36<=d):
 ∑ k∈Finset.range 22338,uop d k<=0x404132e27bb3940+0x536ea567432000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 608,uop d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:10240-free 2200 2048 k=0:=by unfold free;omega
  simp[uop,e]
 let e:ℤ:=24510000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24501000002+260114800*(d:ℤ)+210000000-2049000*15776
 let g:ℤ:=24321000002+260114800*(d:ℤ)+210000000-2049000*15776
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
theorem uAka (q d:ℕ) (lo:36<=d):
 (2:ℤ)*Fintype.card (u6B q d)<=q*(0x808265c4f767280+0xa6dd4ace864000*(d:ℤ)):=by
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
 (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
 (lo:36<=d) (hi:d<=10400) (nz:A≠0) (ad:A.natDegree<=373553)
 (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
 (hd:W+15776*2097152<=25430000000+15776*13000+15776*U.card)
 (hm:W+13008*2097152<=25160000000+13008*13000+13008*U.card)
 (low:1940000<=U.card) (hiU:U.card<=2097152) (wc:W<=24330000000+75000000)
 (hw:w=1048575) (jh:j=22337) (hh:h=15738)
 (F:ContactPoly (Polynomial K)) (P:K->K[X]) (t:K[X])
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
 have loss:(15776-k)*U.card<=(15738-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (15776-k) 13008 15776 U.card 2049000 W (24890000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2049000] at e
  omega
 split
 ·have e:=ups (15776-k) 0 13008 U.card 2049000 W (24710000000)
   (by omega) (by omega) (by clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2049000] at e
  omega
 ·have e:=ups (15776-k) 0 5000 U.card 2094152 W (24890000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear*-wc;omega) (by linarith only[hm,wc])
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
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
 (bound:∀k∈Finset.Ico i j,
  (4:ℤ)*(5250-free 1860 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
 48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<=d):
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
theorem price (q d:ℕ) (lo:36<=d):
 (2:ℤ)*Fintype.card (Rows q d)<=q*(0x3bdd9efbe3f64a4+0x4521ffbd8e9350*(d:ℤ)):=by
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
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
 (bound:∀k∈Finset.Ico i j,
  (4:ℤ)*(8210-free 1860 1642 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
 48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<=d):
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
theorem u8F (q d:ℕ) (lo:36<=d):
 (2:ℤ)*Fintype.card (utV q d)<=q*(0x57fab5985020f44+0x7517f0ce6145d0*(d:ℤ)):=by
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
 (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
 (lo:36<=d) (hi:d<=10400) (nz:A≠0) (ad:A.natDegree<=373553)
 (sz:100000000000<=g.S.card) (room:0x38d7ea4c68000<=Fintype.card K)
 (low:1991711<=U.card) (hiU:U.card<=2097152) (wc:W<=22500000000)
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
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (total:totalDegree F=5)
 (fdeg:∀ j,(F.coeff j).natDegree<=5)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (bad0:∀ i,evalXAt (F.coeff 1) (x (bad i))=0)
 (extra:Global K w W s q T→ₗ[K] (A->K))
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
  Fintype.card (ud2 B s JB T H exceptionalDepth)+Fintype.card A+
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J)+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
   Fintype.card (ud7 B s JB T H exceptionalDepth db)):
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u))/\extra u=0:=by
 classical
 let U:=TotalSlots w W s q T J->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j =>LinearMap.pi fun t =>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i):=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth->K):=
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
 have unique:∀ u,rows u=0->out u=0->u=0:=by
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
   (((r:R)->ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)->K)×((ud2 B s JB T H exceptionalDepth->K)×(A->K))))+
   Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
    (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K primaryOrder s q T ×
  (((r:R)->ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)->K)×((ud2 B s JB T H exceptionalDepth->K)×(A->K))))+
  Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
   (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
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
theorem recover77 {w W Wg WF s q T H J d d1:ℕ} {bonus:K->ℕ}
 (hw:1< w) (hs:1<=s)
 (x:I↪K) (y:I->K[X]) (reg:R->I)
 (regularSites:Finset I) (depth badDepth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (ex:E->I)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ j:E,ex j=i/\badDepth=b i))
 (kbad:∀j:E,k (ex j)=2)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (_fweight:wdeg w F<=WF) (_hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (kreg: ∀ r,k (reg r)=2)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (u:Global K w Wg s q T) (v:Aux K m k s 1 q T H)
 (proper:resultant F (source q T u) 1 s≠0)
 (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
 (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
  localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
 (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s->
  ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
 (L:E->Fibre K)
 (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K)^3*L j)
 (exTests:∀j:E,remainderConditions (localized (x (ex j)) (y (ex j)) fc)
  ((X:Fibre K)^3) (L j) badDepth (localSource (x (ex j)) (y (ex j)) u))
 (U:Finset I) (S:Finset K) (P₀:K->K[X]) (t:K[X])
 (p:wfu F x y k U S P₀ t H)
 (sourceEval:ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))->
  ∀z∈S,∀P:K[X],P.natDegree≤w->evalContact (ubu F z) P=0->
   (evalContact (ubu (source q T u) z) P).natDegree<=W)
 (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))->
  wpF F (source q T u) x y k U S P₀ t s d d1/\Moved x S P₀ t bonus F (source q T u)/\
  ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,z∈S->∀ (fits:Finset I),(P₀ z).natDegree<=w->evalContact (ubu F z) (P₀ z)=0->
   (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z)->
   (∀i,k i=0->i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0)->
   W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
   BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=(by decide:0<1).trans hw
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
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  clear * - h hn
  omega
 have loss:excluded.card<=Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  clear * - qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)):=by
  have h:ubm Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i fhn
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i):=by
   apply (ordGE_iff proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (ordR i)
  clear * - hr ho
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
    have dep:badDepth=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-dep]
    exact u9N.uATK (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 badDepth (L j) (exForm j) (exTests j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.uAWl F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(evalContact (ubu G z) P).natDegree<=W:=sourceEval wc z zS P pd onF
  have miss (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   rcases mark i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=kbad r;rw[hr,hk] at this;contradiction
   have h:=kreg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by clear * - hs;omega) z P onF vanish
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
theorem uArv {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}
 (hw:1< w) (hs:1<=s)
 (x:I↪K) (y:I->K[X]) (reg:R->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (ex:E->I)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ j:E,ex j=i/\depth=b i))
 (kbad:∀j:E,k (ex j)=2)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (_fweight:wdeg w F<=WF) (_hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (kreg: ∀ r,k (reg r)=2)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (u:Global K w (W+11000*e) s q T) (v:Aux K m k s 1 q T H)
 (proper:resultant F (source q T u) 1 s≠0)
 (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
 (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
  localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
 (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s->
  ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
 (L:E->Fibre K)
 (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K)^3*L j)
 (exTests:∀j:E,remainderConditions (localized (x (ex j)) (y (ex j)) fc)
  ((X:Fibre K)^3) (L j) depth (localSource (x (ex j)) (y (ex j)) u))
 (U:Finset I) (S:Finset K) (P₀:K->K[X]) (t:K[X])
 (p:wfu F x y k U S P₀ t H)
 (ww:w=1048575) (ss:s=2200) (r:Ready F S (WF-(w-1)) e β)
 (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))->
  wpF F (source q T u) x y k U S P₀ t s d d1/\Moved x S P₀ t bonus F (source q T u)/\
  ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,z∈S->∀ (fits:Finset I),(P₀ z).natDegree<=w->evalContact (ubu F z) (P₀ z)=0->
   (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z)->
   (∀i,k i=0->i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0)->
   W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
   BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 refine recover77 (W:=W) hw hs x y reg regularSites depth depth k m b br cover ex mark kbad
  fc F heq height irr slope inv _fweight _hwf quartic ord kreg regF
  u v proper qcap primary regTests L exForm exTests U S P₀ t p ?_ law
 intro wc z zS P pd onF
 obtain ⟨_,Gs,Gw,_⟩:=unI ((by decide:0<1).trans hw) u
 subst w s
 exact qBJ F (source q T u) S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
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
 (hw:1< w) (hs:1<=s)
 (x:I↪K) (y:I->K[X]) (reg:R->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (ex:E->I)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ j:E,ex j=i/\depth=b i))
 (kbad:∀j:E,k (ex j)=2)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (_fweight:wdeg w F<=WF) (_hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (kreg: ∀ r,k (reg r)=2)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (u:Global K w (W+9300*e) s q T) (v:Aux K m k s 1 q T H)
 (proper:resultant F (source q T u) 1 s≠0)
 (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
 (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
  localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
 (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s->
  ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
 (L:E->Fibre K)
 (exForm:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K)^3*L j)
 (exTests:∀j:E,remainderConditions (localized (x (ex j)) (y (ex j)) fc)
  ((X:Fibre K)^3) (L j) depth (localSource (x (ex j)) (y (ex j)) u))
 (U:Finset I) (S:Finset K) (P₀:K->K[X]) (t:K[X])
 (p:wfu F x y k U S P₀ t H)
 (ww:w=1048575) (ss:s=1860) (r:Ready F S (WF-(w-1)) e β)
 (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))->
  wpF F (source q T u) x y k U S P₀ t s d d1/\Moved x S P₀ t bonus F (source q T u)/\
  ubm (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,z∈S->∀ (fits:Finset I),(P₀ z).natDegree<=w->evalContact (ubu F z) (P₀ z)=0->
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
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have loss:excluded.card<=Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)):=by
  have h:ubm Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i fhn
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i):=by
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
  have dG:(evalContact (ubu G z) P).natDegree<=W:=by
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
set_option maxHeartbeats 2500000 in
theorem uBXG77
 {K':Type} [Field K'] [CharP K' 2] [Fintype K']
 {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
 {w W WF s q T H J d d1 h:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
 (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
 (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
 (R₀:Finset I') (extra badDepth:ℕ)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
 (marks: ∀ i,b i≠0->(∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\badDepth=b i))
 (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (hirrK:Irreducible (liftCRat F)) (den:K'[X][X]) (red:udR.IsReduced ((F.coeff 1).coeff 4) den)
 (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (L:E'->Fibre K')
 (exForm:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:Fibre K')^3*L j)
 (hLne:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
 (bad0:∀j:E',evalXAt (F.coeff 1) (x (ex j))=0)
 (bj:2<=J+s)
 (U:Finset I') (S:Finset K') (P₀:K'->K'[X]) (t:K'[X])
 (p:wfu F x y k U S P₀ t H)
 (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
 (size:T+s*H+(J+s+4*s)*H< S.card) (qh:q<=H) (even:s%2=0)
 {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=resultantOrder (m i) (k i) s)
 (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
  (∑ r,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H))) +
  Fintype.card (ud2 E' s (J+s) T H (fun _=>badDepth)) +
  Fintype.card (A⊕p.Charge s (J+s) (T+s*H) d d1) +
  Fintype.card (udR.GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) den.natDegree (udR.seedDegree den)) <
  Fintype.card (udR.GradedSlots w W s q T J den.natDegree (udR.seedDegree den)) +
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
   Fintype.card (ud7 E' s (J+s) T H (fun _=>badDepth) (fun _=>2))):
 ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z ∉ E,z∈S->∀ (Az:Finset I'),(P₀ z).natDegree<=w->evalContact (ubu F z) (P₀ z)=0->
   (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z)->
   (∀i,k i=0->i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0)->
   W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
   BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 obtain ⟨rows,law⟩:=p.gradedRows77 w W WF s q T J d d1 bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh even
 have capF:=(udR.ue6 F q w slope inv (fdeg 0) quartic den red).1
 obtain ⟨u,v,zero,proper,capG,primary,rt,et⟩:=
  uda.uCPL (JB:=J+s) hw hs hH (.inr le_rfl) x y hy k m reg ex br (fun r=>m (reg r)) (fun _=>badDepth)
   fc F heq height hirr slope inv hirrK den red.1 red.2.1 capF fdeg ord exactOrd
   (fun _=>(X:Fibre K')^3) L (fun _=>2) (fun _=>bj) hLne
   (fun _=>uATn 3 (by decide)) hL bad0 rows surplus
 have vert:=(unI ((by decide:0<1).trans hw) u).2.1
 have td:=udR.shearTotal77 (udR.shearRatio den) vert capG
 have deg:=udR.uAGo (R:=K'[X][X]) (F:=FractionRing K'[X][X])
  (udR.shearRatio den) F (source q T u) s J slope vert capF.le capG
 refine recover77 (W:=W) hw hs x y reg R₀ extra badDepth k m b br cover ex marks kbad
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v proper deg primary rt L exForm et U S P₀ t p ?_ ?_
 ·intro _ z _ P pd _
  exact uy6 _ _ (le_of_lt hw) _ _ pd (urK.uzR _ _ _ (unI ((by decide:0<1).trans hw) u).2.2.1 z)
 ·intro ord
  exact law u (upw.mpr td) proper deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) zero
theorem uBXF
 {K':Type} [Field K'] [CharP K' 2] [Fintype K']
 {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
 {w W WF s q T H J JB d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
 (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
 (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
 (R₀:Finset I') (extra:ℕ)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
 (marks: ∀ i,b i≠0->(∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\extra=b i))
 (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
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
 (U:Finset I') (S:Finset K') (P₀:K'->K'[X]) (t:K'[X])
 (p:wfu F x y k U S P₀ t H)
 (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
 (size:T+s*H+(J+4*s)*H< S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
 {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=resultantOrder (m i) (k i) s)
 (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
 (ww:w=1048575) (ss:s=2200) (jj:J=13537)
 (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
  (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
  Fintype.card (ud2 E' s JB T H (fun _=>extra)) +
  Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
  Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w (W+11000*e) s q T J) +
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
   Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
 ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z ∉ E,z∈S->∀ (Az:Finset I'),(P₀ z).natDegree<=w->evalContact (ubu F z) (P₀ z)=0->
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
 {w W WF s q T H J JB d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
 (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
 (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
 (R₀:Finset I') (extra:ℕ)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (ex:E'->I') (kbad:∀j:E',k (ex j)=2)
 (marks: ∀ i,b i≠0->(∃ r,reg r=i/\br r=b i)\/(∃ j,ex j=i/\extra=b i))
 (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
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
 (U:Finset I') (S:Finset K') (P₀:K'->K'[X]) (t:K'[X])
 (p:wfu F x y k U S P₀ t H)
 (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
 (size:T+s*H+(J+4*s)*H< S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
 {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=resultantOrder (m i) (k i) s)
 (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
 (ww:w=1048575) (ss:s=1860) (jj:J=12149)
 (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
  (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
  Fintype.card (ud2 E' s JB T H (fun _=>extra)) +
  Fintype.card (Rows e (β*1860) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
  Fintype.card (TotalSlots w (W+9300*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w (W+9300*e) s q T J) +
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
   Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
 ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z ∉ E,z∈S->∀ (Az:Finset I'),(P₀ z).natDegree<=w->evalContact (ubu F z) (P₀ z)=0->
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
namespace ProximityPrize.SubmissionBinaryLower.ueX.Grade77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udo (CapWitness)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
inductive Shape where
 | cold
 | hot
 | far
namespace Shape
def base:Shape->ℕ
 | .cold => 5000
 | .hot => 5000
 | .far => 5584
def order:Shape->ℕ
 | .cold => 1864
 | .hot => 1864
 | .far => 3194
def reg:Shape->ℕ
 | .cold => 826
 | .hot => 826
 | .far => 1464
def peak:Shape->ℕ
 | .cold => 1082
 | .hot => 1082
 | .far => 1132
def bad:Shape->ℕ
 | .cold => 473
 | .hot => 473
 | .far => 0
def cut:Shape->ℕ
 | .cold => 14759
 | .hot => 14759
 | .far => 16661
def seed:Shape->ℕ
 | .cold => 256000000
 | .hot => 256000000
 | .far => 300000000
def tangent:Shape->ℕ
 | .cold => 8131
 | .hot => 7790
 | .far => 8374
def force:Shape->ℕ
 | .cold => 9800
 | .hot => 9800
 | .far => 11000
def graph:Shape->ℕ
 | .cold => 1776
 | .hot => 1642
 | .far => 1642
def travel:Shape->ℕ
 | .cold => 27100000000
 | .hot => 27100000000
 | .far => 38000000000
def post:Shape->ℕ
 | .cold => 24000000000
 | .hot => 24000000000
 | .far => 32000000000
def deficit:Shape->ℕ
 | .cold => 445000000
 | .hot => 445000000
 | .far => 350000000
def strip:Shape->ℕ
 | .cold => 256100504
 | .hot => 256100504
 | .far => 300163586
def high:Shape->ℕ
 | .cold => 16538
 | .hot => 16538
 | .far => 20750
def liftZero (a:Shape):ℕ:=2*(a.tangent-a.base)
def liftOne (a:Shape):ℕ:=2*(a.force-a.base)
def lossZero (a:Shape):ℕ:=2*a.base-a.order-a.tangent
def degree (a:Shape):ℕ:=a.cut+4*a.order
def top (a:Shape):ℕ:=a.seed+42*a.order
def width (a:Shape) (r e v j z score:ℕ):ℕ:=
 2*a.base*1476740-1+2*a.reg*r+2*a.bad*e+2*a.peak*v+a.liftOne*j+4*a.order*z+score
def ticket (a:Shape) (q:ℕ):CapWitness:=
 match a with
 | .far=>⟨true,1336,11377748651,180,105,428060,13736763484,
  (if q=1 then 25112414983 else 43357557835),0,0⟩
 | _=>⟨true,1699,8533264885,180,87,428078,17459391683,
  (if q=1 then 25990559416 else 43252517342),0,0⟩
theorem ticket_ok (a:Shape) (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance a.base a.degree a.post a.deficit q (a.top*q)
  (0x3f8f6dbbe9541f00*q) (a.ticket q)=true:=by
 cases a <;>rcases hq with rfl|rfl <;>decide +kernel
def limits (a:Shape) (t n m v e b z j τ:ℤ):Prop:=
 let r:=2097152-n-m-v-e
 let W:=2*(a.base:ℤ)*1476740-1+2*a.reg*r+2*a.bad*e+2*a.peak*v+(a.liftOne:ℤ)*j+4*a.order*z
 let price:=(a.liftZero:ℤ)*n+5*a.graph*b
 W+price+(a.order:ℤ)*(4194300+t)<=a.travel/\
 W+price+(a.order:ℤ)*(4194300+t)<=a.post+2*a.reg*r/\
 (a.order:ℤ)*82300+2*a.bad*e+price+4*a.order*z+(a.lossZero:ℤ)*n<=a.deficit/\
 1048575*(a.cut+a.order:ℤ)+a.order*τ<=W/\
 1048575*(a.cut+a.order:ℤ)+a.order*τ+t<=W+1+τ
theorem limits.use {a:Shape} {F n m v e b z j τ r score:ℕ}
 (bounds:a.limits ((F:ℤ)-5242874) n m v e b z j τ)
 (part:n+m+v+r+e=2097152) (lo:5242874<=F)
 (paid:score<=a.liftZero*n+5*a.graph*b) :
 let W:=a.width r e v j z score
 W+a.order*(F-1048574)<=a.travel/\
 W+a.order*(F-1048574)<=a.post+2*a.reg*r/\
 a.order*82300+2*a.bad*e+score+4*a.order*z+a.lossZero*n<=a.deficit/\
 1048575*(a.cut+a.order)+a.order*τ<=W/\
 1048575*(a.cut+a.order-5)+(a.order-1)*τ<=W-F:=by
 clear * - bounds part lo paid
 cases a <;> norm_num [limits,width,liftOne,liftZero,lossZero,base,tangent,force,travel,
  post,reg,bad,peak,order,graph,deficit,cut] at bounds paid ⊢ <;> omega
def height (a:Shape) (b k:ℕ):ℕ:=
 ((a.travel-1048575*k)+a.strip*b-(a.high-k)*1977000)/2+1
theorem capacity (a:Shape) (b W q H N sz zz k:ℕ)
 (lo:36<=b) (hi:b<=10400) (w:W<=a.travel) (h:H<=42*q) (n:1977000<=N)
 (n':N<=2097152) (size:100000000000<=sz) (coef:zz<=373553) (idx:k<=a.degree) :
 a.seed*q+a.order*H+q*a.degree<=q*a.strip/\
 zz+(a.high-k)*N+a.height b k<=18446744073709551616/\
 b+2*(zz+(W+a.strip*b))<sz*b/\
 (W-1048575*k)+a.strip*b<(a.high-k)*N+2*a.height b k:=by
 have sub:=Nat.mul_le_mul_left (a.high-k) n
 have bound:=Nat.mul_le_mul (Nat.sub_le a.high k) n'
 have mul:=Nat.mul_le_mul_right b size
 clear * - lo hi w h coef idx sub bound mul
 cases a <;> norm_num [degree,cut,order,strip,travel,seed,high,height] at * <;> omega
theorem sample (a:Shape) (q H n:ℕ) (hq:q=1\/q=2) (ht:H<=42*q) (low:5*q<=H)
 (large:100000000000<=n) :
 H<=a.seed*q/\a.seed*q+a.order*H+H<18446744073709551616/\
 a.seed*q+a.order*H+(a.cut+a.order+4*a.order)*H<n/\q<=H/\
 a.seed*q+a.order*H<=a.top*q:=by
 clear * - hq ht low large
 cases a <;> norm_num [cut,order,seed,top] <;> omega
end Shape
end ProximityPrize.SubmissionBinaryLower.ueX.Grade77
namespace ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
open uda
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
section
variable {ι:Type} [Fintype ι] [DecidableEq ι] (a:Shape) (k:ι→ℕ)
 (U R E V:Finset ι)
def auxiliary (i:ι):ℕ:=
 if i∈R then a.reg else if i∈E then a.bad else 0
def primary (i:ι):ℕ:=
 if k i=0 then 0 else if k i=1 then (if i∈U then 0 else a.base)
 else if k i=2 then a.base+a.auxiliary R E i else a.base+a.peak
theorem high_order (i:ι) (ki:k i=2) (re:i∈R\/i∈E):
 a.high<=resultantOrder (a.primary k U R E i) (k i) a.order:=by
 by_cases ri:i∈R
 ·cases a <;> norm_num [resultantOrder,primary,auxiliary,ki,ri,high,base,reg,order]
 ·have ei:=re.resolve_left ri
  cases a <;> norm_num [resultantOrder,primary,auxiliary,ki,ri,ei,high,base,bad,order]
theorem load (Az:Finset ι) (score gain z:ℕ)
 (u1:∀i∈U,k i=1) (kcap:∀i,k i≤3) (rr:∀i∈R,k i=2)
 (ex:∀i,i∈E↔k i=2/\i∉R) (th:∀i,i∈V↔k i=3)
 (joint:U⊆Az) (forced:V⊆Az) (many:1476740<=Az.card)
 (low:score<=a.liftZero*(Az.filter fun i=>k i=0).card+gain) :
 a.width R.card E.card V.card U.card z score <
 (∑i,if i∈Az then 2*ub7.fitted (k i) (a.primary k U R E i) a.tangent a.force (i∈U)
  else 2*a.auxiliary R E i)+4*a.order*z+gain:=by
 have term (i:ι):
  (if i∈Az then 2*ub7.fitted (k i) (a.primary k U R E i) a.tangent a.force (i∈U)
   else 2*a.auxiliary R E i)=
  (if i∈R then 2*a.reg else 0)+(if i∈E then 2*a.bad else 0)+
  (if i∈V then 2*a.peak else 0)+(if i∈Az then 2*a.base+(if k i=0 then a.liftZero else 0) else 0)+
  (if i∈U then a.liftOne else 0):=by
  have hk:=kcap i
  have nr (h:k i≠2):i∉R:=fun hi=>h (rr i hi)
  by_cases ju:i∈U
  ·have h:=u1 i ju
   have no:=nr (by clear * - h;omega)
   cases a <;> norm_num [joint ju,ju,h,no,th,ex,ub7.fitted,primary,auxiliary,liftOne,base,force]
  by_cases hit:i∈Az
  ·interval_cases h:k i
   ·have no:=nr (by decide)
    cases a <;> norm_num [hit,ju,h,no,th,ex,ub7.fitted,primary,auxiliary,liftZero,base,tangent]
   ·have no:=nr (by decide)
    simp [hit,ju,h,no,th,ex,ub7.fitted,primary,auxiliary]
   ·by_cases hr:i∈R <;> simp [hit,ju,h,hr,th,ex,ub7.fitted,primary,auxiliary,mul_add,add_comm]
   ·have no:=nr (by decide)
    simp [hit,ju,h,no,th,ex,ub7.fitted,primary,auxiliary,mul_add,add_comm]
  ·have nv:i∉V:=fun hv=>hit (forced hv)
   by_cases hr:i∈R <;> simp [hit,ju,nv,hr,ex,auxiliary]
 simp only [term,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
 clear * - many low
 cases a <;> norm_num [width,liftOne,liftZero,order,tangent,force,base,reg,bad,peak] at low ⊢ <;> omega
theorem site (i:ι) (u1:i∈U->k i=1) (kc:k i<=3) (rr:i∈R->k i=2)
 (ex:i∈E↔k i=2/\i∉R) (th:i∈V↔k i=3) {o:ℕ}
 (bill:ub7.bill (k i) (a.primary k U R E i) a.order a.tangent a.force (i∈U)<=
  o+(if i∈R then 2*a.reg else 0)) :
 2*(a.base:ℤ)+a.order*ucU.charge (k i)+(if i∈V then 2*(a.peak:ℤ) else 0)+
 (if i∈U then (a.liftOne:ℤ) else 0)-(if k i=0 then (a.lossZero:ℤ) else 0)<=o:=by
 have nr (h:k i≠2):i∉R:=fun hi=>h (rr hi)
 unfold ucU.charge
 rw[min_eq_left kc]
 by_cases ju:i∈U
 ·have h:=u1 ju
  have no:=nr (by clear * - h;omega)
  simp [ub7.bill,h,no,th,ju,liftOne] at bill ⊢
  have bf:a.base<=a.force:=by cases a <;> decide
  clear * - bill bf
  omega
 interval_cases h:k i
 ·have no:=nr (by decide)
  simp [ub7.bill,h,no,th,ju,lossZero] at bill ⊢
  clear * - bill
  omega
 ·have no:=nr (by decide)
  simp [ub7.bill,h,no,th,ju,primary,resultantOrder] at bill ⊢
  clear * - bill
  omega
 ·by_cases hr:i∈R <;> simp [ub7.bill,h,th,ju,hr,primary,auxiliary,ex,resultantOrder] at bill ⊢ <;>
   (clear * - bill;omega)
 ·have no:=nr (by decide)
  simp [ub7.bill,h,no,th,ju,primary,resultantOrder] at bill ⊢
  clear * - bill
  omega
theorem deficit_bound (Az:Finset ι) (ord:ι->ℕ) (score z F n wt:ℕ)
 (u1:∀i∈U,k i=1) (kcap:∀i,k i≤3) (rr:∀i∈R,k i=2)
 (ex:∀i,i∈E↔k i=2/\i∉R) (th:∀i,i∈V↔k i=3)
 (joint:U⊆Az) (forced:V⊆Az) (zero:(Az.filter fun i=>k i=0).card<=n)
 (gap:(F:ℤ)-1048574-(∑i∈Az,ucU.charge (k i))<82301)
 (line:∀i∈Az,ub7.bill (k i) (a.primary k U R E i) a.order a.tangent a.force (i∈U)≤
  ord i+(if i∈R then 2*a.reg else 0))
 (w:wt+2*a.reg*R.card<=a.width R.card E.card V.card U.card z score+a.order*(F-1048574))
 (lo:5242874<=F) (cap:a.order*82300+2*a.bad*E.card+score+4*a.order*z+a.lossZero*n<=a.deficit):
 (wt:ℤ)-(∑i∈Az,(ord i:ℤ))+2*(a.base:ℤ)*((Az.card:ℤ)-1476740)<=a.deficit:=by
 have hs:=Finset.sum_le_sum (s:=Az) fun i hi=>a.site k U R E V i (u1 i) (kcap i) (rr i) (ex i) (th i) (line i hi)
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  <-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr joint,
  <-Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,<-Finset.mul_sum] at hs
 simp only[nsmul_eq_mul] at hs
 clear * - hs zero gap w lo cap
 cases a <;> norm_num [width,liftOne,lossZero,force,tangent,base,order,reg,bad,peak,deficit] at hs w cap ⊢ <;> omega
end
end ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
namespace ProximityPrize.SubmissionBinaryLower.ub7.Fixed
open scoped BigOperators
set_option maxHeartbeats 1300000
private theorem ramp77 (f:ℕ->ℕ) (D n k r a start:ℕ)
 (bound:∀j,f j≤D)
 (left:∀i,i<start->f i=0)
 (mid:∀i,i<8*n->f (start+i)=r*(i/8+1))
 (last:∀i,i<k->f (start+(8*n+i))=a):
 (∑i∈Finset.range (start+(8*n+k)),(D-f i))+r*(4*n*(n+1))+k*a=(start+(8*n+k))*D:=by
 have eq:(∑i∈Finset.range (start+(8*n+k)),f i)=r*(4*n*(n+1))+k*a:=by
  rw[Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range start) (fun i hi=>left i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-uApl,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _=∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,<-eq,<-Finset.sum_add_distrib]
 calc
  _=∑_∈Finset.range (start+(8*n+k)),D:=Finset.sum_congr rfl (fun j _=>Nat.sub_add_cancel (bound j))
  _=_:=by simp
private theorem combine77 (s J d l A B:ℕ) (le:l<=d)
 (lo:(∑i∈Finset.range (J+4*s+1),(2*s-zqh s J i))=A)
 (hi:(∑i∈Finset.range (J+4*s+1),(2*s-zqg s J i))=B):
 Fintype.card (uru s J d l)=A*(d-l)+B*l:=by
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*s*d-u6i s J k d l
 rw[Fin.sum_univ_eq_sum_range f,<-lo,<-hi,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f u6i
 have E:zqh s J i<=zqg s J i/\zqg s J i<=2*s:=by
  clear * - s J i
  unfold zqh zqg wk4
  omega
 apply Nat.sub_eq_of_eq_add
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
theorem fixed1864 (d l:ℕ) (le:l<=d):
 Fintype.card (uru 1864 16623 d l)=73138115*(d-l)+69956992*l:=by
 apply combine77 _ _ _ _ _ _ le
 ·have h:=ramp77 (zqh 1864 16623) 3728 745 1481 5 3725 16639
   (by intro i;clear * - i;unfold zqh wk4;omega)
   (by intro i hi;clear * - hi;unfold zqh wk4;omega)
   (by intro i hi;clear * - hi;unfold zqh wk4;omega)
   (by intro i hi;clear * - hi;unfold zqh wk4;omega)
  exact (show ∀u:ℕ,u+5*(4*745*(745+1))+1481*3725=24080*3728->u=73138115 by
   intro u hu;clear * - hu;omega) _ h
 ·have h:=ramp77 (zqg 1864 16623) 3728 532 3185 7 3728 16639
   (by intro i;clear * - i;unfold zqg wk4;omega)
   (by intro i hi;clear * - hi;unfold zqg wk4;omega)
   (by intro i hi;clear * - hi;unfold zqg wk4;omega)
   (by intro i hi;clear * - hi;unfold zqg wk4;omega)
  exact (show ∀u:ℕ,u+7*(4*532*(532+1))+3185*3728=24080*3728->u=69956992 by
   intro u hu;clear * - hu;omega) _ h
theorem fixed3194 (d l:ℕ) (le:l<=d):
 Fintype.card (uru 3194 19855 d l)=159563271*(d-l)+150228428*l:=by
 apply combine77 _ _ _ _ _ _ le
 ·have h:=ramp77 (zqh 3194 19855) 6388 1277 2545 5 6385 19871
   (by intro i;clear * - i;unfold zqh wk4;omega)
   (by intro i hi;clear * - hi;unfold zqh wk4;omega)
   (by intro i hi;clear * - hi;unfold zqh wk4;omega)
   (by intro i hi;clear * - hi;unfold zqh wk4;omega)
  exact (show ∀u:ℕ,u+5*(4*1277*(1277+1))+2545*6385=32632*6388->u=159563271 by
   intro u hu;clear * - hu;omega) _ h
 ·have h:=ramp77 (zqg 3194 19855) 6388 912 5465 7 6388 19871
   (by intro i;clear * - i;unfold zqg wk4;omega)
   (by intro i hi;clear * - hi;unfold zqg wk4;omega)
   (by intro i hi;clear * - hi;unfold zqg wk4;omega)
   (by intro i hi;clear * - hi;unfold zqg wk4;omega)
  exact (show ∀u:ℕ,u+7*(4*912*(912+1))+5465*6388=32632*6388->u=150228428 by
   intro u hu;clear * - hu;omega) _ h
end ProximityPrize.SubmissionBinaryLower.ub7.Fixed
namespace ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
open scoped BigOperators Classical
open ub7
set_option maxHeartbeats 2600000
set_option maxRecDepth 12500
def intercept:Shape->ℤ
 | .cold=>761438703199910208
 | .hot=>710377759532074016
 | .far=>1838061384876948896
def slopeFee:Shape->ℤ
 | .cold=>41642827033741824
 | .hot=>37937364159074688
 | .far=>49151814822549912
def costAt (a:Shape) (b k:ℕ):ℤ:=
 (5*a.graph-free a.order a.graph k:ℕ)*(a.height b k:ℤ)
private def sumBefore (f:ℕ->ℤ) (n:ℕ):ℤ:=∑ k∈Finset.range n,f k
private theorem step (f:ℕ->ℤ) (n:ℕ):sumBefore f (n+1)=sumBefore f n+f n:=by
 unfold sumBefore
 rw[Finset.sum_range_succ]
private def poly (a b c:ℤ) (i:ℕ):ℤ:=
 let k:ℤ:=i
 a*(k-1)*k*(2*k-1)+3*b*k*(k-1)+6*c*k
private theorem stride (f:ℕ->ℤ) (u v:ℕ) (a b c:ℤ) (uv:u<=v)
 (eq:∀ i,u ≤ i->i < v->
  f (4*i)+f (4*i+1)+f (4*i+2)+f (4*i+3)=a*(i:ℤ)^2+b*i+c) :
 6*(sumBefore f (4*v)-sumBefore f (4*u))=poly a b c v-poly a b c u:=by
 induction v,uv using Nat.le_induction with
 | base=>ring
 | succ v h ih=>
  have atV:=eq v h (Nat.lt_succ_self _)
  have last:=ih (fun i hi hv=>eq i hi (Nat.lt_succ_of_lt hv))
  rw[show 4*(v+1)=4*v+4 by ring,step,step,step,step]
  unfold poly at last ⊢
  push_cast
  linarith only [atV,last]
private theorem graph_cold (d:ℕ) (lo:36<=d) :
 2*sumBefore (costAt .cold d) 22216=761438703199910208+41642827033741824*(d:ℤ):=by
 have z:sumBefore (costAt .cold d) 352=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have eq:5*1776-free 1864 1776 k=0:=by clear * - hk;unfold free;omega
  simp only [costAt,graph,order,eq,Nat.cast_zero,zero_mul]
 have p0:=stride (costAt .cold d) 88 1864 37137000 (2561005040*(d:ℤ)+(-59199248510)) ((-224600142008)*(d:ℤ)+4906144978659) (by decide) (by
  intro i ui iv
  have x0:((5*1776-free 1864 1776 (4*i):ℕ):ℤ)=(5*(i:ℤ)+(-440)):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .cold d (4*i):ℤ)=((1856850*(i:ℤ)+(-2797812999))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1776-free 1864 1776 (4*i+1):ℕ):ℤ)=(5*(i:ℤ)+(-439)):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .cold d (4*i+1):ℤ)=((1856850*(i:ℤ)+(-2797348787))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1776-free 1864 1776 (4*i+2):ℕ):ℤ)=(5*(i:ℤ)+(-438)):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .cold d (4*i+2):ℤ)=((1856850*(i:ℤ)+(-2796884574))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1776-free 1864 1776 (4*i+3):ℕ):ℤ)=(5*(i:ℤ)+(-437)):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .cold d (4*i+3):ℤ)=((1856850*(i:ℤ)+(-2796420362))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p1:=stride (costAt .cold d) 1864 4134 0 (0*(d:ℤ)+65955312000) (4548344951040*(d:ℤ)+(-99353584491360)) (by decide) (by
  intro i ui iv
  have x0:((5*1776-free 1864 1776 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .cold d (4*i):ℤ)=((1856850*(i:ℤ)+(-2797812999))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1776-free 1864 1776 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .cold d (4*i+1):ℤ)=((1856850*(i:ℤ)+(-2797348787))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1776-free 1864 1776 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .cold d (4*i+2):ℤ)=((1856850*(i:ℤ)+(-2796884574))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1776-free 1864 1776 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .cold d (4*i+3):ℤ)=((1856850*(i:ℤ)+(-2796420362))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p2:=stride (costAt .cold d) 4134 4135 0 (0*(d:ℤ)+0) (4548344951040*(d:ℤ)+173296897436640) (by decide) (by
  intro i ui iv
  have x0:((5*1776-free 1864 1776 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .cold d (4*i):ℤ)=((0*(i:ℤ)+4878404901)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1776-free 1864 1776 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .cold d (4*i+1):ℤ)=((0*(i:ℤ)+4878869113)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1776-free 1864 1776 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .cold d (4*i+2):ℤ)=((0*(i:ℤ)+4879333326)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1776-free 1864 1776 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .cold d (4*i+3):ℤ)=((0*(i:ℤ)+4878809038)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p3:=stride (costAt .cold d) 4135 5554 0 (0*(d:ℤ)+(-74490768000)) (4548344951040*(d:ℤ)+481268065988640) (by decide) (by
  intro i ui iv
  have x0:((5*1776-free 1864 1776 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .cold d (4*i):ℤ)=(((-2097150)*(i:ℤ)+13550000001)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1776-free 1864 1776 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .cold d (4*i+1):ℤ)=(((-2097150)*(i:ℤ)+13549475713)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1776-free 1864 1776 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .cold d (4*i+2):ℤ)=(((-2097150)*(i:ℤ)+13548951426)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1776-free 1864 1776 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8880):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .cold d (4*i+3):ℤ)=(((-2097150)*(i:ℤ)+13548427138)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have tail:sumBefore (costAt .cold d) 22216=sumBefore (costAt .cold d) 22216:=by
  rfl
 norm_num [poly] at p0 p1 p2 p3
 linarith only [p0,p1,p2,p3,z,tail]
private theorem graph_hot (d:ℕ) (lo:36<=d) :
 2*sumBefore (costAt .hot d) 22216=710377759532074016+37937364159074688*(d:ℤ):=by
 have z:sumBefore (costAt .hot d) 888=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have eq:5*1642-free 1864 1642 k=0:=by clear * - hk;unfold free;omega
  simp only [costAt,graph,order,eq,Nat.cast_zero,zero_mul]
 have p0:=stride (costAt .hot d) 222 1864 37137000 (2561005040*(d:ℤ)+(-64175606510)) ((-567774817368)*(d:ℤ)+12402417682399) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 1864 1642 (4*i):ℕ):ℤ)=(5*(i:ℤ)+(-1110)):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .hot d (4*i):ℤ)=((1856850*(i:ℤ)+(-2797812999))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 1864 1642 (4*i+1):ℕ):ℤ)=(5*(i:ℤ)+(-1109)):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .hot d (4*i+1):ℤ)=((1856850*(i:ℤ)+(-2797348787))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 1864 1642 (4*i+2):ℕ):ℤ)=(5*(i:ℤ)+(-1108)):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .hot d (4*i+2):ℤ)=((1856850*(i:ℤ)+(-2796884574))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 1864 1642 (4*i+3):ℕ):ℤ)=(5*(i:ℤ)+(-1107)):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .hot d (4*i+3):ℤ)=((1856850*(i:ℤ)+(-2796420362))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p1:=stride (costAt .hot d) 1864 4134 0 (0*(d:ℤ)+60978954000) (4205170275680*(d:ℤ)+(-91857311787620)) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 1864 1642 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .hot d (4*i):ℤ)=((1856850*(i:ℤ)+(-2797812999))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 1864 1642 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .hot d (4*i+1):ℤ)=((1856850*(i:ℤ)+(-2797348787))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 1864 1642 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .hot d (4*i+2):ℤ)=((1856850*(i:ℤ)+(-2796884574))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 1864 1642 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .hot d (4*i+3):ℤ)=((1856850*(i:ℤ)+(-2796420362))+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p2:=stride (costAt .hot d) 4134 4135 0 (0*(d:ℤ)+0) (4205170275680*(d:ℤ)+160221568463380) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 1864 1642 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .hot d (4*i):ℤ)=((0*(i:ℤ)+4878404901)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 1864 1642 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .hot d (4*i+1):ℤ)=((0*(i:ℤ)+4878869113)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 1864 1642 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .hot d (4*i+2):ℤ)=((0*(i:ℤ)+4879333326)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 1864 1642 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .hot d (4*i+3):ℤ)=((0*(i:ℤ)+4878809038)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p3:=stride (costAt .hot d) 4135 5554 0 (0*(d:ℤ)+(-68870406000)) (4205170275680*(d:ℤ)+444956173622380) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 1864 1642 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .hot d (4*i):ℤ)=(((-2097150)*(i:ℤ)+13550000001)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 1864 1642 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .hot d (4*i+1):ℤ)=(((-2097150)*(i:ℤ)+13549475713)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 1864 1642 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .hot d (4*i+2):ℤ)=(((-2097150)*(i:ℤ)+13548951426)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 1864 1642 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .hot d (4*i+3):ℤ)=(((-2097150)*(i:ℤ)+13548427138)+128050252*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have tail:sumBefore (costAt .hot d) 22216=sumBefore (costAt .hot d) 22216:=by
  rfl
 norm_num [poly] at p0 p1 p2 p3
 linarith only [p0,p1,p2,p3,z,tail]
private theorem graph_far (d:ℕ) (lo:36<=d) :
 2*sumBefore (costAt .far d) 29438=1838061384876948896+49151814822549912*(d:ℤ):=by
 have z:sumBefore (costAt .far d) 6208=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have eq:5*1642-free 3194 1642 k=0:=by clear * - hk;unfold free;omega
  simp only [costAt,graph,order,eq,Nat.cast_zero,zero_mul]
 have p0:=stride (costAt .far d) 1552 3194 37137000 (3001635860*(d:ℤ)+(-87839056510)) ((-4657638363962)*(d:ℤ)+46882404491699) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 3194 1642 (4*i):ℕ):ℤ)=(5*(i:ℤ)+(-7760)):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .far d (4*i):ℤ)=((1856850*(i:ℤ)+(-1511374999))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 3194 1642 (4*i+1):ℕ):ℤ)=(5*(i:ℤ)+(-7759)):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .far d (4*i+1):ℤ)=((1856850*(i:ℤ)+(-1510910787))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 3194 1642 (4*i+2):ℕ):ℤ)=(5*(i:ℤ)+(-7758)):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .far d (4*i+2):ℤ)=((1856850*(i:ℤ)+(-1510446574))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 3194 1642 (4*i+3):ℕ):ℤ)=(5*(i:ℤ)+(-7757)):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .far d (4*i+3):ℤ)=((1856850*(i:ℤ)+(-1509982362))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p1:=stride (costAt .far d) 3194 5187 0 (0*(d:ℤ)+60978954000) (4928686082120*(d:ℤ)+(-49610687867620)) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 3194 1642 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .far d (4*i):ℤ)=((1856850*(i:ℤ)+(-1511374999))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 3194 1642 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .far d (4*i+1):ℤ)=((1856850*(i:ℤ)+(-1510910787))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 3194 1642 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .far d (4*i+2):ℤ)=((1856850*(i:ℤ)+(-1510446574))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 3194 1642 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .far d (4*i+3):ℤ)=((1856850*(i:ℤ)+(-1509982362))+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p2:=stride (costAt .far d) 5187 5188 0 (0*(d:ℤ)+0) (4928686082120*(d:ℤ)+266679030945380) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 3194 1642 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .far d (4*i):ℤ)=((0*(i:ℤ)+8120105951)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 3194 1642 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .far d (4*i+1):ℤ)=((0*(i:ℤ)+8120570163)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 3194 1642 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .far d (4*i+2):ℤ)=((0*(i:ℤ)+8121034376)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 3194 1642 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .far d (4*i+3):ℤ)=((0*(i:ℤ)+8120510088)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have p3:=stride (costAt .far d) 5188 7359 0 (0*(d:ℤ)+(-68870406000)) (4928686082120*(d:ℤ)+623934173622380) (by decide) (by
  intro i ui iv
  have x0:((5*1642-free 3194 1642 (4*i):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y0:(height .far d (4*i):ℤ)=(((-2097150)*(i:ℤ)+19000000001)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 3194 1642 (4*i+1):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y1:(height .far d (4*i+1):ℤ)=(((-2097150)*(i:ℤ)+18999475713)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x2:((5*1642-free 3194 1642 (4*i+2):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y2:(height .far d (4*i+2):ℤ)=(((-2097150)*(i:ℤ)+18998951426)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  have x3:((5*1642-free 3194 1642 (4*i+3):ℕ):ℤ)=(0*(i:ℤ)+8210):=by
   clear * - ui iv
   unfold free
   omega
  have y3:(height .far d (4*i+3):ℤ)=(((-2097150)*(i:ℤ)+18998427138)+150081793*(d:ℤ)):=by
   clear * - lo ui iv
   simp only [height,travel,strip,high]
   omega
  simp only [costAt,graph,order,x0,y0,x1,y1,x2,y2,x3,y3]
  ring)
 have tail:sumBefore (costAt .far d) 29438=sumBefore (costAt .far d) 29436+(8210:ℤ)*(150081793*(d:ℤ)+3567073151)+(8210:ℤ)*(150081793*(d:ℤ)+3566548863):=by
  rw[show 29438=29436+2 by decide,step,step]
  have x0:((5*1642-free 3194 1642 (29436):ℕ):ℤ)=(8210:ℤ):=by
   clear * - lo
   unfold free
   omega
  have y0:(height .far d (29436):ℤ)=(150081793*(d:ℤ)+3567073151):=by
   clear * - lo
   simp only [height,travel,strip,high]
   omega
  have x1:((5*1642-free 3194 1642 (29437):ℕ):ℤ)=(8210:ℤ):=by
   clear * - lo
   unfold free
   omega
  have y1:(height .far d (29437):ℤ)=(150081793*(d:ℤ)+3566548863):=by
   clear * - lo
   simp only [height,travel,strip,high]
   omega
  change sumBefore (costAt .far d) 29436+costAt .far d 29436+costAt .far d 29437=_
  simp only [costAt,graph,order,x0,y0,x1,y1]
 norm_num [poly] at p0 p1 p2 p3
 linarith only [p0,p1,p2,p3,z,tail]
theorem graphBill (a:Shape) (q b:ℕ) (lo:36<=b):
 (2:ℤ)*Fintype.card (rows a.order a.graph a.degree q (a.height b))=
 (q:ℤ)*(a.intercept+a.slopeFee*b):=by
 have E:Fintype.card (rows a.order a.graph a.degree q (a.height b))=
  (∑k∈Finset.range (a.degree+1),(5*a.graph-free a.order a.graph k)*a.height b k)*q:=by
  unfold rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 have v:2*sumBefore (a.costAt b) (a.degree+1)=a.intercept+a.slopeFee*b:=by
  cases a
  ·exact graph_cold b lo
  ·exact graph_hot b lo
  ·exact graph_far b lo
 rw[E,<-v]
 unfold sumBefore costAt
 push_cast
 ring
end ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
namespace ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
open ubi ueS udH udR Residual6477
set_option maxHeartbeats 3200000
set_option maxRecDepth 34000
/-- The generic plan is used for the dimension identities. The actual
post-division prices are certified separately by ticket_ok. -/
def plan (a:Shape):Plan:=
 ⟨a.base,a.order,a.reg,a.peak,a.bad,a.cut,a.seed,50000000000,1000000000,0,
  (match a with | .far=>272573349892 | _=>92402089549),
  (match a with | .far=>0 | _=>2210802),
  (match a with | .far=>0 | _=>20325769244)⟩
theorem valid (a:Shape):a.plan.Valid:=by
 cases a <;> constructor <;> first | decide +kernel | (intro v e h;clear * - h;norm_num [plan,base,order,reg,peak,bad];omega)
private theorem fullXa:affineMoments 1048575 1864 14759 1865=![1740045,2162295920,0,2267328363166040,3170291883796915430,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem fullXb:affineMoments 1048575 1864 14759 14759=![25780908,201977931968,0,211788986532121928,2093865388849387646738,0,0,0]:=by
 apply udB 1048575 1864 14759 1865 6447 0 1864 0 1865 0 0 (by decide) _ _ fullXa
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem fullXc:affineMoments 1048575 1864 14759 14760=![25782772,202005442744,0,211817833642329812,2094291143348945806694,0,0,0]:=by
 rw[show (14760:ℕ)=14759+1 by decide,momentsNext,fullXb]
 decide +kernel
private theorem fullX:affineMoments 1048575 1864 14759 16624=![27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740]:=by
 apply udB 1048575 1864 14759 14760 932 1 1864 2 1862 2 (-2) (by decide) _ _ fullXc
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem lessXa:affineMoments 1048575 1863 14755 1864=![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem lessXb:affineMoments 1048575 1863 14755 14756=![25762422,201788261682,0,211590103041216396,2091467491893371684148,0,0,0]:=by
 apply udB 1048575 1863 14755 1864 6446 0 1863 0 1864 0 0 (by decide) _ _ lessXa
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem lessXc:affineMoments 1048575 1863 14755 16618=![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 apply udB 1048575 1863 14755 14756 931 1 1862 2 1862 2 (-2) (by decide) _ _ lessXb
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem lessX:affineMoments 1048575 1863 14755 16619=![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 rw[show (16619:ℕ)=16618+1 by decide,momentsNext,lessXc]
 decide +kernel
private theorem locX0:rankKerD 0 1864=0/\localMoment 0 1864=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX1:rankKerD 0 1863=0/\localMoment 0 1863=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX2:rankKerD 5000 1864=39010332280/\localMoment 5000 1864=155886149937590:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX3:rankKerD 4999 1863=38976012280/\localMoment 4999 1863=155708571512810:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX4:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX5:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX6:rankKerD 5473 1864=47425282769/\localMoment 5473 1864=204285362718322:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX7:rankKerD 5471 1863=47366469540/\localMoment 5471 1863=203951786689722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX8:rankKerD 6082 1864=59488343807/\localMoment 6082 1864=280160165429848:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locX9:rankKerD 6079 1863=59398164820/\localMoment 6079 1863=279595696852730:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fullYa:affineMoments 1048575 3194 16661 3195=![5105610,10871545560,0,11399625449804220,27310652671368460065,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem fullYb:affineMoments 1048575 3194 16661 16661=![48122747,437924176494,0,459196269243808082,5154423470028350302344,0,0,0]:=by
 apply udB 1048575 3194 16661 3195 6733 0 3194 0 3195 0 0 (by decide) _ _ fullYa
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem fullYc:affineMoments 1048575 3194 16661 16662=![48125941,437977391728,0,459252069402700411,5155353156475655395813,0,0,0]:=by
 rw[show (16662:ℕ)=16661+1 by decide,momentsNext,fullYb]
 decide +kernel
private theorem fullY:affineMoments 1048575 3194 16661 19856=![53226759,528395341200,5433220774,554062059908960484,6839002191401534731845,104019783101080259779,99201102558884,8678211243270]:=by
 apply udB 1048575 3194 16661 16662 1597 1 3194 2 3192 2 (-2) (by decide) _ _ fullYc
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem lessYa:affineMoments 1048575 3193 16657 3194=![5102415,10861340730,0,11388924925289385,27276475196068077075,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem lessYb:affineMoments 1048575 3193 16657 16658=![48099699,437630886438,0,458888732681639217,5150030519593848199803,0,0,0]:=by
 apply udB 1048575 3193 16657 3194 6732 0 3193 0 3194 0 0 (by decide) _ _ lessYa
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem lessYc:affineMoments 1048575 3193 16657 19850=![53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540]:=by
 apply udB 1048575 3193 16657 16658 1596 1 3192 2 3192 2 (-2) (by decide) _ _ lessYb
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·intro i hi;clear * - hi;constructor <;> simp only[diagonalWidth,diagonalTop,ucF.cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem lessY:affineMoments 1048575 3193 16657 19851=![53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540]:=by
 rw[show (19851:ℕ)=19850+1 by decide,momentsNext,lessYc]
 decide +kernel
private theorem locY0:rankKerD 0 3194=0/\localMoment 0 3194=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY1:rankKerD 0 3193=0/\localMoment 0 3193=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY2:rankKerD 5584 3194=76564506485/\localMoment 5584 3194=375169102185190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY3:rankKerD 5583 3193=76515490133/\localMoment 5583 3193=374848459265785:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY4:rankKerD 7048 3194=128175928409/\localMoment 7048 3194=749975493745062:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY5:rankKerD 7046 3193=128063832825/\localMoment 7046 3193=749102272962702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY7:rankKerD 5582 3193=76484930733/\localMoment 5582 3193=374649407744142:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY8:rankKerD 6716 3194=115271129079/\localMoment 6716 3194=649492666630150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locY9:rankKerD 6713 3193=115129000938/\localMoment 6713 3193=648421391426235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zeroLocal (a:Shape) (q T H k:ℕ):a.plan.localCost q T H 0 k=0:=by
 cases a <;> norm_num [Plan.localCost,plan,order,locX0.1,locX0.2,locX1.1,locX1.2,
  locY0.1,locY0.2,locY1.1,locY1.2]
end ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
namespace ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
open ubi ueS udH udR Residual6477
set_option maxHeartbeats 3600000
set_option maxRecDepth 34000
def fixedZ:Shape->ℤ
 | .far=>159563271
 | _=>73138115
def fixedJ:Shape->ℤ
 | .far=>9334843
 | _=>3181123
def fixedBill (a:Shape) (q H:ℕ) (n z j:ℤ):ℤ:=
 let top:ℤ:=(a.seed:ℤ)*q+(a.order:ℤ)*H
 (a.fixedZ*z-a.fixedJ*j)*(top+1)+
 (((a.order/2:ℕ):ℤ)^2*(z-j)+((a.order/2+a.force:ℕ):ℤ)^2*j)*
  (top+((a.cut+a.order+4*a.order:ℕ):ℤ)*H+1)+
 n*((a.tangent*(a.tangent+1)/2:ℕ):ℤ)*(top+2*(a.tangent:ℤ)*H+1)
def primaryBill (a:Shape) (q H:ℕ) (m v r e j:ℤ):ℤ:=
 let T:=a.seed*q
 (m-j)*a.plan.localCost q T H a.base 1+v*a.plan.localCost q T H (a.base+a.peak) 3+
 r*a.plan.localCost q T H (a.base+a.reg) 2+e*a.plan.localCost q T H (a.base+a.bad) 2
def regularBill (a:Shape) (q H:ℕ):ℤ:=
 (feeRows (a.base+a.reg) a.order a.reg a.cut:ℤ)*((a.seed:ℤ)*q+(a.order:ℤ)*H+1)-a.plan.refund*q
def tailBill (a:Shape) (q H:ℕ):ℤ:=
 a.plan.L*((a.seed:ℤ)*q+1)+(a.plan.U:ℤ)*H
def margin (a:Shape) (q H h:ℕ) (t n m v b z j τ e S:ℤ):ℤ:=
 let r:=2097152-n-m-v-e
 let W:=2*(a.base:ℤ)*1476740-1+2*a.reg*r+2*a.bad*e+2*a.peak*v+(a.liftOne:ℤ)*j+4*a.order*z+S
 a.plan.sourcePart q h W τ-a.plan.cofactorPart q H h W (t+5242874) τ-
 (q:ℤ)*(a.intercept+a.slopeFee*b)-
 2*(a.primaryBill q H m v r e j+r*a.regularBill q H+e*a.tailBill q H+a.fixedBill q H n z j)
def threshold (t n m v b z J τ E S:ℤ):Shape->Prop
 | .cold=>108580833*v+591587276*b+6318163*τ+30126268988790<100000000*t+131371655*n+122883814*m+63957965*z+213530466*J+5059389*E+80785*S
 | .hot=>108580833*v+538946645*b+6318163*τ+30125543605652<100000000*t+151200570*n+122883814*m+63957965*z+213530466*J+5059389*E+80785*S
 | .far=>109896877*v+307998371*b+9589497*τ+28711673205759<100000000*t+167012961*n+114892473*m+97279458*z+228978969*J+423*E+55334*S
attribute [local irreducible] rankKerD localMoment affineMoments in
theorem vertices (a:Shape) (q:ℕ) (hq:q=1\/q=2) (t n m v b z J τ E S:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hz:0<=z) (jp:0<=J)
 (tp:0<=τ) (ep:0<=E) (sp:0<=S) (paid:threshold t n m v b z J τ E S a) :
 0<a.margin q (5*q) 0 t n m v b z J τ E S/\
 0<a.margin q (42*q) 0 t n m v b z J τ E S/\
 0<a.margin q (42*q) (37*q) t n m v b z J τ E S:=by
 cases a with
 | cold=>
  obtain ⟨r0,r1,r2,s0,s1,s2⟩:=ubQ.ub2.Xcold77 t n m v b z J τ E S pn pm pv hb hz jp tp ep sp paid
  rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩
  all_goals
   norm_num [margin,primaryBill,regularBill,tailBill,fixedBill,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.localCost,plan,feeRows,base,reg,bad,peak,order,seed,cut,tangent,force,liftOne,
    fixedZ,fixedJ,intercept,slopeFee,fullX,lessX,locX2.1,locX2.2,locX3.1,locX3.2,locX4.1,locX4.2,locX5.1,locX5.2,locX6.1,locX6.2,locX7.1,locX7.2,locX8.1,locX8.2,locX9.1,locX9.2]
  ·linarith only [r0]
  ·linarith only [r1]
  ·linarith only [r2]
  ·linarith only [s0]
  ·linarith only [s1]
  ·linarith only [s2]
 | hot=>
  obtain ⟨r0,r1,r2,s0,s1,s2⟩:=ubQ.ub2.Xhot77 t n m v b z J τ E S pn pm pv hb hz jp tp ep sp paid
  rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩
  all_goals
   norm_num [margin,primaryBill,regularBill,tailBill,fixedBill,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.localCost,plan,feeRows,base,reg,bad,peak,order,seed,cut,tangent,force,liftOne,
    fixedZ,fixedJ,intercept,slopeFee,fullX,lessX,locX2.1,locX2.2,locX3.1,locX3.2,locX4.1,locX4.2,locX5.1,locX5.2,locX6.1,locX6.2,locX7.1,locX7.2,locX8.1,locX8.2,locX9.1,locX9.2]
  ·linarith only [r0]
  ·linarith only [r1]
  ·linarith only [r2]
  ·linarith only [s0]
  ·linarith only [s1]
  ·linarith only [s2]
 | far=>
  obtain ⟨r0,r1,r2,s0,s1,s2⟩:=ubQ.ub2.Yhot77 t n m v b z J τ E S pn pm pv hb hz jp tp ep sp paid
  rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩
  all_goals
   norm_num [margin,primaryBill,regularBill,tailBill,fixedBill,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.localCost,plan,feeRows,base,reg,bad,peak,order,seed,cut,tangent,force,liftOne,
    fixedZ,fixedJ,intercept,slopeFee,fullY,lessY,locY2.1,locY2.2,locY3.1,locY3.2,locY4.1,locY4.2,locY5.1,locY5.2,locY7.1,locY7.2,locY8.1,locY8.2,locY9.1,locY9.2]
  ·linarith only [r0]
  ·linarith only [r1]
  ·linarith only [r2]
  ·linarith only [s0]
  ·linarith only [s1]
  ·linarith only [s2]
theorem positive (a:Shape) (q H h:ℕ) (hq:q=1\/q=2)
 (ht:H<=42*q) (seedBound:h+5*q<=H)
 (t n m v b z J τ E S:ℤ)
 (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hz:0<=z) (jp:0<=J)
 (tp:0<=τ) (ep:0<=E) (sp:0<=S) (paid:threshold t n m v b z J τ E S a) :
 0<a.margin q H h t n m v b z J τ E S:=by
 obtain ⟨p0,p1,p2⟩:=a.vertices q hq t n m v b z J τ E S pn pm pv hb hz jp tp ep sp paid
 have eq:37*(q:ℤ)*a.margin q H h t n m v b z J τ E S=
  (42*(q:ℤ)-H)*a.margin q (5*q) 0 t n m v b z J τ E S+
  ((H:ℤ)-5*q-h)*a.margin q (42*q) 0 t n m v b z J τ E S+
  (h:ℤ)*a.margin q (42*q) (37*q) t n m v b z J τ E S:=by
  unfold margin primaryBill regularBill tailBill fixedBill Plan.sourcePart Plan.cofactorPart Plan.localCost Plan.part
  push_cast
  ring
 have qp:0<q:=by clear * - hq;omega
 have h0:0<=42*(q:ℤ)-H:=by clear * - ht;omega
 have h1:0<=(H:ℤ)-5*q-h:=by clear * - seedBound;omega
 have h2:0<=(h:ℤ):=by positivity
 by_contra! no
 have le:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) no
 rw[eq] at le
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by clear * - qp;omega) with j|j|j
 ·linarith only [le,mul_pos j p0,mul_nonneg h1 p1.le,mul_nonneg h2 p2.le]
 ·linarith only [le,mul_nonneg h0 p0.le,mul_pos j p1,mul_nonneg h2 p2.le]
 ·linarith only [le,mul_nonneg h0 p0.le,mul_nonneg h1 p1.le,mul_pos j p2]
end ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
namespace ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
open scoped BigOperators Classical
open Residual6477
set_option maxHeartbeats 2600000
set_option maxRecDepth 9200
section
variable {ι:Type} [Fintype ι] [DecidableEq ι] (a:Shape) (k:ι→ℕ)
 (U R E V:Finset ι)
theorem primaryCap (i:ι):
 a.primary k U R E i<=a.base+a.reg+a.peak+a.bad:=by
 unfold primary auxiliary
 split_ifs <;> (clear * - a;omega)
theorem grouped (q H:ℕ)
 (u1:∀i∈U,k i=1) (kcap:∀i,k i≤3) (rr:∀i∈R,k i=2)
 (ex:∀i,i∈E↔k i=2/\i∉R) (th:∀i,i∈V↔k i=3):
 (∑i,a.plan.localCost q (a.seed*q) H (a.primary k U R E i) (k i))=
 a.primaryBill q H (Finset.univ.filter fun i=>k i=1).card V.card R.card E.card U.card:=by
 let C:=a.plan.localCost q (a.seed*q) H
 have point (i:ι):C (a.primary k U R E i) (k i)=
  (if k i=1 then C a.base 1 else 0)-(if i∈U then C a.base 1 else 0)+
  (if i∈V then C (a.base+a.peak) 3 else 0)+
  (if i∈R then C (a.base+a.reg) 2 else 0)+
  (if i∈E then C (a.base+a.bad) 2 else 0):=by
  have nr (h:k i≠2):i∉R:=fun hi=>h (rr i hi)
  have no (h:k i≠1):i∉U:=fun hi=>h (u1 i hi)
  have zero (l:ℕ):C 0 l=0:=a.zeroLocal q _ H l
  have ki:=kcap i
  interval_cases eq:k i
  ·simp [primary,eq,ex,th,nr (by clear * - eq;omega),no (by clear * - eq;omega),zero]
  ·by_cases h:i∈U <;> simp [primary,eq,h,ex,th,nr (by clear * - eq;omega),zero]
  ·by_cases h:i∈R <;> simp [primary,auxiliary,eq,h,ex,th,no (by clear * - eq;omega)]
  ·simp [primary,eq,ex,th,nr (by clear * - eq;omega),no (by clear * - eq;omega)]
 have hsum:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>point i)
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_const_zero,
  add_zero,Finset.sum_const,nsmul_eq_mul] at hsum
 have filter (A:Finset ι):(Finset.univ.filter fun i=>i∈A)=A:=by ext i;simp
 rw[filter U,filter V,filter R,filter E] at hsum
 dsimp only [primaryBill]
 rw[sub_mul]
 exact hsum
end
theorem fixedNumeric (a:Shape) (q H n z j d:ℕ)
 (bd:d+j<=z):
 let top:=a.seed*q+a.order*H
 let top2:=top+(a.cut+a.order+4*a.order)*H
 ((top+1:ℕ):ℤ)*(a.fixedZ*z-a.fixedJ*j)+
 ((top2+1:ℕ):ℤ)*((a.order/2)^2*d:ℕ)+
 ((top2+1:ℕ):ℤ)*((a.order/2+a.force)^2*j:ℕ)+
 (n:ℤ)*((a.tangent*(a.tangent+1)/2*(top+2*a.tangent*H+1)):ℕ)
 <=a.fixedBill q H n z j:=by
 have le:(d:ℤ)<=(z:ℤ)-j:=by clear * - bd;omega
 have h:=mul_le_mul_of_nonneg_left le
  (show (0:ℤ)<=((a.order/2:ℕ):ℤ)^2*((a.seed:ℤ)*q+(a.order:ℤ)*H+
   ((a.cut+a.order+4*a.order:ℕ):ℤ)*H+1) by positivity)
 dsimp only [fixedBill]
 push_cast at h ⊢
 linarith only [h]
theorem fixedCard (a:Shape) (z j:ℕ) (le:j<=z):
 (Fintype.card (ub7.Fixed.uru a.order (a.cut+a.order) z j):ℤ)=a.fixedZ*z-a.fixedJ*j:=by
 cases a
 ·change (Fintype.card (ub7.Fixed.uru 1864 16623 z j):ℤ)=_
  rw[ub7.Fixed.fixed1864 z j le]
  norm_num [fixedZ,fixedJ,Nat.cast_sub le]
  ring
 ·change (Fintype.card (ub7.Fixed.uru 1864 16623 z j):ℤ)=_
  rw[ub7.Fixed.fixed1864 z j le]
  norm_num [fixedZ,fixedJ,Nat.cast_sub le]
  ring
 ·change (Fintype.card (ub7.Fixed.uru 3194 19855 z j):ℤ)=_
  rw[ub7.Fixed.fixed3194 z j le]
  norm_num [fixedZ,fixedJ,Nat.cast_sub le]
  ring
theorem compareCounts (a:Shape) (q H h F n m v b z j τ e r S:ℕ)
 (hq:q=1\/q=2) (ht:H<=42*q) (seedBound:h+5*q<=H)
 (part:n+m+v+r+e=2097152)
 (test:threshold ((F:ℤ)-5242874) n m v b z j τ e S a)
 (ns nc rr et ec gr fx gs gc:ℕ)
 (prim:(ns:ℤ)-nc=a.primaryBill q H m v r e j)
 (regFee:(rr:ℤ)=(r:ℤ)*a.regularBill q H)
 (excFee:(et:ℤ)-ec<=(e:ℤ)*a.tailBill q H)
 (graphFee:2*(gr:ℤ)=(q:ℤ)*(a.intercept+a.slopeFee*b))
 (fixFee:(fx:ℤ)<=a.fixedBill q H n z j)
 (src:a.plan.sourcePart q h (a.width r e v j z S) τ<=2*(gs:ℤ))
 (co:2*(gc:ℤ)<=a.plan.cofactorPart q H h (a.width r e v j z S) F τ):
 ns+rr+et+(gr+fx)+gc<gs+nc+ec:=by
 have pos:=a.positive q H h hq ht seedBound ((F:ℤ)-5242874) n m v b z j τ e S
  (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  (by positivity) (by positivity) (by positivity) (by positivity) test
 have pop:2097152-(n:ℤ)-m-v-e=(r:ℤ):=by clear * - part;omega
 have w:2*(a.base:ℤ)*1476740-1+2*a.reg*r+2*a.bad*e+2*a.peak*v+(a.liftOne:ℤ)*j+4*a.order*z+S=
  (a.width r e v j z S:ℤ):=by
  unfold width
  have one:1<=2*a.base*1476740:=by cases a <;> decide
  push_cast [Nat.cast_sub one]
  ring
 dsimp only [margin] at pos
 rw[pop,w,sub_add_cancel] at pos
 apply Int.ofNat_lt.mp
 push_cast
 linarith only [pos,prim,regFee,excFee,graphFee,fixFee,src,co]
end ProximityPrize.SubmissionBinaryLower.ueX.Grade77.Shape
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open uht ueF ucb
open udl (Data)
open udl.Exc73 (uhu)
namespace Grade77.Shape
variable {u₀ u₁:I→K} {q:ℕ} (a:Shape) (f:Model u₀ u₁ q)
def surplus (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (b score:ℕ) (den:K[X][X]):Prop:=
 let H:=mixed q f.F
 let T:=a.seed*q
 let s:=a.order
 let J:=a.cut
 let W:=a.width (regular f).card (uhu f).card (three f).card U.card t.natDegree score
 let m:=a.primary f.k U (regular f) (uhu f)
 let Rows:=ub7.rows s a.graph a.degree q (a.height b)
 (∑i,Fintype.card (Seeds (m i) s q T))+
 (∑r:↥(regular f),Fintype.card (ubo.TightTests (m r.val) s a.reg J q (T+s*H)))+
 Fintype.card (ud2 (Fin (uhu f).card) s (J+s) T H (fun _=>a.bad))+
 Fintype.card (Rows⊕p.Charge s (J+s) (T+s*H) a.tangent a.force)+
 Fintype.card (GradedSlots wY (W-wdeg wY f.F) (s-1) q (T-H) (J-4) den.natDegree (seedDegree den)) <
 Fintype.card (GradedSlots wY W s q T J den.natDegree (seedDegree den))+
 (∑i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H)))+
 Fintype.card (ud7 (Fin (uhu f).card) s (J+s) T H (fun _=>a.bad) (fun _=>2))
theorem chargeBound (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree) (tight:p.tight=true):
 (Fintype.card (p.Charge a.order (a.cut+a.order) (a.seed*q+a.order*mixed q f.F) a.tangent a.force):ℤ)<=
 a.fixedBill q (mixed q f.F) (count f.k 0) t.natDegree U.card:=by
 rw[ed] at dd
 have le:U.card<=t.natDegree:=by clear * - dd;omega
 unfold ub7.wfu.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,zGW,Fintype.card_subtype]
 simp only [Fintype.card_fin,tight,ed,Nat.cast_add,Nat.cast_mul]
 have card:(Fintype.card (ub7.Fixed.upc true a.order (a.cut+a.order) t.natDegree U.card):ℤ)=
  a.fixedZ*t.natDegree-a.fixedJ*U.card:=a.fixedCard _ _ le
 rw[card]
 have h:=a.fixedNumeric q (mixed q f.F) (count f.k 0) t.natDegree U.card p.D.natDegree dd
 dsimp only at h
 simp only [Nat.cast_add,Nat.cast_mul] at h
 simpa only [add_assoc,count] using h
theorem sufficient (hq:q=1\/q=2) (win:ResidualWindow f) (kcap:∀i,f.k i≤3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1)
 (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<=t.natDegree) (tight:p.tight=true)
 (b score:ℕ) (lo:36<=b) (den:K[X][X]) (seedBound:seedDegree den+5*q<=mixed q f.F)
 (bounds:a.limits ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (uhu f).card
  b t.natDegree U.card den.natDegree)
 (price:score<=a.liftZero*count f.k 0+5*a.graph*b)
 (test:threshold ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  b t.natDegree U.card den.natDegree (uhu f).card score a):
 a.surplus f U S P t p b score den:=by
 let H:=mixed q f.F
 let T:=a.seed*q
 let h:=seedDegree den
 let R:=regular f
 let E:=uhu f
 let V:=three f
 let W:=a.width R.card E.card V.card U.card t.natDegree score
 let m:=a.primary f.k U R E
 have part:count f.k 0+count f.k 1+count f.k 3+R.card+E.card=2097152:=udl.part f kcap
 obtain ⟨_,_,_,roomS,roomC⟩:=limits.use bounds part win.lower price
 change 1048575*(a.cut+a.order)+a.order*den.natDegree<=W at roomS
 change 1048575*(a.cut+a.order-5)+(a.order-1)*den.natDegree<=W-f.WF at roomC
 rw[show a.cut+a.order-5=a.cut-4+(a.order-1) by cases a <;> decide] at roomC
 have wF:f.WF<=W:=by
  have cap:=win.weightCap
  have big:5669630<=1048575*(a.cut+a.order):=by cases a <;> decide
  exact cap.trans (big.trans ((Nat.le_add_right _ _).trans roomS))
 obtain ⟨hT,sr,cr,hc,localBound⟩:=a.plan.seedBounds a.valid q H h win.height seedBound
 change H<=T at hT
 change q*(a.order+2*(a.base+a.reg+a.peak+a.bad))<=T-H+1 at localBound
 have reg2 (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp hi).2.1
 have exc2 (i:I):i∈E↔f.k i=2/\i∉R:=by simp [E,R,uhu]
 have tri3 (i:I):i∈V↔f.k i=3:=by simp [V,three]
 have leSeed (i:I):a.plan.localCost q T H (m i) (f.k i)=
  (Fintype.card (Seeds (m i) a.order q T):ℤ)-
   Fintype.card (Seeds (m i-f.k i) (a.order-1) q (T-H)):=by
  have hd:m i<=a.base+a.reg+a.peak+a.bad:=a.primaryCap f.k U R E i
  have r1:q*(a.order+2*m i)<=T+1:=by
   have le:=Nat.mul_le_mul_left q (show a.order+2*m i<=a.order+2*(a.base+a.reg+a.peak+a.bad)
    by clear * - hd;omega)
   exact le.trans (localBound.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))
  have r2:q*(a.order-1+2*(m i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (show a.order-1+2*(m i-f.k i)<=a.order+2*(a.base+a.reg+a.peak+a.bad)
    by clear * - hd;omega)).trans localBound
  have c1:=udb (m i) a.order q T r1
  have c2:=udb (m i-f.k i) (a.order-1) q (T-H) r2
  unfold Residual6477.Plan.localCost
  zify [hT] at c1 c2
  simp only [plan]
  linarith only [c1,c2]
 have sumSeed:=(a.grouped f.k U R E V q H u1 kcap reg2 exc2 tri3)
 change (∑i,a.plan.localCost q T H (m i) (f.k i))=
  a.primaryBill q H (count f.k 1) V.card R.card E.card U.card at sumSeed
 simp only [leSeed,Finset.sum_sub_distrib,<-Nat.cast_sum] at sumSeed
 have sumReg:(∑r:↥R,Fintype.card (ubo.TightTests (m r.val) a.order a.reg a.cut q (T+a.order*H)))=
  R.card*Fintype.card (ubo.TightTests (a.base+a.reg) a.order a.reg a.cut q (T+a.order*H)):=by
  have same (r:↥R):m r.val=a.base+a.reg:=by
   simp only [m,primary,auxiliary,reg2 r.val r.property,r.property]
   simp
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
 have rc:(Fintype.card (ubo.TightTests (a.base+a.reg) a.order a.reg a.cut q (T+a.order*H)):ℤ)=a.regularBill q H:=by
  have eq:=a.plan.regularCost a.valid q T H hc
  change _=(feeRows (a.base+a.reg) a.order a.reg a.cut:ℤ)*((T:ℤ)+a.order*H+1)-a.plan.refund*q at eq
  unfold regularBill
  simp only [T,Nat.cast_mul] at eq ⊢
  exact eq
 have tail:(Fintype.card (ud2 (Fin E.card) a.order (a.cut+a.order) T H (fun _=>a.bad)):ℤ)-
  Fintype.card (ud7 (Fin E.card) a.order (a.cut+a.order) T H (fun _=>a.bad) (fun _=>2))<=
  (E.card:ℤ)*a.tailBill q H:=by
  have h0:=a.plan.tailDebt a.valid E.card T H hT
  unfold tailBill
  simp only [T,Nat.cast_mul] at h0 ⊢
  exact h0
 have lowG:a.plan.sourcePart q h W den.natDegree<=
  2*(Fintype.card (GradedSlots wY W a.order q T a.cut den.natDegree h):ℤ):=by
  rw[<-a.plan.sourceEq a.valid W q h den.natDegree,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 W a.order q T a.cut den.natDegree h (by decide)
   (by simpa only [Nat.mul_comm den.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (W-f.WF) (a.order-1) q (T-H) (a.cut-4) den.natDegree h):ℤ)<=
  a.plan.cofactorPart q H h W f.WF den.natDegree:=by
  rw[<-a.plan.cofactorEq a.valid W f.WF q H h den.natDegree wF hT,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (W-f.WF) (a.order-1) q (T-H) (a.cut-4) den.natDegree h (by decide)
   (by simpa only [Nat.mul_comm den.natDegree] using roomC) cr).2
 unfold surplus
 dsimp only
 rw[Fintype.card_sum,f.fw]
 refine a.compareCounts q H h f.WF (count f.k 0) (count f.k 1) V.card b t.natDegree U.card
  den.natDegree E.card R.card score hq win.height seedBound part test _ _ _ _ _ _ _ _ _
  sumSeed ?_ tail (a.graphBill q b lo) (a.chargeBound f U S P t p ed dd tight) lowG highG
 rw[sumReg,Nat.cast_mul,rc]
theorem pay (hq:q=1\/q=2) (win:ResidualWindow f) (kcap:∀i,f.k i≤3)
 (U:Finset I) (S:Finset K) (P:K->K[X]) (t:K[X]) (p:Data f U S P t)
 (u1:∀i∈U,f.k i=1) (sz:100000000000≤S.card) (tr:t.natDegree≤6000)
 (ct:count f.k 0+count f.k 1+count f.k 3<=112561)
 (b score:ℕ) (lo:36<=b) (hi:b<=10400)
 (den:K[X][X]) (red:udR.IsReduced ((f.F.coeff 1).coeff 4) den)
 (bounds:a.limits ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (uhu f).card
  b t.natDegree U.card den.natDegree)
 (price:score<=a.liftZero*count f.k 0+5*a.graph*b)
 (gain:K->ℕ)
 (path:∃g:ub7.Graph K q b,g.S=S/\∃A:K[X],A≠0/\A.natDegree≤373553/\
  g.Passage A f.F BinaryIRSProfile.domain P t a.graph gain)
 (Az:K->Finset I) (native:∀z∈S,NativeAt f z (P z) (Az z))
 (unitfit:∀z∈S,∀i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
 (gap:∀z∈S,G_val f.WF f.k (Az z)<82301)
 (low:∀z∈S,score≤a.liftZero*((Az z).filter fun i=>f.k i=0).card+gain z)
 (more:a.surplus f U S P t p b score den):
 FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 let H:=mixed q f.F
 let T:=a.seed*q
 let W:=a.width (regular f).card (uhu f).card (three f).card U.card t.natDegree score
 let R:=↥(regular f)
 let m:=a.primary f.k U (regular f) (uhu f)
 let ext:=ub7.rows a.order a.graph a.degree q (a.height b)
 have hH:=win.height
 have lowH:=u8I q f.F f.quartic
 obtain ⟨leT,room,size,qh,priceTop⟩:=a.sample q H S.card hq hH lowH sz
 have card:18446744073709551616<=Fintype.card K:=by rw[BF64.card_ext3] <;> decide
 have trK:t.natDegree<Fintype.card K:=by clear * - tr card;omega
 have part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+(uhu f).card=2097152:=udl.part f kcap
 obtain ⟨cap,post,toll,_⟩:=limits.use bounds part win.lower price
 change W+a.order*(f.WF-1048574)<=a.travel at cap
 change W+a.order*(f.WF-1048574)<=a.post+2*a.reg*(regular f).card at post
 have even:a.order%2=0:=by cases a <;> decide
 have vert:1<=a.order:=by cases a <;> decide
 have jb:2<=a.cut+a.order:=by cases a <;> decide
 have mov:ub7.Travel ext f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (udl.high f) S P t a.order a.degree wY (W+a.order*(f.WF-(wY-1))) (T+a.order*H) a.high gain:=by
  obtain ⟨g,ge,A,nz,hA,pa⟩:=path
  obtain ⟨total,le⟩:=udl.floor f kcap
  have large:1977000<=(udl.high f).card:=by clear * - total ct;omega
  have sg:100000000000<=g.S.card:=by rw[ge];exact sz
  have ready (k:ℕ) (hk:k<=a.degree):=a.capacity b (W+a.order*(f.WF-1048574)) q H
   (udl.high f).card g.S.card A.natDegree k lo hi cap hH large le sg hA hk
  have first:=ready 0 (Nat.zero_le _)
  rw[<-ge]
  exact g.travel a.strip a.order a.graph a.degree wY _ _ a.high gain A (a.height b)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (udl.high f) (ubx.ugF u₀ u₁ q)
   first.1 nz (fun k hk=>(ready k hk).2.1.trans card) first.2.2.1
   (by cases a <;> decide) (fun k hk=>(ready k hk).2.2.2)
   f.F P t f.slope.le f.invariant even (by cases a <;> decide) pa
 have reg2 (i:I) (hi:i∈regular f):f.k i=2:=(Finset.mem_filter.mp hi).2.1
 have exc2 (i:I):i∈uhu f↔f.k i=2/\i∉regular f:=by simp[uhu]
 have tri3 (i:I):i∈three f↔f.k i=3:=by simp[three]
 have geHigh (i:I) (hi:i∈udl.high f):a.high<=resultantOrder (m i) (f.k i) a.order:=by
  have ki:f.k i=2:=(Finset.mem_filter.mp hi).2
  exact a.high_order f.k U (regular f) (uhu f) i ki (or_iff_not_imp_left.mpr fun h=>(exc2 i).mpr ⟨ki,h⟩)
 let eqv:Fin (uhu f).card ≃ ↥(uhu f):=(Fintype.equivFinOfCardEq (Fintype.card_coe (uhu f))).symm
 let ex (j:Fin (uhu f).card):=(eqv j).val
 have he (j:Fin (uhu f).card):ex j∈uhu f:=(eqv j).property
 have kh (j:Fin (uhu f).card):f.k (ex j)=2:=((exc2 _).mp (he j)).1
 have bad (j:Fin (uhu f).card):ueK.exceptional f (ex j):=by
  by_contra ok
  exact ((exc2 _).mp (he j)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kh j,ok⟩)
 have xt (j:Fin (uhu f).card):
  ∃L:Fibre K,L≠0/\Bounds L 0 2 H/\
   (localized (BinaryIRSProfile.domain (ex j)) (linePow u₀ u₁ q (ex j)) f.fc).coeff 0=(Polynomial.X:Fibre K)^3*L:=by
  obtain ⟨L,ne,bd,eq⟩:=ukE f (show mixed q f.F<=H from le_rfl) (ex j) (bad j)
  rw[kh j] at bd eq
  exact ⟨L,ne,bd,eq⟩
 choose lg hn hb hx using xt
 obtain ⟨Q,E,qn,qd,exc,ht,wt,line,roots⟩:=ub7.uBXG77
  (w:=wY) (W:=W) (WF:=f.WF) (s:=a.order) (q:=q) (T:=T) (H:=H) (J:=a.cut)
  (d:=a.tangent) (d1:=a.force) (h:=a.high) (A:=ext) (bonus:=gain)
  (by decide) vert leT BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (ubx.ugF u₀ u₁ q) f.k m (a.auxiliary (regular f) (uhu f))
  (Subtype.val:R->I) (fun _=>a.reg) (regular f) a.reg a.bad
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) ex kh
  (fun i hi=>by
   by_cases hr:i∈regular f
   ·exact .inl ⟨⟨i,hr⟩,rfl,by simp[auxiliary,hr]⟩
   have hm:i∈uhu f:=by by_contra en;exact hi (by simp[auxiliary,hr,en])
   exact .inr ⟨eqv.symm ⟨i,hm⟩,congrArg Subtype.val (eqv.apply_symm_apply ⟨i,hm⟩),by simp[auxiliary,hr,hm]⟩)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted den red
  f.quartic f.degree f.ord f.exactOrd
  (fun r=>reg2 _ r.property) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  lg hx hn hb bad jb U S P t p (room.trans_le card) trK size qh even (udl.high f) geHigh mov more
 have excCap:E.card<=2097152*(42*q):=by
  have rc:Fintype.card R<=2097152:=by
   rw[show Fintype.card R=(regular f).card from Fintype.card_coe _]
   exact (Finset.card_le_univ _).trans BinaryLargeGap.index_card.le
  exact exc.trans (Nat.mul_le_mul rc hH)
 have weight:ubm Q wY<=a.post:=Nat.le_of_add_le_add_right (wt.trans post)
 have fit (z:K) (hz:z∈S) (i:I):i∈Az z↔
  (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
  let d:=native z hz
  rw[udz]
  have h:=d.fullFits i
  rw[d.fitSet,d.message,d.received] at h
  exact h
 have pair (z:K) (hz:z∈S):U⊆Az z:=fun i hi=>(fit z hz i).mpr (p.force i hi z hz)
 have forced (z:K) (hz:z∈S):three f⊆Az z:=by
  let d:=native z hz
  intro i hi
  rw[<-d.fitSet]
  exact d.forcedFits i (by rw[d.orders];exact (tri3 i).mp hi)
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x3f8f6dbbe9541f00*q):=by
  refine SliceTicket.lineOrder Q a.base a.degree (a.top*q) a.post a.deficit
   (a.ticket q) (a.ticket_ok q hq) qn qd (fun j i=>(ht j i).trans priceTop) weight ?_ ?_
  ·intro z hz
   obtain ⟨h,ne⟩:=Finset.mem_sdiff.mp hz
   let d:=native z h
   have pd:(P z).natDegree<=wY:=by rw[<-d.message];exact d.D.hPdeg
   have onF:evalContact (ubu f.F z) (P z)=0:=by
    have hh:=d.D.hFvan
    rw[<-ubY.ubN.F,d.contact,d.message] at hh
    exact hh
   have many:1476740<=(Az z).card:=by rw[<-d.fitSet];exact (show 1476740<=ubx.A by decide).trans d.D.hAz_card
   exact roots z ne h (Az z) pd onF (fit z h) (unitfit z h)
    (a.load f.k U (regular f) (uhu f) (three f) (Az z) score (gain z) t.natDegree u1 kcap reg2 exc2 tri3
     (pair z h) (forced z h) many (low z h))
  ·intro z hz
   have h:=(Finset.mem_sdiff.mp hz).1
   have zero:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    exact fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
   have gapZ:=gap z h
   rw[<-urQ f kcap (Az z)] at gapZ
   exact a.deficit_bound f.k U (regular f) (uhu f) (three f) (Az z)
    (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) score t.natDegree f.WF
    (count f.k 0) (ubm Q wY) u1 kcap reg2 exc2 tri3 (pair z h) (forced z h) zero gapZ
    (fun i hi=>line i (fun hk h0=>unitfit z h i hk hi (by rw[h0,eval_zero]))) wt win.lower toll
 refine ⟨E,1,fun _=>S \ E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one]
  clear * - excCap
  omega
end Grade77.Shape
end ProximityPrize.SubmissionBinaryLower.ueX
end ProofsExcCapture73
end
