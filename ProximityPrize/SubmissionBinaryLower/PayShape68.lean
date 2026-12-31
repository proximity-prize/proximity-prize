import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace ufN
section
namespace Rate1000
section
def charge(d k:ℕ):ℤ:=(5000-free 2200 1000 k:ℕ)*(height d k:ℤ)
theorem chunk(d i j:ℕ)(a b c e:ℤ)(ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5000-free 2200 1000 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total(d:ℕ)(lo:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=149763593991853750+14711595586500000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4800,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5000-free 2200 1000 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have t1:=chunk d 4800 8800 5 (-24000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 9028 0 20000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 9028 13028 0 20000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 13028 19590 0 20000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4800<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1000 19589 q (height d)
theorem price(q d:ℕ)(lo:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(299527187983707500+29423191173000000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5000-free 2200 1000 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
end
end Rate1000
namespace Rate1350
section
def charge(d k:ℕ):ℤ:=(6750-free 2200 1350 k:ℕ)*(height d k:ℤ)
theorem chunk(d i j:ℕ)(a b c e:ℤ)(ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(6750-free 2200 1350 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total(d:ℕ)(lo:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=203346766276227563+20947675256775000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 3400,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:6750-free 2200 1350 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have t1:=chunk d 3400 8800 5 (-17000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 9028 0 27000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 9028 13028 0 27000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 13028 19590 0 27000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 3400<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1350 19589 q (height d)
theorem price(q d:ℕ)(lo:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(406693532552455126+41895350513550000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(6750-free 2200 1350 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
end
end Rate1350
def level80(rate:Bool):ℕ:=if rate then 1350 else 1000
def cost80(rate:Bool)(d:ℕ):ℕ:=if rate then 78806*d/100000 else 55345*d/100000
def number80(lite:Bool)(light:Option Bool):ℕ:=
 match light with
 | none=>ufI lite
 | some r=>level80 r
def paid80(lite:Bool)(light:Option Bool)(d:ℕ):ℕ:=
 match light with
 | none=>ue2 lite d
 | some r=>cost80 r d
theorem numberLe(lite:Bool)(light:Option Bool):number80 lite light<=1642:=by
 cases light with
 | none=>cases lite<;>decide
 | some r=>cases r<;>cases lite<;>decide
theorem fee80(lite:Bool)(light:Option Bool)(q d:ℕ)(lo:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (number80 lite light) 19589 q (height (d+1)))<=
   q*(546015220487565008+53163244486338000*(paid80 lite light d:ℤ)):=by
 cases light with
 | none=>exact u1q lite q d lo
 | some r=>
  cases r
  ·apply(Rate1000.price q (d+1) (by omega)).trans
   apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
   simp only[paid80,cost80,Bool.false_eq_true,if_false]
   omega
  ·apply(Rate1350.price q (d+1) (by omega)).trans
   apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
   simp only[paid80,cost80,if_true]
   omega
end
end ufN
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitRowShape68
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
namespace uiv
open ub7.u3Z
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
private theorem u7J{x y u v W R C cheap paid tests:ℕ}{ct dt cost discount:ℤ}
 (h1:u<=2*x)(h2:2*y<=v)(h3:2*(cheap:ℤ)<=ct)(h4:(paid:ℤ)+discount<=dt)
 (h5:2*(tests:ℤ)<=cost)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
 W+C+(tests+(cheap+paid))+y< x+R:=by omega
theorem tester_cap(q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (460000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=card_bound e (β*2200) (460000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
theorem u8x(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=122000000)(E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o d (2*count f.k 0+t.natDegree))
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=workload f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (Seeds (ucC f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f U r.val) 2200 191 10789 (T+2200*H))) +
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.Charge 2200 10789 (T+2200*H) 6390 8700) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2199 q (T-H) 10784) <
    Fintype.card (TotalSlots wY W 2200 q T 10789) +
     ∑ i,Fintype.card (Seeds (ucC f U i-f.k i) 2199 q (T-H)):=by
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=workload f U L t.natDegree B+11000*e
  have hpos:=u8B f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
  have hd:1048575*10789<=W/\1048575*10784<=W-f.WF/\f.WF<=W:=by
   unfold W workload ufJ A48
   omega
  obtain⟨hsr,hcr,hWle⟩:=hd
  have hrt:q*10789<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*10784<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f U i) (f.k i) =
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
      slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d (2*count f.k 0+t.natDegree)+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (linearDimension wY W 2200 q T 10789 1:ℤ):=by
    rw[un7 f U u1 T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2199 q (T-H) 10784 2:ℤ)+_+_+_-_ <
     (linearDimension 1048575 W 2200 q T 10789 1:ℤ)
    rw[hse,hce]
    unfold uhF ueB at hpos
    dsimp only[T,H,W,exceptional,workload] at hpos ⊢
    push_cast at hpos ⊢
    linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 3791 2200 191 10789*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[<-hcast] at hlin
  exact u7J hlow hhigh cheap rule (tester_cap q H e β) hlin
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
theorem cert51(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=122000000)(E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o d (2*count f.k 0+t.natDegree))
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ)(low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=258200000)
  (tr:t.natDegree<=6565)(eff:effective f U L t.natDegree B<=21805000000)
  (mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 gain):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=workload f U L t.natDegree B
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsurp:=u8x f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o d e β bl rule small E cheap pass
  have room:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have hsize:T+2200*H+(10789+4*2200)*H< S.card:=by unfold T H;omega
  have joint (z:K)(hz:z∈S):U⊆Az z:=by
   intro i hi
   apply(agree z hz i).mpr
   rw[<-udz]
   exact p.force i hi z hz
  have edge:wY*(10789+4*2200)<=W+2200*(f.WF-(wY-1)):=by
   have hRegLo:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f kcap;omega
   unfold W workload ufJ A48 wY
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=ub7.uBXG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=10789) (d:=6390)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f U) (ufg f)
   (Subtype.val:R->I) (fun _=>191) (regular f) 191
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=460092400*q:=by
   intro j a
   have:T+2200*H<=460092400*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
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
   unfold W workload
   have hl:=low z hz
   unfold ufJ A48 at hload ⊢
   omega
  have hWint:(W:ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+10200*U.card+8800*t.natDegree+B:=by
   unfold W workload ufJ A48
   omega
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=258200000:=by
   intro z hz
   have hsite (i:I)(hi:i∈Az z):
     (7200:ℤ)+2200*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (10200:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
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
theorem pay51(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(lite:Bool)(light:Option Bool)(bl:β<=1)(rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=122000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.paid80 lite light d) e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ)(low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=258200000)
  (tr:t.natDegree<=6565)(eff:effective f U L t.natDegree B<=21805000000)
  (mid:effective f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21980000000+4000*13000)
  (cap:effective f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22246000000+13028*13000)
  (mode:(o=0/\d=0/\gain=0)\/(o=1/\36<=d/\d<=11315 /\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=380289 /\
     g.Passage A f.F BinaryIRSProfile.domain P t (ub7.ufN.number80 lite light) gain)):
  FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o (ub7.ufN.paid80 lite light d) (2*count f.k 0+t.natDegree))(mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 gain):
   uj2 u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.paid80 lite light d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit (by omega) tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill];positivity) (ub7.uACV _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.ufN.number80 lite light) 19589 q (ub7.ufN.height (d+1)))<=graphBill q 1 (ub7.ufN.paid80 lite light d) (2*count f.k 0+t.natDegree):=by
  simp only[graphBill,Nat.cast_one,mul_one,if_neg (by decide:¬(2:ℕ)<=1)]
  exact ub7.ufN.fee80 lite light q d hlo
 apply enough _ hc
 obtain⟨l,u⟩:=floor f kcap
 have H:20500000000<=effective f U L t.natDegree B:=by
  have:=part f kcap
  unfold effective workload ufJ A48
  omega
 rw[<-ge]
 exact ub7.ufN.u7L (ub7.ufN.number80 lite light) (ub7.ufN.numberLe lite light) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
theorem pay71(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(kcap:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(lite:Bool)(bl:β<=1)(rule:Allowance f U S P t p β)
  (small:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=122000000)
  (ready:ub7.ulB.Ready f.F S (f.WF-1048574) e β)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (ub7.ufN.ue2 lite d) e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(van:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (many:∀z∈S,A48<=(Az z).card)
  (agree:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced:∀z∈S,three f⊆Az z)
  (gain:K→ℕ)(low:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+gain z)
  (unitfit:∀ z∈S,∀ i,f.k i=0->i∈Az z->(fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=258200000)
  (tr:t.natDegree<=6565)(eff:effective f U L t.natDegree B<=21805000000)
  (mid:effective f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21980000000+4000*13000)
  (cap:effective f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22246000000+13028*13000)
  (mode:(o=0/\d=0/\gain=0)\/(2<=o/\36<=d/\d<=11315 /\
    ∃g:ub7.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=380289 /\
     g.uADY o A f.F BinaryIRSProfile.domain P t (ub7.ufN.ufI lite) gain)):
  FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply pay47 hq
 have enough (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=graphBill q o (ub7.ufN.ue2 lite d) (2*count f.k 0+t.natDegree))(mov:ub7.Travel E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 gain):
   uj2 u₀ u₁ q S P Az:=
  cert51 f hq wfLo wfHi height lower kcap U S P t p u1 ed dd L B o (ub7.ufN.ue2 lite d) e β bl rule small E cheap ready pass
    Az deg van many agree forced gain low unitfit sz tl tr eff mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨ho,hlo,hhi,g,ge,A,nz,ad,pa⟩
 ·exact enough Empty (by simp[graphBill,ub7.ufN.ue2]) (ub7.uACV _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (ub7.rows 2200 (ub7.ufN.ufI lite) 19589 q (ub7.ufN.height (d+1)) ⊕ ub7.Graph.Tail73 q d o)<=graphBill q o (ub7.ufN.ue2 lite d) (2*count f.k 0+t.natDegree):=by
  have c:=ub7.ufN.u1q lite q d hlo
  have rd:ub7.ufN.ue2 lite d=d:=by
    unfold ub7.ufN.ue2
    split_ifs<;>omega
  rw[Fintype.card_sum,rd]
  simp only[ub7.Graph.Tail73,Fintype.card_prod,Fintype.card_fin,graphBill,if_pos ho]
  rw[rd] at c
  push_cast
  linarith only[c]
 apply enough _ hc
 obtain⟨l,u⟩:=floor f kcap
 have H:20500000000<=effective f U L t.natDegree B:=by
  have:=part f kcap
  unfold effective workload ufJ A48
  omega
 rw[<-ge]
 exact ub7.ufN.uAen o (ub7.ufN.ufI lite) (by cases lite<;>decide) g wY _ 19589 12990 gain A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) hlo hhi nz ad (ge.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
