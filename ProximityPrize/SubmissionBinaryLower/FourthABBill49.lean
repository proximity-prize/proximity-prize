import ProximityPrize.SubmissionBinaryLower.FourthCuts62
import ProximityPrize.SubmissionBinaryLower.FourthPrRate48







set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
open Projective47
local notation "L₀" => AlgebraicClosure K
theorem primitive50 (ct:ChartNative47 D) (E:K[X])
  (div:∀B:K[X],E∣liftC D B 1):IsUnit E:=by
 apply isCoprime_zero_right.mp
 apply (zcop _ _).mpr
 intro ξ
 left
 intro ex
 have vanish (B:K[X]):zmap ξ (D.f0.eval B+B.derivative*D.f1.eval B)=0:=by
  obtain ⟨W,h⟩:=div B
  rw[cOne] at h
  rw[h,map_mul,ex,zero_mul]
 have van (B:K[X]):=vanish B
 simp only[map_add,map_mul,←eval_map_apply] at van
 have fz:D.f0.map (zmap ξ)=0:=by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
   (algebraMap K L₀).injective
  ·intro a
   have c:=van (C a)
   rw[derivative_C,map_zero,zero_mul,add_zero] at c
   rwa [show zmap ξ (C a)=algebraMap K L₀ a by simp[zapply]] at c
  ·exact lt_of_le_of_lt (natDegree_map_le.trans D.f0_natDegree_le)
    (by rw[BF64.card_ext3];decide)
 apply (nat_prim ct ξ).resolve_left (not_not.mpr fz)
 let f:K→ L₀:=fun a=> zmap ξ X+algebraMap K L₀ a
 have inj:Function.Injective f:=fun a b e=>(algebraMap K L₀).injective (add_left_cancel e)
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
 ·intro a
  have c:=van (X+C a)
  rw[derivative_add,derivative_X,derivative_C,add_zero,map_one,fz,eval_zero,
   one_mul,zero_add,map_add,show zmap ξ (C a)=algebraMap K L₀ a by simp[zapply]] at c
  exact c
 ·exact lt_of_le_of_lt (natDegree_map_le.trans D.f1_natDegree_eq.le)
   (by rw[BF64.card_ext3];decide)
theorem u_dvd50 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  {y:K} (a:u.Admit B g y) {U V:K[X]} (hu:j.h u.z=U*V) {expR:ℕ} (ur:U∣p.r u.z^expR):
  U∣p.r u.z:=by
 obtain ⟨c,E,R,cn,hU,hR,cp⟩:=reduce47 U (p.r u.z) (.inr u.hz.rn)
 have pr:IsCoprime U (p.xh y*p.r y^4*v.t^6):=
  ((a.rx.mul_right a.sr.symm.pow_right).mul_right ch.rt.pow_right).pow_left.of_isCoprime_of_dvd_left ur
 have im:IsUnit E:=by
  apply primitive50 (x.chart u.z u.hz.mem)
  intro P
  rw[←x.cform p u.z u.hz.mem]
  have eq:=u.pull y a.mem P 1
  rw[show p.xh u.z=j.h u.z*p.r u.z from rfl] at eq
  have div (h r l m t A W:K[X]) (hn:h≠0) (hh:h=U*V)
    (e:h^2*A=h*r*l*m^4*t^6*W):U∣l*m^4*t^6*(r*W):=by
   have e1:h*A=l*m^4*t^6*(r*W):=by
    apply mul_left_cancel₀ hn
    linear_combination e
   rw[←e1,hh];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have d:U∣p.r u.z*p.con w u.z P 1:=pr.dvd_of_dvd_mul_left
   (div _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) hu eq)
  rw[hU,hR,mul_assoc] at d
  exact cp.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp d)
 rw[hU,hR]
 exact mul_dvd_mul_left _ im.dvd
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
private theorem point64 {D:K[X]} (h:IsCoprime D Ndom) (i:I):
  D.eval (BinaryIRSProfile.domain i)≠0:=by
 intro e
 obtain ⟨a,b,c⟩:=h
 have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
 simp only[eval_add,eval_mul,e,locator_root,mul_zero,add_zero,eval_one,zero_ne_one] at t
theorem clean_fit64 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (y:K) (hy:y∈W)
  (lm:Motion48.mass g Az y≤ℓ)
  (gap:B6401FactorBound.G_val g.WF g.k (Az y)<72501)
  (lo:0<cost (x.d u.z u.hz.mem).D):
  let D:=(x.d u.z u.hz.mem).D
  Crop51.Weighted64 D (u.numer y) (u.denom y) v.t ℓ (311300+2*(D.n3:ℤ)-(cost D:ℤ)):=by
 let d:=x.d y (all y hy).good.mem
 let A:=Finset.univ.filter fun i=>g.k i=0
 let H:=(Az y).filter fun i:I=>g.k i=0
 let T:=Finset.univ.filter fun i:I=>g.k i=1∧v.t.eval (BinaryIRSProfile.domain i)=0
 have n:1477700≤ d.D.Az.card:=by have:=d.D.hAz_card;unfold B6407HybridP64.A at this;omega
 have h:d.D.Az⊆(fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t\A)∪(H∪T):=by
  intro i hi
  have sub:W⊆u.V:=fun z h=>(all z h).mem
  by_cases zero:g.k i=0
  ·exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨d.fitSet ▸ hi,zero⟩))
  by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
  ·have low:¬2≤ g.k i:=fun hi=>u.tclear47 x hq i hi ch.rt t
   exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,t⟩))
  have yn (z:K) (h:z∈W):(u.denom z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (point64 (all z h).sn i) t
  have zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0:=by
   rw[denom,eval_mul];exact mul_ne_zero (point64 ch.rn i) t
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,?_⟩,by simp[A,zero]⟩)
  have a:=u.rigid x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y
  unfold aligned at a
  rw[numer,x.msg y (all y hy).good.mem,eval_add,eval_mul,d.D.hagree i hi,
   d.received,(x.d u.z u.hz.mem).received]
  change (u.denom u.z).eval _*(_+_)+_=_
  linear_combination a+(u.denom u.z).eval (BinaryIRSProfile.domain i)*
   (u₀ i+y^q*u₁ i)*CharTwo.two_eq_zero (R:=K) -
   (u.denom y).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)*CharTwo.two_eq_zero (R:=K)
 let d₀:=x.d u.z u.hz.mem
 let Good:=fitsProjective47 d₀.D (u.numer y) (u.denom y) v.t \ A
 let F:=Az y ∩ Good
 rw[d.fitSet] at h n
 have bound:(Az y).card≤F.card+(H.card+T.card):=by
  refine (Finset.card_le_card (show Az y⊆F∪(H∪T) from ?_)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le H T) _))
  intro i hi
  rcases Finset.mem_union.mp (h hi) with a|a
  ·exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,a⟩)
  ·exact Finset.mem_union_right _ a
 have one:(F.filter fun i=>g.k i=1).card≤((Az y).filter fun i=>g.k i=1).card:=
  Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
 have three:((Az y).filter fun i=>3≤g.k i).card≤d₀.D.n3:=by
  unfold KerD45Data.n3
  rw[d₀.orders]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have tot:=d.D.a_sum_eq_card
 unfold KerD45Data.a0 KerD45Data.a1 KerD45Data.a2 KerD45Data.a3 at tot
 rw[d.orders,d.fitSet] at tot
 change 0<cost d₀.D at lo
 have ce:(cost d₀.D:ℤ)=(g.WF:ℤ)-5242874:=by
  unfold cost at lo ⊢
  rw[d₀.weight,show wY=1048575 from rfl] at lo ⊢
  omega
 change H.card≤ℓ at lm
 change Crop51.Weighted64 d₀.D _ _ _ _ _
 unfold Crop51.Weighted64 Tloss47
 rw[d₀.orders]
 refine ⟨F,Finset.inter_subset_right,?_⟩
 unfold B6401FactorBound.G_val at gap
 norm_num only [show wY=1048575 from rfl] at gap
 unfold H T at bound
 unfold d₀ at ce three
 clear * - bound lm n one three tot ce gap
 omega
theorem selectInitial51 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (pa:Span47.Param47 S 84 f.a)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (wh:g.WF≤5588298) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  ∃A:Finset K,A⊆u.V∧A⊆W∧60000000000≤ A.card∧Set.InjOn u.tag47 A ∧
   (∀n:Projective47.Normal D v.t,Power52 D v.t n.G) ∧
   Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (1361+D.n0+Tloss47 D v.t) ∧
   Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (1361+ℓ+Tloss47 D v.t) ∧
   (∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i)) ∧
   (∀y∈A,IsCoprime (p.r y) D.ResY) ∧
   ∀y∈A,1477700≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
     (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨L,sl,inj,eq,_⟩:=Layer47.select u.tag47 W 0 (fun _=>0)
 simp[Layer47.hits] at eq
 obtain ⟨A,sa,sz,cl⟩:=p.clean hq L _ d.D.ResY_ne_zero
 have ub:=d.D.natDegree_ResY_le
 rw[d.weight] at ub
 norm_num[wY] at ub
 have big:60000000000≤ A.card:=by omega
 have ok:∀y∈A,u.Admit B g y:=fun y hy=>all y (sl (sa hy))
 have inj':Set.InjOn u.tag47 A:=inj.mono (by intro a ha;exact sa ha)
 have six:6≤ A.card:=by omega
 have ls (y:K) (hy:y∈A):
   (u.lost x y).card≤ Motion48.mass g Az y+Tloss47 d.D v.t:=by
  have:=u.lost_sharp x hq ch ok six y hy
  rw[Motion48.mass_eq (P:=P) (Az:=Az) (x.d y (ok y hy).good.mem)] at this
  exact this
 have lm (y:K):Motion48.mass g Az y≤ d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact cp i
  exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
 have data:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=1361+d.D.n0+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have tight:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=1361+ℓ+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lmass y (sl (sa hy));lia)
 have pair:∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
  fun _ _ _ _ ne=>u.pr_cop hq ch ne
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 refine ⟨A,fun _ hy=>(ok _ hy).mem,sa.trans sl,big,inj',fun n=>AbForce48.t_power52 σ n (u.jet50 x hq ch.rt)
  (u.pr_t x hq ch) (x.chart u.z u.hz.mem) (u.nodesReady50 x hq ch.rt pa (u.pr_t x hq ch)),data,tight,pair,cl,?_⟩
 intro y hy
 have hh:=u.clean_fit50 x hq ch ok six y hy
 have e:=(x.d u.z u.hz.mem).orders
 rw[e]
 exact le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (lmass y (sl (sa hy))) _) _)
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
open B6430Wall1R AbForce48 Roof47
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
set_option maxHeartbeats 3800000
def research44 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Twin s,f.C0.derivative=0→
    Ready44 s r t U i limit ℓ →
    Criteria60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit (311300+2*(D.n3:ℤ)-(cost D:ℤ)) →
    limit≤r.natDegree →
    Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    False
theorem activate44 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<72501)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ≤(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF≤5588298) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:Span47.Param47 S 84 f.a)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^3∣t.E*t.C0^2):
  research44 s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.native_exists K
  obtain ⟨dL,NL⟩:=FifthJet.native_exists L
  obtain ⟨Z₀,sub,sw,sz,inj,res50,pr,tight,pair,clean,strong⟩:=u.selectInitial51 x hq ch pa lmass all many wh hu ur hc
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=roofCost60 ct cap t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,A,a,recov,ad,bd,sm⟩:=u.recover60 N NL x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs
   (fun y hy=>u.clean_fit64 x hq ch all (by
     have:=Finset.card_image_le (s:=W) (f:=u.tag47)
     omega) y (sw hy) (lmass _ (sw hy)) (gap52 _ (sw hy)) (by have:=fund.tlo;omega)) ok
  obtain ⟨t₀,sd⟩:=u.survey60 N NL x ltop Z₀ sub inj U limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd sm fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'∧IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[←x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.solve60 NL sd (fun he=>Survey.leadingDiv60 t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 db gate
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 950000
variable {s:KerD45Syzygy D} {t:K[X]}
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
open Twin.Cool.Link.Root Darboux51.Sections51.Move51
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6430StrongFourthGates.Motion48 (Pressure51)
section
open Darboux51.Push (Criteria60 rates60)
open B6407Prefix.Sphere47.Crop51
open Family47.LinearJet.Pencil.Reduced.Equiv
set_option maxHeartbeats 3800000
theorem offerAll60 (unpaid:AbInput47 s) (tp:TInput47 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree≤r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:JetRoof48 D i) (lm:l≤D.n0) (lim:c≤r.natDegree) (elm:ℓ≤D.n0) (elp:ℓ≤l+9)
  (wide:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:research44 s t r U i c ℓ)
  (cap:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
    5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win:((¬Pulse51 D t (6224*l) 0 0 i 0)∧r.natDegree≤36 ∨
   (¬Pulse51 D t (6224*l) 0 0 i 1)∧c=r.natDegree ∨
   (36≤r.natDegree∧¬Pulse51 D t (6224*l+(5*Pole48.Count.factor53 (choose65 D t r.natDegree U.natDegree i)*r.natDegree-4*Pole48.Count.factor53 (choose65 D t r.natDegree U.natDegree i)*c)) 1 (Pole48.Count.charged53 (choose65 D t r.natDegree U.natDegree i) r.natDegree) i 0)))
  (bad:¬Graph47.Ledger.shade49 D r t U i (1361+l+Tloss47 D t) c 510):
  False:=by
 have mu63:=unpaid.mu63
 obtain ⟨f,fc,_,high,short,_,sh41,tail⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=Tloss47_t D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=Family47.LinearJet.Pencil.move_core47 (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+140534000*D.n0+129877100*D.n1+
   249770000*Tloss47 D t+160577000*t.natDegree+176830000*i+81673*(6224*l)≤
   31074078000000+121333500*(D.n3:ℤ)∧r.natDegree≤36) ∨
   (100000000*((D.W_F:ℤ)-5242874)+140534000*D.n0+129877100*D.n1+
   217410000*Tloss47 D t+148449000*t.natDegree+159130000*i+81673*(6224*l)≤
   31074078000000+121333500*(D.n3:ℤ)∧c=r.natDegree) ∨
   (36≤ r.natDegree∧(D.W_F:ℤ)-5242874≤270000∧100000000*((D.W_F:ℤ)-5242874)+140534000*D.n0+129877100*D.n1+
   249770000*Tloss47 D t+160577000*t.natDegree+176830000*i+81673*(6224*l+7500*r.natDegree-6000*c)≤
   31074078000000+121333500*(D.n3:ℤ)+3042058411+453633968*r.natDegree) ∨
   (36≤ r.natDegree∧270000≤(D.W_F:ℤ)-5242874∧2143293380*((D.W_F:ℤ)-5242874)+4146046000*D.n0+2804995900*D.n1+320899538*r.natDegree+36000000*U.natDegree+3572960200*t.natDegree+4570659140*i+5656066000*Tloss47 D t+660000000*(EuclideanDomain.gcd t (D.gj 0)).natDegree≤665953018743951+2546671500*D.n3∧100000000*((D.W_F:ℤ)-5242874)+140534000*D.n0+129877100*D.n1+
   249770000*Tloss47 D t+160577000*t.natDegree+176830000*i+81673*(6224*l+6825*r.natDegree-5460*c)≤
   31074078000000+121333500*(D.n3:ℤ)+3495692379+406093129*r.natDegree) ∨
   (36≤ r.natDegree∧270000≤(D.W_F:ℤ)-5242874∧665953018743951+2546671500*D.n3<2143293380*((D.W_F:ℤ)-5242874)+4146046000*D.n0+2804995900*D.n1+320899538*r.natDegree+36000000*U.natDegree+3572960200*t.natDegree+4570659140*i+5656066000*Tloss47 D t+660000000*(EuclideanDomain.gcd t (D.gj 0)).natDegree∧100000000*((D.W_F:ℤ)-5242874)+140534000*D.n0+129877100*D.n1+
   249770000*Tloss47 D t+160577000*t.natDegree+176830000*i+81673*(6224*l+1750*r.natDegree-1400*c)≤
   31074078000000+121333500*(D.n3:ℤ)+3495692379+91180428*r.natDegree):=by
  unfold Pulse51 Pressure51 at win
  clear * - win lo lim
  unfold choose65 at win
  split_ifs at win <;> norm_num[Pole48.Count.factor53,Pole48.Count.charged53] at win <;> grind (splits:=32) -ring
 have p:=moveCuts60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;exact_mod_cast g)
 have due:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  unfold Gate60
  exact_mod_cast p
 have cash:=quarticCash60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card mu63
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast Tloss47_n D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;exact_mod_cast g)
 have cuts:=blendCuts60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast Tloss47_n D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;exact_mod_cast g)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,reserve,bound,time⟩:=cash
 have fund:Funds44 (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix⟩
 refine extra f fc ⟨elm,du,fund,by exact_mod_cast reserve,by exact_mod_cast bound,by exact_mod_cast time⟩ ?_ lim due
 obtain ⟨j,price⟩:=rates60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
   (EuclideanDomain.gcd t (D.gj 0)).natDegree c (311300+2*(D.n3:ℤ)-(cost D:ℤ)) cuts
 exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast] using price⟩
end
section
theorem aledger49 (unpaid:AbInput47 s) (tp:TInput47 D t)
  (r U:K[X]) (i:ℕ) (du:U.natDegree≤ r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (qual:ℕ→ℕ→Prop) (H:JetRoof48 D i)
  (extra:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+9)→
   Family47.LinearJet.Pencil.Reduced.Equiv.research44 s t r U i limit ℓ)
  (wide:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (cap:12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3≤68768∧Ledger52 D t r.natDegree U.natDegree i r U (fun l c=>c≤r.natDegree∧qual l c) (choose65 D t r.natDegree U.natDegree i):=by
 obtain ⟨ct,rm,sm,few,active⟩:=active60 unpaid tp r U i jG H cap
 refine ⟨ct,rm,sm,few,fun _ _ _ _=>active,?_⟩
 intro l c lm lc win
 obtain ⟨lim,lc⟩:=lc
 let ℓ:=min D.n0 (l+9)
 have elm:ℓ≤D.n0:=min_le_left _ _
 have elp:ℓ≤l+9:=min_le_right _ _
 by_contra bad
 exact offerAll60 unpaid tp r U i l c ℓ du jG H lm lim elm elp wide (extra l c ℓ lc rfl) cap win bad
