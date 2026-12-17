import ProximityPrize.SubmissionBinaryLower.GapSelect51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeReady50
import ProximityPrize.SubmissionBinaryLower.FourthPrOp48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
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

private theorem point50 {D:K[X]} (h:IsCoprime D Ndom) (i:I):
    D.eval (BinaryIRSProfile.domain i)≠0:=by
  intro e
  obtain ⟨a,b,c⟩:=h
  have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
  simp only [eval_add,eval_mul,e,locator_root,mul_zero,add_zero,eval_one,zero_ne_one] at t

theorem clean_fit50 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (y:K) (hy:y∈W):
    1478821≤((fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)\
        (Finset.univ.filter fun i=>g.k i=0)).card+
      Motion48.mass g Az y+Tloss47 (x.d u.z u.hz.mem).D v.t:=by
  let d:=x.d y (all y hy).good.mem
  let A:=Finset.univ.filter fun i=>g.k i=0
  let H:=(Az y).filter fun i:I=>g.k i=0
  let T:=Finset.univ.filter fun i:I=>g.k i=1∧v.t.eval (BinaryIRSProfile.domain i)=0
  have n:1478821≤ d.D.Az.card:=by have:=d.D.hAz_card;unfold B6407HybridP64.A at this;omega
  have h:d.D.Az⊆(fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t\A)∪(H∪T):=by
    intro i hi
    have sub:W⊆u.V:=fun z h=>(all z h).mem
    by_cases zero:g.k i=0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨d.fitSet ▸ hi,zero⟩))
    by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
    · have low:¬2≤ g.k i:=fun hi=>u.tclear47 x hq i hi ch.rt t
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,t⟩))
    have yn (z:K) (h:z∈W):(u.denom z).eval (BinaryIRSProfile.domain i)≠0:=by
      rw [denom,eval_mul];exact mul_ne_zero (point50 (all z h).sn i) t
    have zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0:=by
      rw [denom,eval_mul];exact mul_ne_zero (point50 ch.rn i) t
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,?_⟩,by simp [A,zero]⟩)
    have a:=u.rigid x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y
    unfold aligned at a
    rw [numer,x.msg y (all y hy).good.mem,eval_add,eval_mul,d.D.hagree i hi,
      d.received,(x.d u.z u.hz.mem).received]
    change (u.denom u.z).eval _*(_+_)+_=_
    linear_combination a+(u.denom u.z).eval (BinaryIRSProfile.domain i)*
      (u₀ i+y^q*u₁ i)*CharTwo.two_eq_zero (R:=K) -
      (u.denom y).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)*CharTwo.two_eq_zero (R:=K)

  unfold Tloss47
  rw [(x.d u.z u.hz.mem).orders,Nat.add_assoc]
  exact n.trans ((Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le H T) _)))

theorem g_small48 (boost:Bool) (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V)
    (room:(p.r u.z).natDegree+v.t.natDegree+excess v u.z≤2490)
    (low:(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t≤4000)
    (bill:∀y∈W,if boost then Motion48.boostBill51 u x U (excess v u.z) y else Motion48.Bill u x U (excess v u.z) y):
    W.card≤490000000000000000:=by
  let d:=x.d u.z u.hz.mem
  have fee:=Tloss47_n d.D v.t
  have ls (y:K) (hy:y∈W):
      (u.lost x y).card≤ Motion48.mass g Az y+Tloss47 d.D v.t:=by
    have:=u.lost_sharp x hq ch all sz y hy
    rw [Motion48.mass_eq (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at this
    exact this
  have lm (y:K):Motion48.mass g Az y≤ d.D.n0:=by
    have cp:=x.kcap u.z u.hz.mem
    have cap:∀i,g.k i≤3:=fun i=>by rw [←d.orders];exact cp i
    exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
  have data:=u.pr_data x hq ch all sz inj hu ur hc (loss:=320+d.D.n0+Tloss47 d.D v.t)
    (fun y hy=>by have:=ls y hy;have:=lm y;lia)
  have pair:∀i∈W,∀l∈W,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
    fun _ _ _ _ ne=>u.pr_cop hq ch ne
  obtain ⟨ha,hb⟩:=u.pr_ha x ch
  change d.D.n0+Tloss47 d.D v.t≤4000 at low
  obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
  have tjet50:=u.jet50 x hq ch.rt
  refine le_trans (shade_count51 boost (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
    data (u.pr_t x hq ch) (fun n=>AbForce48.t_resultant50 σ n tjet50) pair (by lia) (by unfold d at *;lia) ha hb 516 489000000000000000
    (by decide) (.inr (.inr ⟨(Graph47.Ledger.bad_cap (x.area u.z u.hz.mem)).trans (by decide),
      .inl ⟨rfl,le_refl _⟩⟩)) (Finset.univ.filter fun i=>g.k i=0)
    (by unfold KerD45Data.n0;rw [(x.d u.z u.hz.mem).orders])
    (fun i hi=>by rw [(x.d u.z u.hz.mem).orders];exact (Finset.mem_filter.mp hi).2) ?_) (by decide)
  intro y hy
  refine ⟨320+Motion48.mass g Az y+Tloss47 d.D v.t,?_,by have:=lm y;lia,?_⟩
  · have b:=bill y hy
    cases boost
    · exact Motion48.ordinary51 b
    · rw [←d.orders,Graph47.Ledger.hitOne51_eq _ _ _ _ _ _ (fun _ hi=>(Finset.mem_filter.mp hi).2)]
      exact b
  have h:=u.clean_fit50 x hq ch all sz y hy
  unfold denom at h
  have:=ls y hy
  lia

end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
