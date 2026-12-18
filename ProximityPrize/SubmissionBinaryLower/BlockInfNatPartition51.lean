import ProximityPrize.SubmissionBinaryLower.FourthNatPrune48
import ProximityPrize.SubmissionBinaryLower.InfNatPayment51
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)
open Tangent47 (fit_unit)
section
variable (u:v.Equiv w) (x:Pin f w g P Az)
def Plan51 (u:v.Equiv w) (x:Pin f w g P Az) (lite:Bool) (V:Finset K) (o d β:ℕ) (tax:K→ℕ):Prop:=
 β≤1∧(β=0→p.r₀.derivative=0∧p.r₁.derivative=0) ∧
 (∀y∈V,tax y≤6640*(p.r u.z).natDegree) ∧
 ((o=0∧d=0∧tax=0∧((β=0∧(p.r u.z).natDegree≤36) ∨
  β=1 ∧ ∀y∈V,(gap u y).natDegree=(p.r u.z).natDegree)) ∨
  (o=1∧d=(p.r u.z).natDegree∧36≤ d∧tax=gain u lite∧β=0 ∧
  ∀y∈V,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY))
theorem prepare51 (lite:Bool) (hq:q=1∨q=2) (wh:g.WF≤5561900) {U:Finset K} {B:K→ K[X]}
  (ok:∀y∈U,u.Admit B g y):
  ∃V⊆U,U.card≤ V.card+30000000 ∧ ∃o d β:ℕ,∃tax:K→ℕ,Plan51 u x lite V o d β tax:=by
 by_cases z:(p.r₀*p.r₁).derivative=0
 ·have flat:=split_flat z
  by_cases sm:(p.r u.z).natDegree≤36
  ·exact ⟨U,Finset.Subset.refl U,by omega,0,0,0,0,by decide,fun _=>flat,fun _ _=>Nat.zero_le _,
    .inl ⟨rfl,rfl,rfl,.inl ⟨rfl,sm⟩⟩⟩
  let a:=x.d u.z u.hz.mem
  obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ a.D.ResY_ne_zero
  have ub:=a.D.natDegree_ResY_le
  rw [a.weight] at ub
  norm_num [wY] at ub
  exact ⟨V,sub,by omega,1,_,0,gain u lite,by decide,fun _=>flat,fun y _=>by unfold gain;cases lite <;> norm_num [Pole48.Count.factor53] <;> omega,
   .inr ⟨rfl,rfl,by omega,rfl,rfl,cl⟩⟩
 obtain ⟨V,sub,sz,cl⟩:=p.clean hq U _ z
 have wd:=derivative_size (p:=p)
 exact ⟨V,sub,by omega,0,0,1,0,by decide,by intro h;contradiction,fun _ _=>Nat.zero_le _,
  .inl ⟨rfl,rfl,rfl,.inr ⟨rfl,fun y h=>full_gap u x (ok y (sub h)) (cl y h)⟩⟩⟩
end
section
set_option maxHeartbeats 3200000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite)
include led in
theorem escape51 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5561900)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<65601)
  (ok:∀y∈U,u.Admit B g y)
  (sz:100000000000≤ U.card)
  (p0:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) U P (normalize v.t))
  (ed:p0.E.natDegree=(sites g (normalize v.t)).card)
  (dd:p0.D.natDegree+p0.E.natDegree≤(normalize v.t).natDegree)
  (tight:p.r₀.derivative=0→ p.r₁.derivative=0→ p0.tight=true)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  {o d β:ℕ} {tax:K→ℕ} (plan:Plan51 u x lite V o d β tax) (us:U⊆V)
  (no:∀y∈U,¬Bill u x U₀ ix y):
  FamilyPayment u₀ u₁ q U P Az (3130000000000000000*q):=by
 obtain ⟨y,hy,min⟩:=Finset.exists_min_image U (fun y=>6224*mass g Az y+tax y)
  (Finset.card_pos.mp (by omega))
 obtain ⟨bl,flat,price,plan⟩:=plan
 have a:=price y (us hy)
 have lm:mass g Az y≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨e,_⟩:=same_counts (x.d u.z u.hz.mem) (by rw [←(x.d u.z u.hz.mem).orders];exact x.kcap _ _)
  rw [e]
  exact mass_low Az
 have pass:Pulse51 (x.d u.z u.hz.mem).D v.t (6224*mass g Az y+tax y) o (Pole48.Count.charged53 lite d) ix β:=by
  by_contra ng
  apply no y hy
  refine led.offer _ _ lm (ceil y hy) ?_
  rcases plan with ⟨rfl,rfl,rfl,det⟩|⟨rfl,rfl,ge,rfl,rfl,_⟩
  ·rcases det with ⟨rfl,sm⟩|⟨rfl,fg⟩
   ·exact .inl ⟨by cases lite <;> simpa [Pole48.Count.charged53] using ng,sm⟩
   ·exact .inr (.inl ⟨by cases lite <;> simpa [Pole48.Count.charged53] using ng,fg y (us hy)⟩)
  ·exact .inr (.inr ⟨ge,ng⟩)
 have ck:o≤1∧d≤(p.r u.z).natDegree∧tax y≤6640*d:=by
  rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,_⟩
  ·simp
  ·exact ⟨le_rfl,le_rfl,a⟩
 have bd:6224*mass g Az y+tax y≤6224*(x.d u.z u.hz.mem).D.n0+6640*d:=by omega
 have safe:=led.active _ _ lm (no y hy)
 obtain ⟨C,cB,pass',tl⟩:=safe.reduce pass ck.1 ((Pole48.Count.charged_le53 lite d).trans ck.2.1)
 have ready:Pole48.Infinity51.Ready g.F U (g.WF-1048574) ix β:=by
  rw [idx]
  exact Roof47.ready51 u x hq pa U (fun z hz=>⟨(ok z hz).mem,(ok z hz).safe⟩) β flat
 refine payment51 u x hq win wh led safe (fun z hz=>(ok z hz).good.mem) sz gap52 p0 ed dd o d C
  tax bl (fun z=>tight (flat z).1 (flat z).2) ready pass' (by omega) tl
  (fun z hz=>cB.trans (min z hz)) ?_
 rcases plan with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,ge,rfl,rfl,cl⟩
 ·exact .inl ⟨rfl,rfl,rfl⟩
 exact .inr ⟨rfl,ge,by have:=led.small;omega,route u x lite hq (by omega)
  (flat rfl).1 (flat rfl).2 ok (fun z hz=>cl z (us hz))⟩
end
section
set_option maxHeartbeats 3200000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable {eligible:ℕ→ℕ→Prop} {lite:Bool} (led:Ledger52 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀ eligible lite)
include led in
theorem slice51 (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5561900)
  (ceil:∀y∈U,eligible (mass g Az y) (gap u y).natDegree)
  (gap52:∀z∈U,B6401FactorBound.G_val g.WF g.k (Az z)<65601)
  (ok:∀y∈U,u.Admit B g y)
  (pa:Span47.Param47 S 84 f.a) (idx:ix=Roof47.excess v u.z)
  : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+31000000 ∧
    FamilyPayment u₀ u₁ q E P Az (3130000000000000000*q) ∧ ∀y∈V,Bill u x U₀ ix y:=by
 by_cases large:110000000000≤ U.card
 case neg=>
  exact ⟨U,Finset.Subset.refl U,∅,Finset.empty_subset _,by simp,
   small_payment47 (by rcases hq with rfl|rfl <;> omega),by simp⟩
 obtain ⟨V,sv,av,o,d,β,tax,plan⟩:=prepare51 u x lite hq wh ok
 have td:v.t.natDegree≤2000:=by have:=led.small;omega
 obtain ⟨ys,sy,ay,good⟩:=batch u x hq win (V:=V) (fun y hy=>(ok _ (sv hy)).mem)
  (fun y hy=>(ok _ (sv hy)).st) td (by omega)
 let H:=ys.filter (Bill u x U₀ ix)
 let E:=ys\H
 have es:E⊆ys:=Finset.sdiff_subset
 have hs:H⊆ys:=Finset.filter_subset _ _
 have sub:ys⊆U:=sy.trans sv
 refine ⟨E,es.trans sub,H,?_,?_,?_,fun y hy=>(Finset.mem_filter.mp hy).2⟩
 ·intro y hy
  exact Finset.mem_sdiff.mpr ⟨sub (hs hy),fun m=>(Finset.mem_sdiff.mp m).2 hy⟩
 ·have c:E.card+H.card=ys.card:=Finset.card_sdiff_add_card_eq_card hs
  omega
 by_cases big:100000000000≤ E.card
 case neg=> exact small_payment47 (by rcases hq with rfl|rfl <;> omega)
 obtain ⟨p0,ed,dd,tight⟩:=good E es (by omega)
 refine escape51 u x led hq win wh (fun y h=>ceil y (sub (es h)))
  (fun y h=>gap52 y (sub (es h))) (fun y h=>ok _ (sub (es h))) big p0 ed dd tight pa idx plan (es.trans sy) ?_
 intro y h b
 exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨es h,b⟩)
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
