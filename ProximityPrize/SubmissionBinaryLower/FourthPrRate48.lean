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

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}

theorem g_small48 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V)
    (led:AlphaTerminalLog6430.Ledger48 (x.d u.z u.hz.mem).D v.t
      (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U)
    (low:(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t≤6100)
    (bill:∀y∈W,Motion48.Bill u x U (excess v u.z) y) :
    W.card≤490000000000000000 := by
  let d:=x.d u.z u.hz.mem
  have room:=led.room
  have fee:=Tloss47_n d.D v.t
  have ls (y:K) (hy:y∈W) :
      (u.lost x y).card≤ Motion48.mass g Az y+Tloss47 d.D v.t := by
    have :=u.lost_sharp x hq ch all sz y hy
    rw [Motion48.mass_eq (P:=P) (Az:=Az) (x.d y (all y hy).good.mem)] at this
    exact this
  have lm (y:K) : Motion48.mass g Az y ≤ d.D.n0 := by
    have cp:=x.kcap u.z u.hz.mem
    have cap:∀i,g.k i≤3:=fun i=>by rw [←d.orders];exact cp i
    exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
  have data:=u.pr_data x hq ch all sz inj hu ur hc (loss:=160+d.D.n0+Tloss47 d.D v.t)
    (fun y hy=>by have:=ls y hy;have:=lm y;lia)
  have pair:∀i∈W,∀l∈W,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
    fun _ _ _ _ ne=>u.pr_cop hq ch ne
  obtain ⟨ha,hb⟩:=u.pr_ha x ch
  change d.D.n0+Tloss47 d.D v.t≤6100 at low
  refine le_trans (shade_count49 (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
    data (u.pr_t x hq ch) pair (by lia) (by unfold d at *;lia) ha hb 510 489000000000000000
    (by decide) (.inr (.inl (.inr (.inl ⟨rfl,le_refl _⟩)))) ?_) (by decide)
  intro y hy
  refine ⟨160+Motion48.mass g Az y+Tloss47 d.D v.t,bill y hy,?_⟩
  have h:=u.many x y (all y hy).mem
  unfold denom at h
  have :=ls y hy
  lia

end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
