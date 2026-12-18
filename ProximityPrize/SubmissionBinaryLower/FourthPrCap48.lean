import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEnable51
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
set_option Elab.async false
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
/-- Common witnesses for mass and cancellation. The nine units of
  tolerance allow a ten-wide partition, keeping all large fibers. -/
def cohort53 {α β:Type} [DecidableEq β] (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (l c:ℕ):Prop:=
  ∃cohortSet⊆W,90000010000<(cohortSet.image tag).card ∧ (∀y∈cohortSet,c≤gap y) ∧ (∀y∈cohortSet,mass y≤l+9)
theorem ab_ledger49 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card)
  (wh:g.WF≤5561900)
  (side:AbSide47 x p B) (pa:Span47.Param47 S 84 f.a)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3≤24350∧D.n0+Tloss47 D v.t≤5000 ∧
  AlphaTerminalLog6430.Ledger52 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U
   (fun l c=>c≤(p.r u.z).natDegree∧cohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (Motion48.mass g Az) l c) true:=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨s',_,bt⟩:=side.2 y a.good
 have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have b':Agree w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have cop:IsCoprime (p.r u.z) (delta s'*p.r y*v.t):=by
  rw [←bt]
  exact (a.rb.mul_right a.sr.symm).mul_right ch.rt
 have tp:=u.pr_t x hq ch
 let d:=x.d u.z u.hz.mem
 have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have cp:=u.hz.cop
 rw [x.high u.z u.hz.mem] at cp
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
 obtain ⟨_,rfl,_,jG,_⟩:=AbForce48.g_factor50 tp (x.chart u.z u.hz.mem)
 have du:=natDegree_le_of_dvd (u.u_dvd50 x ch a hu ur) u.hz.rn
 have dsp (f:Twin s):p.r u.z^12*U^3∣f.E*f.C0^2:=
  u.op_special48 b a.mem b' f (x.high u.z u.hz.mem) cop hu ur
 let qual:=cohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (Motion48.mass g Az)
 have extra (l limit ℓ:ℕ) (hc53:qual l limit) (le:ℓ=min d.D.n0 (l+9)):
   research44 s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  obtain ⟨cohortSet,sub,many,cut,mass⟩:=hc53
  have cap:∀i,g.k i≤3:=fun i=>by rw [←d.orders];exact x.kcap u.z u.hz.mem i
  have lm (y:K) (hy:y∈cohortSet):Motion48.mass g Az y≤ℓ:=by
    rw [le]
    exact le_min ((Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge) (mass y hy)
  exact u.activate44 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit cut wh hu ur hc pa s tp un du cp dsp
 obtain ⟨sm,led⟩:=AbForce48.aledger49 t tp (p.r u.z) U (excess v u.z) du jG qual H extra (by
  obtain ⟨f,fc,_⟩:=t
  exact AbForce48.nodeLimit51 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain ⟨f,fc,_⟩:=t
  exact AbForce48.nodeLimit50 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir)
 have jsmall:=Tloss47_t (x.d u.z u.hz.mem).D tp.tn
 have rsmall:=led.few
 exact ⟨sm,by omega,led⟩
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
