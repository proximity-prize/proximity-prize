import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
import ProximityPrize.SubmissionBinaryLower.FourthABBill48
import ProximityPrize.SubmissionBinaryLower.FourthABMove48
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
theorem ab_small48 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (side:AbSide47 x p B) (pa:Span47.Param47 S 84 f.a) : W.card≤280000000000000000 := by
  obtain ⟨U,V,hu,ur,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have a:=all y hy
  obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
  obtain ⟨s',_,bt⟩:=side.2 y a.good
  have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have b':Agree w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have cop:IsCoprime (p.r u.z) (delta s'*p.r y*v.t) := by
    rw [←bt]
    exact (a.rb.mul_right a.sr.symm).mul_right ch.rt

  have tp:=u.pr_t x hq ch
  let d:=x.d u.z u.hz.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have cp:=u.hz.cop
  rw [x.high u.z u.hz.mem] at cp
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
  obtain ⟨sm,sp,fee⟩:=AbForce48.evaluate t tp (p.r u.z).natDegree U.natDegree (excess v u.z) (by
    obtain ⟨f,fc,_⟩:=t
    exact AbForce48.limit f fc tp u.hz.rn un ur ch.rt cp
      (u.op_special48 b a.mem b' f (x.high u.z u.hz.mem) cop hu ur) H)
  have ls (z:K) (hz:z∈W) :
      80+(u.lost x z).card≤80+d.D.n0+Tloss47 d.D v.t := by
    have :=u.lost_sharp x hq ch all sz z hz
    rw [Motion48.mass_eq (P:=P) (Az:=Az) (x.d z (all z hz).good.mem)] at this
    have cap:∀i,g.k i≤3:=by rw [←d.orders];exact x.kcap _ _
    have lm:=(Motion48.mass_low (g:=g) (y:=z) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
    change _≤ Motion48.mass g Az z+Tloss47 d.D v.t at this
    omega
  have data:=u.pr_data x hq ch all sz inj hu ur hc ls
  have pair:∀i∈W,∀l∈W,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
    fun _ _ _ _ ne=>u.pr_cop hq ch ne
  obtain ⟨ha,hb⟩:=u.pr_ha x ch
  refine le_trans (color_count48 (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
    data tp pair sm sp ha hb 501 274000000000000000 (by decide)
    (.inr (.inl (.inr (.inr (.inl ⟨rfl,le_refl _⟩))))) ?_) (by decide)
  intro z hz
  exact ⟨_,fee _,data.many z hz⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
