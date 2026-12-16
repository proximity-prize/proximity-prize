import ProximityPrize.SubmissionBinaryLower.FourthRoofEnough48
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
set_option maxHeartbeats 3500000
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
namespace LinearJet.Pencil.Reduced
namespace Roof47

theorem mf_cap48 (D:KerD45Data) (i:Fin 3) : (Mi D i).natDegree+2*i.val*wY≤ D.W_F := by
   rw [Mi,natDegree_comp_X_sq]
   have b:=D.two_mul_natDegree_Pj_le i
   have w:=D.hWF_lo
   have g:=i.isLt
   simp only [wY] at *
   lia

theorem form48 {z:K} (hz:z∈S) (P Q:K[X]) :
    j.h z*Q*P*p.form z P Q=Q*P*(f.a z*P^4+(f.H*f.b z)*P^2*Q^2+f.c z*Q^4) := by
  rw [j.ea _ hz,p.br _ hz,j.ec _ hz]
  unfold LinearJet.Pencil.form LinearJet.Pz
  ring

theorem mlinear48 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
    {z y:K} (h0:z=u.z ∨ z∈u.V) (hy:y∈u.V) (zy:z≠y)
    (hz:p.Good z) (rr:(p.r z).natDegree=(p.r y).natDegree)
    (hv:v.V≠0) (hh:(j.h z).natDegree≤(j.h y).natDegree)
    (h: safe v g z) {e:ℕ} (de:excess v z=e) (he:0< e) :
    ((p.r y*v.t)^2*w.M1 z+(v.u z y)^2*w.M2 z).natDegree+2*wY+e≤
      g.WF+2*((p.r z).natDegree+v.t.natDegree) := by
  have cap₀(x:K)(hx:x∈S):(w.M0 x).natDegree≤ g.WF:=by
    have d:=mf_cap48 (pin.d x hx).D 0
    rw [pin.m0 x hx]
    simpa only [Fin.val_zero,mul_zero,zero_mul,add_zero,(pin.d x hx).weight] using d
  have qn:=mul_ne_zero (u.good y hy).rn v.tn
  have qd:(p.r y*v.t).natDegree=(p.r z).natDegree+v.t.natDegree:=by
    rw [natDegree_mul (u.good y hy).rn v.tn,rr]
  obtain ⟨pn,d⟩:=ugap_degree48 hq hv zy
  have pd:(v.u z y).natDegree=(p.r z).natDegree+v.t.natDegree+wY+e:=by
    unfold excess at de
    lia
  have cm:=crossing_cap48 u h0 hy hz rr hh g.WF (cap₀ y (u.good y hy).mem)
  unfold LinearJet.Pencil.con at cm
  rw [form48 hz.mem,←rr] at cm
  obtain ⟨ad,bd⟩:=h
  have cd:=(degABC (pin.d z hz.mem).D).2.2
  have wf:=(pin.d z hz.mem).D.hWF_lo
  rw [←pin.c,cost,(pin.d z hz.mem).weight] at cd
  rw [(pin.d z hz.mem).weight] at wf
  refine contact48 pn qn pd qd (cap₀ z hz.mem) (A:=f.a z) (B:=f.H*f.b z) (C:=f.c z) ?_ ?_ ?_ cm
  all_goals simp only [wY] at *;lia


end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
