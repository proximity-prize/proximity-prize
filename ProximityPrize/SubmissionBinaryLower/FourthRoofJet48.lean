import ProximityPrize.SubmissionBinaryLower.FourthRoofSamples49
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

theorem energy48 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
    (pa:Span47.Param47 S 84 f.a)
    {z:K} (h0:z=u.z ∨ z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e) :
    (w.M1 z).natDegree+2*wY+e≤ g.WF ∧ (w.M2 z).natDegree+4*wY+3*e≤ g.WF := by
  have hz:p.Good z:= h0.elim (fun h => h.symm ▸ u.hz) (u.good z)
  by_cases he:e=0
  · have one:=mf_cap48 (pin.d _ hz.mem).D 1
    have two:=mf_cap48 (pin.d _ hz.mem).D 2
    rw [←pin.m1,(pin.d _ hz.mem).weight] at one
    rw [←pin.m2,(pin.d _ hz.mem).weight] at two
    simp only [he,mul_zero,add_zero]
    exact ⟨one,two⟩
  have hv:v.V≠0:=by
    intro k
    simp [excess,k] at de
    omega
  have rs:(p.r z).natDegree=(p.r u.z).natDegree:= by
    rcases h0 with e|e
    · rw [e]
    exact (u.same _ e).symm
  have re (x:K)(hx:x∈u.V):(p.r z).natDegree=(p.r x).natDegree:=rs.trans (u.same _ hx)
  obtain ⟨x,hx,y,hy,zx,zy,xy,ax,ay⟩:=enough48 u pa hz.mem
  let d:=(p.r z).natDegree+v.t.natDegree
  have cap(t:K)(ht:t∈u.V):(p.r t*v.t).natDegree=d:=by
    rw [natDegree_mul (u.good t ht).rn v.tn,←re _ ht]
  have ud (x y:K)(n:x≠y):(v.u x y).natDegree=d+wY+e:=by
    rw [(ugap_degree48 hq hv n).2]
    unfold excess at de
    unfold d
    lia
  have a:=mlinear48 u pin hq h0 hx zx hz (re _ hx) hv ax h de (by omega)
  have b:=mlinear48 u pin hq h0 hy zy hz (re _ hy) hv ay h de (by omega)
  have dc:v.u z x*(p.r y*v.t)+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x:=by
    rw [mul_comm (v.u z x),triangle48]
  have hn:=mul_ne_zero hz.rn v.tn
  have vn:=(ugap_degree48 hq hv xy.symm).1
  have dd:(p.r z*v.t*v.u y x).natDegree=2*d+wY+e:=by
    rw [natDegree_mul hn vn,natDegree_mul hz.rn v.tn,ud _ _ xy.symm]
    unfold d
    lia
  have lo:4*(wY+e)≤ g.WF:=by
    have :=h.1
    simp only [wY] at *
    lia
  exact solve48 lo (ud _ _ zx) (cap _ hx) (ud _ _ zy) (cap _ hy)
    (dc.symm ▸ mul_ne_zero hn vn) (by rw [dc];exact dd) a b


def Axis49 (D:KerD45Data) (e:ℕ) : Prop :=
  e=0 ∨ ∃U:K[X],U≠0 ∧ ∀i:Fin 3,
    (U*D.gj i).derivative.natDegree+(wY+e)+2*i.val*(wY+e)≤ D.W_F+U.natDegree

theorem axis49 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
    (pa:Span47.Param47 S 84 f.a)
    {z:K} (hz:z∈S) (h0:z=u.z ∨ z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e) :
    Axis49 (pin.d z hz).D e:=by
  by_cases zero:e=0
  · exact Or.inl zero
  have good:p.Good z:= h0.elim (fun h => h.symm ▸ u.hz) (u.good z)
  let T:=p.r z*v.t
  have tn:T≠0:=mul_ne_zero good.rn v.tn
  have vn:v.V≠0:=by
    intro n
    unfold excess at de
    rw [n,natDegree_zero] at de
    omega
  have vd:v.V.natDegree=T.natDegree+wY+e:=by
    unfold T
    rw [natDegree_mul good.rn v.tn]
    unfold excess at de
    omega
  obtain ⟨U,sz,rd,sm⟩:=samples49 u pin hq pa h0 good
  obtain ⟨p0,p1,p2⟩:=odd49 U sz _ _ _ _ _ _ _ _ _ _ sm
  have wide:4*(wY+e)≤ g.WF:=by
    have :=h.1
    have lo:=(pin.d z hz).D.hWF_lo
    rw [(pin.d z hz).weight] at lo
    simp only [wY] at *
    omega
  obtain ⟨c,b,a⟩:=power49 _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd wide p0 p1 p2
  right
  refine ⟨T*v.V,mul_ne_zero tn vn,?_⟩
  intro i
  rw [natDegree_mul tn vn,(pin.d z hz).weight]
  rw [pin.a z hz] at a
  rw [pin.b z hz] at b
  rw [pin.c z hz] at c
  fin_cases i
  · change (T*v.V*(pin.d z hz).D.gj 0).derivative.natDegree+(wY+e)+0*(wY+e)≤_
    omega
  · change (T*v.V*(pin.d z hz).D.gj 1).derivative.natDegree+(wY+e)+2*(wY+e)≤_
    omega
  · change (T*v.V*(pin.d z hz).D.gj 2).derivative.natDegree+(wY+e)+4*(wY+e)≤_
    omega

def JetRoof48 (D:KerD45Data) (e:ℕ) : Prop :=
  (D.gj 2).natDegree+4*e+5242874 ≤ D.W_F ∧
  (D.gj 1).natDegree+2*e+2+5242874≤2097152+D.W_F ∧
  (Mi D 1).natDegree+2*wY+e≤ D.W_F ∧ (Mi D 2).natDegree+4*wY+3*e≤ D.W_F ∧ Axis49 D e

theorem roof48 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
    (pa:Span47.Param47 S 84 f.a)
    {z:K} (hz:z∈S) (h0:z=u.z ∨ z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e) :
    JetRoof48 (pin.d z hz).D e := by
  have t:=energy48 u pin hq pa h0 h de
  have wf:=(pin.d z hz).D.hWF_lo
  rw [(pin.d z hz).weight] at wf
  unfold JetRoof48
  refine ⟨?_,?_,?_,?_,axis49 u pin hq pa hz h0 h de⟩
  all_goals simp only [←pin.a,←pin.b,←pin.m1,←pin.m2,(pin.d z hz).weight]
  all_goals obtain ⟨a,b⟩:=h; simp only [wY] at *; lia


end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
