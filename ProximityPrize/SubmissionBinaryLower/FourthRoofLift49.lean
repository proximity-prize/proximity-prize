import ProximityPrize.SubmissionBinaryLower.FourthRoofMirror49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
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

def Mirror49 (D:KerD45Data) (e:ℕ) : Prop :=
  (Mi D 1).natDegree+2*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY≤2*D.W_F+1 ∧
  (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+HeightSlack47 D e≤2*D.W_F+1

theorem mirror_lift49 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
    (pa:Span47.Param47 S 84 f.a)
    {z:K} (hz:z∈S) (h0:z=u.z ∨ z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e)
    (data:JetRoof48 (pin.d z hz).D e) :
    Mirror49 (pin.d z hz).D e:=by
  let D:KerD45Data:=(pin.d z hz).D
  have t:=data.1
  have t1:=data.2.1
  have a:(D.gj 2).natDegree+4*(wY+e)+wY+HeightSlack47 D e≤ D.W_F+1:=by
    have d:=min_le_left (D.W_F-((D.gj 2).natDegree+4*e+5242874))
      (2097152+D.W_F-((D.gj 1).natDegree+2*e+2+5242874))
    change (D.gj 2).natDegree+4*e+5242874≤ D.W_F at t
    clear * - t
    unfold HeightSlack47 wY
    omega
  have b:(D.gj 1).natDegree+2*(wY+e)+wY+HeightSlack47 D e≤ D.W_F+1:=by
    change (D.gj 1).natDegree+2*e+2+5242874≤2097152+D.W_F at t1
    clear * - t1
    unfold HeightSlack47 wY
    omega
  have c:(D.gj 0).natDegree+0+wY+0≤ D.W_F+1:=by simpa using (roofheight48 data 0).1
  by_cases zero:e=0
  · have j1:=(mf_cap48 D 1)
    have j2:=(mf_cap48 D 2)
    change Mirror49 D e
    unfold Mirror49
    simp only [Fin.val_one,Fin.val_two] at j1 j2
    clear * - a j1 j2 zero
    omega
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
    clear * - lo this de
    simp only [wY] at *
    omega
  obtain ⟨co,bo,ao⟩:=power49 _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd wide p0 p1 p2
  obtain ⟨q0,q1,q2⟩:=even49 U sz _ _ _ _ _ _ _ _ _ _ sm
  have m0:(w.M0 z).natDegree≤ g.WF:=by
    rw [pin.m0 z hz,←(pin.d z hz).weight]
    simpa using mf_cap48 D 0
  obtain ⟨c1,b1,a1⟩:=mirror49 _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd vn (by simpa only [add_assoc] using vd) wide m0 q0 q1 q2
  rw [←(pin.d z hz).weight] at co bo ao c1 b1 a1 wide
  rw [pin.c z hz] at co c1
  rw [pin.b z hz] at bo b1
  rw [pin.a z hz] at ao a1
  rw [pin.m1 z hz] at c1
  rw [pin.m2 z hz] at b1
  constructor
  · simpa only [zero_add,add_zero] using mirror_grade49 T (p.r₁*v.t) v.V (Mi D 1) (D.gj 2) (D.gj 0) D.W_F wY e T.natDegree 0 0
      tn rfl rd vn vd D.g2_ne_zero (by clear * - a; omega) c (by change 4*(wY+e)≤ D.W_F at wide;clear * - wide;omega)
      (by simpa only [add_zero] using co) ao a1 (by simpa only [add_zero] using c1)
  have last:=mirror_grade49 T (p.r₁*v.t) v.V (Mi D 2) (D.gj 2) (D.gj 1) D.W_F wY e T.natDegree (2*(wY+e)) (HeightSlack47 D e) tn rfl rd vn vd D.g2_ne_zero a b
      (by change 4*(wY+e)≤ D.W_F at wide;clear * - wide;omega) bo ao a1 b1
  change (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+HeightSlack47 D e≤2*D.W_F+1
  clear * - last
  omega
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
