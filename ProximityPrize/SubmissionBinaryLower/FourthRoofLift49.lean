import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced
namespace uez
def uro (D:Mt) (e:ℕ):Prop:=
 (Mi D 1).natDegree+2*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY<=2*D.Mg+1/\
 (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=2*D.Mg+1
theorem ICi (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  {z:K} (hz:z∈S) (h0:z=u.z\/z∈u.V) (h:safe v g z) {e:ℕ} (de:AKg v z=e)
  (data:uj3 (pin.d z hz).D e):
  uro (pin.d z hz).D e:=by
 let D:Mt:=(pin.d z hz).D
 have t:=data.1
 have t1:=data.2.1
 have a:(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=D.Mg+1:=by
  have d:=min_le_left (D.Mg-((D.gj 2).natDegree+4*e+5242874))
   (2097152+D.Mg-((D.gj 1).natDegree+2*e+2+5242874))
  change (D.gj 2).natDegree+4*e+5242874<=D.Mg at t
  clear * - t
  unfold uhK wY
  omega
 have b:(D.gj 1).natDegree+2*(wY+e)+wY+uhK D e<=D.Mg+1:=by
  change (D.gj 1).natDegree+2*e+2+5242874<=2097152+D.Mg at t1
  clear * - t1
  unfold uhK wY
  omega
 have c:(D.gj 0).natDegree+0+wY+0<=D.Mg+1:=by simpa using (u07 data 0).1
 by_cases zero:e=0
 .have j1:=(uvy D 1)
  have j2:=(uvy D 2)
  change uro D e
  unfold uro
  simp only[Fin.val_one,Fin.val_two] at j1 j2
  clear * - a j1 j2 zero
  omega
 have good:p.AJK z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have vn:v.V≠0:=by
  intro n
  unfold AKg at de
  rw[n,natDegree_zero] at de
  omega
 have vd:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold AKg at de
  omega
 obtain ⟨U,sz,rd,sm⟩:=JrW u pin hq pa h0 good
 obtain ⟨p0,p1,p2⟩:=IvX U sz _ _ _ _ _ _ _ _ _ _ sm
 have Yw:4*(wY+e)<=g.WF:=by
  have:=h.1
  have lo:=(pin.d z hz).D.ARc
  rw[(pin.d z hz).weight] at lo
  clear * - lo this de
  simp only[wY] at*
  omega
 obtain ⟨co,bo,ao⟩:=Jqr _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd Yw p0 p1 p2
 obtain ⟨q0,q1,q2⟩:=LWk U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<=g.WF:=by
  rw[pin.m0 z hz,<-(pin.d z hz).weight]
  simpa using uvy D 0
 obtain ⟨c1,b1,a1⟩:=Mq9 _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd vn (by simpa only [add_assoc] using vd) Yw m0 q0 q1 q2
 rw[<-(pin.d z hz).weight] at co bo ao c1 b1 a1 Yw
 rw[pin.c z hz] at co c1
 rw[pin.b z hz] at bo b1
 rw[pin.a z hz] at ao a1
 rw[pin.m1 z hz] at c1
 rw[pin.m2 z hz] at b1
 constructor
 .simpa only [zero_add,add_zero] using MrA T (p.AIo*v.t) v.V (Mi D 1) (D.gj 2) (D.gj 0) D.Mg wY e T.natDegree 0 0
   tn rfl rd vn vd D.ucc (by clear * - a;omega) c (by change 4*(wY+e)<= D.Mg at Yw;clear * - Yw;omega)
   (by simpa only [add_zero] using co) ao a1 (by simpa only [add_zero] using c1)
 have last:=MrA T (p.AIo*v.t) v.V (Mi D 2) (D.gj 2) (D.gj 1) D.Mg wY e T.natDegree (2*(wY+e)) (uhK D e) tn rfl rd vn vd D.ucc a b
   (by change 4*(wY+e)<= D.Mg at Yw;clear * - Yw;omega) bo ao a1 b1
 change (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=2*D.Mg+1
 clear * - last
 omega
