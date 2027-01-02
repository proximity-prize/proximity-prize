import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO
namespace uez
def uro(D:kA)(e:ℕ):Prop:=
 (Mi D 1).natDegree+2*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY<=2*D.W_F+1 /\
 (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=2*D.W_F+1
lemma egS(u:v.Equiv w)(j:Pin f w g P Az)(B:q=1\/q=2)
  (C:TD.ueG S 84 f.a)
  {z:K}(hz:z∈S)(h0:z=u.z\/z∈u.V)(h:safe v g z){e:ℕ}(l:SK v z=e)
  (data:uj3 (j.d z hz).D e):
  uro (j.d z hz).D e:=by
 let D:kA:=(j.d z hz).D
 have t:=data.1
 have A:=data.2.1
 have a:(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=D.W_F+1:=by
  have d:=min_le_left (D.W_F-((D.gj 2).natDegree+4*e+5242874))
   (2097152+D.W_F-((D.gj 1).natDegree+2*e+2+5242874))
  change (D.gj 2).natDegree+4*e+5242874<=D.W_F at t
  clear*-t
  unfold uhK wY
  omega
 have b:(D.gj 1).natDegree+2*(wY+e)+wY+uhK D e<=D.W_F+1:=by
  change (D.gj 1).natDegree+2*e+2+5242874<=2097152+D.W_F at A
  clear*-A
  unfold uhK wY
  omega
 have c:(D.gj 0).natDegree+0+wY+0<=D.W_F+1:=by simpa using (u07 data 0).1
 by_cases zero:e=0
 ·have s:=(uvy D 1)
  have x:=(uvy D 2)
  change uro D e
  unfold uro
  simp only[Fin.val_one,Fin.val_two] at s x
  clear*-a s x zero
  omega
 have good:p.Tt z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have o:v.V≠0:=by
  intro n
  unfold SK at l
  rw[n,natDegree_zero] at l
  omega
 have m:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold SK at l
  omega
 obtain⟨U,sz,rd,sm⟩:=fvy u j B C h0 good
 obtain⟨p0,p1,p2⟩:=eLC U sz _ _ _ _ _ _ _ _ _ _ sm
 have k:4*(wY+e)<=g.WF:=by
  have:=h.1
  have y:=(j.d z hz).D.hWF_lo
  rw[(j.d z hz).weight] at y
  clear*-y this l
  simp only[wY] at *
  omega
 obtain⟨co,bo,ao⟩:=fuT _ _ _ _ _ _ _ _ _ _ tn rfl rd o m k p0 p1 p2
 obtain⟨q0,q1,q2⟩:=f9n U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<=g.WF:=by
  rw[j.m0 z hz,<-(j.d z hz).weight]
  simpa using uvy D 0
 obtain⟨c1,b1,a1⟩:=hAN _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd o (by simpa only[add_assoc] using m) k m0 q0 q1 q2
 rw[<-(j.d z hz).weight] at co bo ao c1 b1 a1 k
 rw[j.c z hz] at co c1
 rw[j.b z hz] at bo b1
 rw[j.a z hz] at ao a1
 rw[j.m1 z hz] at c1
 rw[j.m2 z hz] at b1
 constructor
 ·simpa only[zero_add,add_zero] using hAO T (p.r₁*v.t) v.V (Mi D 1) (D.gj 2) (D.gj 0) D.W_F wY e T.natDegree 0 0
   tn rfl rd o m D.GV (by clear*-a;omega) c (by change 4*(wY+e)<=D.W_F at k;clear*-k;omega)
   (by simpa only[add_zero] using co) ao a1 (by simpa only[add_zero] using c1)
 have last:=hAO T (p.r₁*v.t) v.V (Mi D 2) (D.gj 2) (D.gj 1) D.W_F wY e T.natDegree (2*(wY+e)) (uhK D e) tn rfl rd o m D.GV a b
   (by change 4*(wY+e)<=D.W_F at k;clear*-k;omega) bo ao a1 b1
 change (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=2*D.W_F+1
 clear*-last
 omega
