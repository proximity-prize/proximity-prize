import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
import Mathlib.Algebra.Squarefree.Basic
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSceneLoad51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
open ProximityPrize.SubmissionBinaryLower.ucH
namespace Yx.AUq.ATM.AeS
noncomputable section
section
open Wz.udK Wz.udK.AXl
end
section
open Wz.udK
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F)
end
end
end Yx.AUq.ATM.AeS
end
namespace Yx.AUq.ATM.AeS
noncomputable section
open Wz.udK.AXl
variable {S:Ra D} {f:Yx S} {k:AUq f}
end
end Yx.AUq.ATM.AeS
section
open ProximityPrize.SubmissionBinaryLower.ucH
namespace Yx.AUq.ATM.AeS
noncomputable section
section
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
end
section
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
end
section
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
end
end
end Yx.AUq.ATM.AeS
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 500000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ProximityPrize.SubmissionBinaryLower.ucH
namespace Yx.AUq.ATM.AeS
noncomputable section
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
end
end Yx.AUq.ATM.AeS
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
namespace Yx.AUq.ATM.AeS
noncomputable section
section
open Wz.udK.AXl
set_option maxHeartbeats 640000
variable {s:Ra D} {f:Yx s} {k:AUq f} {v:ATM k}
end
section
open ProximityPrize.SubmissionBinaryLower.ucH (EYu Raw)
open Wz (Mi)
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
structure TGg (f:Yx S) (w4 w3 w2 w1 w0 M:K[X]):Prop where
 d4:w4.natDegree<=cost D
 d3:w3.natDegree<=1048575+cost D
 d2:w2.natDegree<=2097150+cost D
 d1:w1.natDegree<=3145725+cost D
 d0:w0.natDegree<=4194300+cost D
 mn:M∣LY
 mb:M∣D.gj 1
 md:IsCoprime M (delta S)
 BmN:M∣delta S*w2+S.R*w3
 many:2079302<=M.natDegree+(loc (low D)).natDegree+
   (loc (off S)).natDegree+(AYU D).card
set_option maxHeartbeats 260000 in
theorem u7q (D:Mt):
  D.f1=ucH.Uu (D.gj 2) (D.gj 1) (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[ucH.Uu]
 ring
set_option maxHeartbeats 260000 in
theorem Jpc (D:Mt):
  D.f0=ABp D.f1*X+ucH.Uu (Mi D 2) (Mi D 1) (Mi D 0):=by
 rw[u7q,ucH.GTC,D.uwq,Fin.sum_univ_three]
 norm_num[ucH.Uu,Mi,ulj]
 ring
set_option maxHeartbeats 260000 in
theorem Mrw (D:Mt):D.f0.derivative=ABp D.f1:=by
 rw[Jpc,map_add,derivative_mul,ucH.Jq2,derivative_X,
  mul_one,add_zero,u7q,ucH.GTC,ucH.Jq2,
  zero_mul,zero_add]
set_option maxHeartbeats 260000 in
theorem SR8 (S:Ra D):
  D.f1*ABp (ucH.line (delta S) S.R)+D.f0*(ucH.line (delta S) S.R).derivative=
   ABp D.f1*ucH.line (delta S) S.R:=by
 have x:ABp (ucH.line (delta S) S.R)=C S.R.derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw[ATa,ucH.line,coeff_add,coeff_C_mul_X,coeff_C,coeff_C]
  split<;>split<;>simp only[map_add,derivative_zero,zero_add,add_zero,delta,uif]
 have r (j:Fin 3):C (D.gj j)*C S.R.derivative+C (Mi D j)*C (delta S)=
   C (D.gj j).derivative*C S.R:=by
  have e:(D.gj j*S.R).derivative=delta S*Mi D j:=uk2 S j
  rw[derivative_mul] at e
  rw[<-map_mul,<-map_mul,<-map_add,<-map_mul]
  apply congrArg C
  linear_combination -e+(D.gj j*S.R.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[x,ucH.Mp1,Jpc,u7q,ucH.GTC,
  ucH.line]
 unfold ucH.Uu
 linear_combination X^4*r 2+X^2*r 1+r 0
end
end
end Yx.AUq.ATM.AeS
namespace Yx.AUq.ATM.AeS.uAZD
noncomputable section
open ProximityPrize.SubmissionBinaryLower.ucH (EYu Raw)
open Wz (Mi)
open Wz.udK Wz.udK.AXl
open ProximityPrize.SubmissionBinaryLower.ucH
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
end
end Yx.AUq.ATM.AeS.uAZD
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
namespace Yx.AUq.ATM.AeS.uAZD
noncomputable section
open ProximityPrize.SubmissionBinaryLower.ucH (EYu Raw)
open Wz (Mi)
open Wz.udK Wz.udK.AXl
open ProximityPrize.SubmissionBinaryLower.ucH
variable {S:Ra D} {f:Yx S} {k:AUq f} {v:ATM k}
section
end
section
end
section
end
end
end Yx.AUq.ATM.AeS.uAZD
namespace Yx.AUq.ATM.AeS
noncomputable section
open ProximityPrize.SubmissionBinaryLower.ucH
open A6Z
variable {S:Ra D} {B g:Nd K}
namespace u1a
theorem Ohz (g:K[X]) (A:Finset I) (hn:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0):
  IsCoprime g (loc A):=by
 apply IsCoprime.prod_right
 intro i hi
 let x:=BinaryIRSProfile.domain i
 have n:g.eval x≠0:=hn i hi
 refine ⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹*(g/ₘ (X-C x)),?_⟩
 have e:=modByMonic_add_div g (X-C x)
 rw[modByMonic_X_sub_C_eq_C_eval] at e
 change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g/ₘ (X-C x))*(X-C x)=1
 calc
  _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
  _=1:=by rw[<-map_mul,inv_mul_cancel₀ n,map_one]
theorem Eq6 (f:Yx S):loc (off S)∣f.E:=by
 let i:=algebraMap K (AlgebraicClosure K)
 apply utX i (udS _)
 intro x _
 by_cases u:0<v4 i x (loc (off S))
 case neg=>have:=vnn i x f.E;omega
 have o:=S8G i x S u
 by_contra! h
 have e:=f.GVZ i x
 have a:v4 i x (D.gj 2)=0:=by have:=vnn i x (D.gj 2);omega
 have l:=congrArg (v4 i x) f.Hsq
 have nn:=mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc
 have al:=mul_ne_zero nn f.en
 have n:f.H^2+LY*f.J^2 ≠0:=f.Hsq ▸ al
 have b:At4 i x f.H 1:=by
  exact (((ub2.a4 i x (loc (off S))).pow 2).mul (jA i x _)).weaken (by omega)
 have c:At4 i x (LY*f.J^2) 1:=
  ((ub2.a4 i x LY).mul (jA i x _)).weaken (by omega)
 have r:=(((b.pow 2).weaken (by norm_num:(1:ℤ)<=(2:ℕ)*(1:ℤ))).add c) n
 rw[AEW i x nn f.en,AEW i x (C_ne_zero.mpr f.mn) D.ucc,DFJ] at l
 omega
end u1a
end
end Yx.AUq.ATM.AeS
namespace Yx.AUq.ATM.AeS
noncomputable section
section
open ProximityPrize.SubmissionBinaryLower.ucH (EYu Raw)
open Wz (Mi)
open Wz.udK Wz.udK.AXl
open ProximityPrize.SubmissionBinaryLower.ucH
variable {S:Ra D} {B g:Nd K}
namespace u1a
end u1a
section
open FifthJet uco
theorem u2T (D:Mt):A9x D.f1 D.f0:=by
 refine ⟨?_,?_,Mrw D⟩
 .rw[u7q,Jq2]
 .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
  rw[ATa,coeff_zero]
  by_cases hj:5<j
  .rw[coeff_eq_zero_of_natDegree_lt (D.uj0.trans_lt hj),derivative_zero]
  interval_cases j
  .have eq:=D.uvp 0;norm_num at eq;rw[eq,uif]
  .have eq:=D.uqE 0;norm_num at eq;rw[eq,uif]
  .have eq:=D.uvp 1;norm_num at eq;rw[eq,uif]
  .have eq:=D.uqE 1;norm_num at eq;rw[eq,uif]
  .have eq:=D.uvp 2;norm_num at eq;rw[eq,uif]
  .have eq:=D.uqE 2;norm_num at eq;rw[eq,uif]
local notation "φ" => algebraMap K[X] RatK
local notation "V("y")" => eval₂RingHom φ y
end
end
end
end Yx.AUq.ATM.AeS
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ucD ucD.Jet49 ucD.N47
open ProximityPrize.SubmissionBinaryLower.ucH
namespace Yx.AUq.ATM.AeS
local notation "L" => AlgebraicClosure K
noncomputable section
theorem Sdp (S:Ra D):
  C (delta S)*D.f0+C S.R.derivative*D.f1=(C (delta S)*X+C S.R)*D.f0.derivative:=by
 have x:ABp (line (delta S) S.R)=C S.R.derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw[ATa,line,coeff_add,coeff_C_mul_X,coeff_C,coeff_C]
  split<;>split<;>simp only[map_add,derivative_zero,zero_add,add_zero,delta,uif]
 have e:=SR8 S
 rw[x,Mp1,line] at e
 rw[Mrw]
 linear_combination e
theorem SlL (p:Nd L) (x y:L):VZ x y p.derivative=(VZ x y p).derivative:=by
 simp only[VZ,derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul,
  derivative_map]
theorem SR9 (S:Ra D) (i:I)
  (u:S.BLZ i) (g:Curve L) (gf:g.f=sf D i) (gh:g.h=sh D i)
  (a:g.Core 4) (ha:g.a.eval 0 ≠0):
  ∃z:L,AE8 (g.f+C (C z)*g.h) 5:=by
  let ζ:K[X] ->L[X]:=fun p=>((mapRingHom N47.ι) p).comp (C (x i)+X)
  have value (q:K[X]):(ζ q).eval 0=(q.map N47.ι).eval (x i):=by simp[ζ,eval_comp]
  let U:=ζ (delta S)*C (N47.y D i)+ζ S.R
  have un:U.eval 0=0:=by
   rw[show U=ζ (delta S)*C (N47.y D i)+ζ S.R from rfl,eval_add,eval_mul,eval_C,value,value]
   rw[CMx,CMx,N47.y,<-map_mul,<-map_add,delta,eval_comp,eval_pow,eval_X]
   exact (congrArg N47.ι u).trans (map_zero N47.ι)
  refine Curve.ST2 a ha (δ:=ζ (delta S)) (V:=ζ S.R.derivative) un ?_ ?_
  .rw[value,value]
   intro dd
   apply dR N47.ι (x i) S ((BJ3 N47.ι (x i) (uiH S)).mpr dd)
   unfold U at un
   rwa [eval_add,eval_mul,value,value,dd,zero_mul,zero_add] at un
  .have K2:=congrArg (fun P:Nd K=>VZ (x i) (N47.y D i)
     (P.map (mapRingHom N47.ι))) (Sdp S)
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
    uwC,ukZ,C6E,B05,<-derivative_map,SlL] at K2
   rw[<-g.ReG,gf,gh]
   unfold U ζ sf sh N47.f N47.h
   simp only[map_add,map_mul]
   linear_combination K2
