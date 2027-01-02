import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
import Mathlib.Algebra.Squarefree.Basic
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSceneLoad51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
open ProximityPrize.SubmissionBinaryLower.Gy
namespace DF.acG.acd.afC
noncomputable section
section
open ubr.TD ubr.TD.adR
end
section
open ubr.TD
variable {F:Type*} [Field F] [CharP F 2](i:K→+*F)
end
end
end DF.acG.acd.afC
end
namespace DF.acG.acd.afC
noncomputable section
open ubr.TD.adR
variable {S:pX D}{f:DF S}{k:acG f}
end
end DF.acG.acd.afC
section
open ProximityPrize.SubmissionBinaryLower.Gy
namespace DF.acG.acd.afC
noncomputable section
section
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
end
section
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
variable {F:Type*} [Field F] [CharP F 2](i:K→+*F)(x:F)
end
section
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
end
end
end DF.acG.acd.afC
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 500000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.Gy
namespace DF.acG.acd.afC
noncomputable section
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
end
end DF.acG.acd.afC
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
namespace DF.acG.acd.afC
noncomputable section
section
open ubr.TD.adR
set_option maxHeartbeats 640000
variable {s:pX D}{f:DF s}{k:acG f}{v:acd k}
end
section
open ProximityPrize.SubmissionBinaryLower.Gy (bQ1 Raw)
open ubr (Mi)
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
structure nwE (f:DF S)(w4 w3 w2 w1 w0 M:K[X]):Prop where
 d4:w4.natDegree<=cost D
 d3:w3.natDegree<=1048575+cost D
 d2:w2.natDegree<=2097150+cost D
 d1:w1.natDegree<=3145725+cost D
 d0:w0.natDegree<=4194300+cost D
 mn:M∣jF
 mb:M∣D.gj 1
 md:IsCoprime M (delta S)
 bEW:M∣delta S*w2+S.R*w3
 many:2079302<=M.natDegree+(loc (low D)).natDegree+
  (loc (off S)).natDegree+(ac7 D).card
set_option maxHeartbeats 260000 in
lemma u7q(D:kA):
  D.f1=Gy.quartic (D.gj 2) (D.gj 1) (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[Gy.quartic]
 ring
set_option maxHeartbeats 260000 in
lemma eiP(D:kA):
  D.f0=KN D.f1*X+Gy.quartic (Mi D 2) (Mi D 1) (Mi D 0):=by
 rw[u7q,Gy.ctP,D.uwq,Fin.sum_univ_three]
 norm_num[Gy.quartic,Mi,ulj]
 ring
set_option maxHeartbeats 260000 in
lemma hBO(D:kA):D.f0.derivative=KN D.f1:=by
 rw[eiP,map_add,derivative_mul,Gy.fu4,derivative_X,
  mul_one,add_zero,u7q,Gy.ctP,Gy.fu4,
  zero_mul,zero_add]
set_option maxHeartbeats 260000 in
lemma l45(S:pX D):
  D.f1*KN (Gy.line (delta S) S.R)+D.f0*(Gy.line (delta S) S.R).derivative=
   KN D.f1*Gy.line (delta S) S.R:=by
 have x:KN (Gy.line (delta S) S.R)=C S.R.derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw[coeff_dXBi,Gy.line,coeff_add,coeff_C_mul_X,coeff_C,coeff_C]
  split<;>split<;>simp only[map_add,derivative_zero,zero_add,add_zero,delta,uif]
 have r (j:Fin 3):C (D.gj j)*C S.R.derivative+C (Mi D j)*C (delta S)=
   C (D.gj j).derivative*C S.R:=by
  have e:(D.gj j*S.R).derivative=delta S*Mi D j:=uk2 S j
  rw[derivative_mul] at e
  rw[<-map_mul,<-map_mul,<-map_add,<-map_mul]
  apply congrArg C
  linear_combination -e+(D.gj j*S.R.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[x,Gy.hzG,eiP,u7q,Gy.ctP,
  Gy.line]
 unfold Gy.quartic
 linear_combination X^4*r 2+X^2*r 1+r 0
end
end
end DF.acG.acd.afC
namespace DF.acG.acd.afC.fmD
noncomputable section
open ProximityPrize.SubmissionBinaryLower.Gy (bQ1 Raw)
open ubr (Mi)
open ubr.TD ubr.TD.adR
open ProximityPrize.SubmissionBinaryLower.Gy
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
end
end DF.acG.acd.afC.fmD
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
namespace DF.acG.acd.afC.fmD
noncomputable section
open ProximityPrize.SubmissionBinaryLower.Gy (bQ1 Raw)
open ubr (Mi)
open ubr.TD ubr.TD.adR
open ProximityPrize.SubmissionBinaryLower.Gy
variable {S:pX D}{f:DF S}{k:acG f}{v:acd k}
section
end
section
end
section
end
end
end DF.acG.acd.afC.fmD
namespace DF.acG.acd.afC
noncomputable section
open ProximityPrize.SubmissionBinaryLower.Gy
open anM
variable {S:pX D}{B g:BiPoly K}
namespace u1a
lemma iFg(g:K[X])(A:Finset I)(b:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0):
  IsCoprime g (loc A):=by
 apply IsCoprime.prod_right
 intro i a
 let x:=BinaryIRSProfile.domain i
 have n:g.eval x≠0:=b i a
 refine⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹*(g/ₘ (X-C x)),?_⟩
 have e:=modByMonic_add_div g (X-C x)
 rw[modByMonic_X_sub_C_eq_C_eval] at e
 change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g/ₘ (X-C x))*(X-C x)=1
 calc
  _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
  _=1:=by rw[<-map_mul,inv_mul_cancel₀ n,map_one]
lemma bPO(f:DF S):loc (off S)∣f.E:=by
 let i:=algebraMap K (AlgebraicClosure K)
 apply utX i (Ox _)
 intro x _
 by_cases u:0< v4 i x (loc (off S))
 case neg=>have:=FM i x f.E;omega
 have o:=m1w i x S u
 by_contra! h
 have e:=f.bO7 i x
 have a:v4 i x (D.gj 2)=0:=by have:=FM i x (D.gj 2);omega
 have l:=congrArg (v4 i x) f.Hsq
 have d:=mul_ne_zero (C_ne_zero.mpr f.mn) D.GV
 have g:=mul_ne_zero d f.en
 have n:f.H^2+jF*f.J^2≠0:=f.Hsq ▸ g
 have b:GF i x f.H 1:=by
  exact(((ub2.a4 i x (loc (off S))).pow 2).mul (PY i x _)).weaken (by omega)
 have c:GF i x (jF*f.J^2) 1:=
  ((ub2.a4 i x jF).mul (PY i x _)).weaken (by omega)
 have r:=(((b.pow 2).weaken (by norm_num:(1:ℤ)<=(2:ℕ)*(1:ℤ))).add c) n
 rw[Kh i x d f.en,Kh i x (C_ne_zero.mpr f.mn) D.GV,aUp] at l
 omega
end u1a
end
end DF.acG.acd.afC
namespace DF.acG.acd.afC
noncomputable section
section
open ProximityPrize.SubmissionBinaryLower.Gy (bQ1 Raw)
open ubr (Mi)
open ubr.TD ubr.TD.adR
open ProximityPrize.SubmissionBinaryLower.Gy
variable {S:pX D}{B g:BiPoly K}
namespace u1a
end u1a
section
open Gj Od
lemma u2T(D:kA):Plane51 D.f1 D.f0:=by
 refine⟨?_,?_,hBO D⟩
 ·rw[u7q,fu4]
 ·apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
  rw[coeff_dXBi,coeff_zero]
  by_cases b:5< j
  ·rw[coeff_eq_zero_of_natDegree_lt (D.uj0.trans_lt b),derivative_zero]
  interval_cases j
  ·have a:=D.uvp 0;norm_num at a;rw[a,uif]
  ·have a:=D.uqE 0;norm_num at a;rw[a,uif]
  ·have a:=D.uvp 1;norm_num at a;rw[a,uif]
  ·have a:=D.uqE 1;norm_num at a;rw[a,uif]
  ·have a:=D.uvp 2;norm_num at a;rw[a,uif]
  ·have a:=D.uqE 2;norm_num at a;rw[a,uif]
local notation "φ" => algebraMap K[X] RatK
local notation "V("y")" => eval₂RingHom φ y
end
end
end
end DF.acG.acd.afC
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open Ew Ew.afk Ew.TK
open ProximityPrize.SubmissionBinaryLower.Gy
namespace DF.acG.acd.afC
local notation "L" => AlgebraicClosure K
noncomputable section
lemma mel(S:pX D):
  C (delta S)*D.f0+C S.R.derivative*D.f1=(C (delta S)*X+C S.R)*D.f0.derivative:=by
 have x:KN (line (delta S) S.R)=C S.R.derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw[coeff_dXBi,line,coeff_add,coeff_C_mul_X,coeff_C,coeff_C]
  split<;>split<;>simp only[map_add,derivative_zero,zero_add,add_zero,delta,uif]
 have e:=l45 S
 rw[x,hzG,line] at e
 rw[hBO]
 linear_combination e
lemma mm2(p:BiPoly L)(x y:L):tU x y p.derivative=(tU x y p).derivative:=by
 simp only[tU,derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul,
  derivative_map]
lemma l46(S:pX D)(i:I)
  (u:S.arQ i)(g:Nx L)(j:g.f=sf D i)(k:g.h=sh D i)
  (a:g.Core 4)(l:g.a.eval 0≠0):
  ∃z:L,Oi (g.f+C (C z)*g.h) 5:=by
  let ζ:K[X]->L[X]:=fun p=>((mapRingHom TK.ι) p).comp (C (x i)+X)
  have b (q:K[X]):(ζ q).eval 0=(q.map TK.ι).eval (x i):=by simp[ζ,eval_comp]
  let U:=ζ (delta S)*C (TK.y D i)+ζ S.R
  have d:U.eval 0=0:=by
   rw[show U=ζ (delta S)*C (TK.y D i)+ζ S.R from rfl,eval_add,eval_mul,eval_C,b,b]
   rw[aDC,aDC,TK.y,<-map_mul,<-map_add,delta,eval_comp,eval_pow,eval_X]
   exact(congrArg TK.ι u).trans (map_zero TK.ι)
  refine Nx.l7v a l (δ:=ζ (delta S)) (V:=ζ S.R.derivative) d ?_ ?_
  ·rw[b,b]
   intro e
   apply dR TK.ι (x i) S ((aol TK.ι (x i) (uiH S)).mpr e)
   unfold U at d
   rwa [eval_add,eval_mul,b,b,e,zero_mul,zero_add] at d
  ·have c:=congrArg (fun P:BiPoly K=>tU (x i) (TK.y D i)
     (P.map (mapRingHom TK.ι))) (mel S)
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
    uwC,ukZ,bcU,aLu,<-derivative_map,mm2] at c
   rw[<-g.lcn,j,k]
   unfold U ζ sf sh TK.f TK.h
   simp only[map_add,map_mul]
   linear_combination c
