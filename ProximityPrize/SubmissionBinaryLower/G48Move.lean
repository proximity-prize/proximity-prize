import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import ProximityPrize.SubmissionBinaryLower.FourthRoofShift48
set_option Elab.async false
set_option linter.all false
section UnitFourthRoofNative48
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY lY.kA
open Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.ubr ub2.ubr.HE.Iu.NO.uez
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma lPl(A:CQ s p q R T){ix:ℕ}(H:uj3 D ix)
  (B:D.gj 1≠0)(n:q≠0)(J:A.P≠0)(r:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(N:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (Q:Hj (St D)≠0):
  let L:=jO A.P
  let M:ℤ:=A.lU.den.natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let φ:=jO (Hj (St D))
  let ε:=max 0 (jO (Ec s)-wY)
  2*(L+jO R)+ix<=2*M+t-4 \/
   4*(L+jO R)+3*ix<=4*M+2*(h+t-φ)-ε-7:=by
 let b:=ji (D.gj 1)
 let v:=Ec s
 let o:=ji p/ji q
 let P:=A.P
 let G:=ji A.G
 let γ:=ji (C A.gamma)
 let left:=Hj (b*v)
 let right:=Hj (b*o)
 let a:=γ*ji jF*R/G*P
 have S:left=right+a:=(A.cMT n).1
 have c:a=left+right:=by
  rw[S,add_comm right a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have w:(wY:ℤ)=1048575:=by decide
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have y:G≠0:=by
  have e:ji q=A.lU.next*G^2:=A.lU.wronskian
  intro z
  exact nz _ n (by rw[e,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have g:a≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) r) y) J
 have U:=A.cuo B n N width
 have td:jO a=(1572864:ℤ)-(A.lU.den.natDegree:ℤ)+jO R+jO P:=by
  unfold a
  rw[EU (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) r) y) J,
   ufz (mul_ne_zero (mul_ne_zero γn Mn) r) y,
   EU (mul_ne_zero γn Mn) r,EU γn Mn]
  dsimp only[γ,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,UZ,U]
  push_cast
  ring
 have l (I:left≠0):
   2*jO left+ix<=(D.W_F:ℤ)-2*wY:=by
  have V:left^2=ji ((D.Pj 1).comp (X^2)):=us8 s 1
  have h:=congrArg jO V
  rw[El I,spatialDegree_algebraMap,ujX] at h
  have f:=H.2.2.1
  rw[Mi,ujX] at f
  change 2*(D.Pj 1).natDegree+2*wY+ix<=D.W_F at f
  have wf:5*wY<=D.W_F+1:=D.hWF_lo
  omega
 have j (rn:right≠0):
   2*jO right<=((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have x:p≠0:=fun z=>rn (by
   unfold right o
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have d:=u5M (b*o) rn
  unfold o at d
  rw[EU (nz _ B) (div_ne_zero (nz _ x) (nz _ n)),
   ufz (nz _ x) (nz _ n),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*jO right+1<=((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have m:(left≠0/\jO a<=jO left) \/
   (right≠0/\jO a<=jO right):=by
  by_cases u:left=0
  ·have rn:right≠0:=fun z=>g (by rw[c,u,z,zero_add])
   right
   refine⟨rn,?_⟩
   rw[c,u,zero_add]
  by_cases O:right=0
  ·left
   refine⟨u,?_⟩
   rw[c,O,add_zero]
  have h:=ukm (c ▸ g)
  rw[<-c] at h
  exact(le_max_iff.mp h).elim (fun h=>Or.inl ⟨u,h⟩) (fun h=>Or.inr ⟨O,h⟩)
 rcases m with ⟨I,h⟩|⟨rn,h⟩
 ·left
  have k:=l I
  change 2*(jO P+jO R)+ix<=2*(A.lU.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
  omega
 ·right
  have x:p≠0:=fun z=>rn (by
   unfold right o
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have W:=hCg s H 2 0 p x p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+max 0 (jO v-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at W
  have i:=utm B q n N width Q
  have F:=j rn
  change 4*(jO P+jO R)+3*ix<=4*(A.lU.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
     jO (Hj (St D)))-max 0 (jO v-wY)-7
  omega
end CQ
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open Polynomial ubl lY Fl ubQ
open jZ BetaKernel.Table Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open ub2 ub2.ubr ub2.ubr.HE.Iu.NO.uez
lemma l55{ix:ℕ}(H:uj3 D ix)(data:A.OR B r)(m:aeF A r):
  cP0 (pU A B r) ix:=by
 obtain⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,aij⟩:=m
 have M:Hj (St D)≠0:=by
  rw[A.lU.odd_eq]
  exact mul_ne_zero A.lU.next_ne (pow_ne_zero _ (adZ A.lU.abU))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let L:=PE p q r
 let k:=jO L
 let n:=ji q*Uy s q r
 let e:=jO n
 let ε:=max 0 (jO (Ec s)-wY)
 let φ:=jO (Hj (St D))
 let ρ:=jO R
 let I:ℤ:=A.lU.den.natDegree
 let G:=jO A.P
 have w:(wY:ℤ)=1048575:=by decide
 have T:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have g:=utm bn q qn q2 width M
 have S:L≠0:=data.bis
 have x:2*φ+max (2*(ix:ℤ)) ε+5*ix+3<=2*t:=by
  have u:=hCh s H 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+max (2*(ix:ℤ)) ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at u
  change (q.natDegree:ℤ)=1048576+φ at g
  unfold t
  omega
 have J:k+max (2*(ix:ℤ)) ε+3*ix+5<=2*t:=by
  have h:=l6q s H S p2 q2 r2
  change k+max (2*(ix:ℤ)) ε+3*ix+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have v:k+ε+3*ix+5<=2*t:=by omega
 have j:2*φ+ε+5*ix+3<=2*t:=by omega
 have O:A.P≠0:=by
  intro z
  have N:=A.aIC B
  rw[z] at N
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (adZ data.a2g)) N.symm
 have Q:R≠0:=data.am0
 have y:2*φ+1<=a+h:=by
  have d:=mj4 q qn q2
  change (q.natDegree:ℤ)=1048576+φ at g
  unfold a h
  omega
 have o:h+2*ix+2<=t:=by
  have z:=H.2.1
  unfold h t
  omega
 refine⟨by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·change (k:ℚ)+(ε:ℚ)+3*ix+5<=2*(t:ℚ)
  exact_mod_cast v
 ·change 2*(φ:ℚ)+(ε:ℚ)+5*ix+3<=2*(t:ℚ)
  exact_mod_cast j
 ·change 2*(φ:ℚ)+1<=(a:ℚ)+(h:ℚ)
  exact_mod_cast y
 ·change (h:ℚ)+2*ix+2<=(t:ℚ)
  exact_mod_cast o
 ·
  have c:=A.lPl H bn qn O Q p2 q2 width M
  rcases c with c|c
  ·left
   change 2*((G:ℚ)+(ρ:ℚ))+ix<=2*(I:ℚ)+(t:ℚ)-4
   have h:2*(G+ρ)+ix<=2*I+t-4:=c
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  ·right
   change 4*((G:ℚ)+(ρ:ℚ))+3*ix<=4*(I:ℚ)+2*((h:ℚ)+(t:ℚ)-(φ:ℚ))-(ε:ℚ)-7
   have z:4*(G+ρ)+3*ix<=4*I+2*(h+t-φ)-ε-7:=c
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 ·
  have C:=mj5 H r r2
  have f:=ukT s p0 q r q2 r2
  have h:=l6a s ix q r qn f g C
  rcases h with first|l
  ·left
   change (e:ℚ)+ix<=(φ:ℚ)+(t:ℚ)-4
   have h:e+ix<=φ+t-4:=first
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast l
 ·change (k:ℚ)+5*ix+5<=2*(t:ℚ)
  have h:k+5*ix+5<=2*t:=by omega
  exact_mod_cast h
 ·change 2*(φ:ℚ)+7*ix+3<=2*(t:ℚ)
  have h:2*φ+7*ix+3<=2*t:=by omega
  exact_mod_cast h
