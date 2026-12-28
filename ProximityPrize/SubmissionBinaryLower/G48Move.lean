import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import ProximityPrize.SubmissionBinaryLower.FourthRoofShift48
set_option Elab.async false
set_option linter.all false
section UnitFourthRoofNative48
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCDo (A:NativeAlphaData s p q R T) {ix:ℕ} (H:uj3 D ix)
  (bn:D.gj 1≠0) (qn:q≠0) (Pn:A.P≠0) (Rn:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (On:xvp (udN D)≠0):
  let dp:=xdc A.P
  let dy:ℤ:=A.layer.den.natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let φ:=xdc (xvp (udN D))
  let ε:=max 0 (xdc (planeValue s)-wY)
  2*(dp+xdc R)+ix<=2*dy+t-4\/
   4*(dp+xdc R)+3*ix<=4*dy+2*(h+t-φ)-ε-7:=by
 let b:=planeMap (D.gj 1)
 let v:=planeValue s
 let v0:=planeMap p/planeMap q
 let P:=A.P
 let G:=planeMap A.G
 let γ:=planeMap (C A.gamma)
 let left:=xvp (b*v)
 let right:=xvp (b*v0)
 let term:=γ*planeMap Ndom*R/G*P
 have eq:left=right+term:=(A.uAHD qn).1
 have sum:term=left+right:=by
  rw[eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have w:(wY:ℤ)=1048575:=by decide
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have Gn:G≠0:=by
  have e:planeMap q=A.layer.next*G^2:=A.layer.wronskian
  intro z
  exact nz _ qn (by rw[e,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have termN:term≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn
 have gd:=A.G_degree bn qn q2 width
 have td:xdc term=(1572864:ℤ)-(A.layer.den.natDegree:ℤ)+xdc R+xdc P:=by
  unfold term
  rw[uc8 (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn,
   ufz (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn,
   uc8 (mul_ne_zero γn Mn) Rn,uc8 γn Mn]
  dsimp only[γ,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,udu,gd]
  push_cast
  ring
 have leftB (ln:left≠0):
   2*xdc left+ix<=(D.W_F:ℤ)-2*wY:=by
  have ld:left^2=planeMap ((D.Pj 1).comp (X^2)):=us8 s 1
  have h:=congrArg xdc ld
  rw[udA ln,spatialDegree_algebraMap,ujX] at h
  have f:=H.2.2.1
  rw[Mi,ujX] at f
  change 2*(D.Pj 1).natDegree+2*wY+ix<=D.W_F at f
  have wf:5*wY<=D.W_F+1:=D.hWF_lo
  omega
 have rightB (rn:right≠0):
   2*xdc right<=((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have pN:p≠0:=fun z=> rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have d:=u5M (b*v0) rn
  unfold v0 at d
  rw[uc8 (nz _ bn) (div_ne_zero (nz _ pN) (nz _ qn)),
   ufz (nz _ pN) (nz _ qn),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*xdc right+1<=((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have plane:(left≠0/\xdc term<=xdc left)\/
   (right≠0/\xdc term<=xdc right):=by
  by_cases lz:left=0
  ·have rn:right≠0:=fun z=> termN (by rw[sum,lz,z,zero_add])
   right
   refine ⟨rn,?_⟩
   rw[sum,lz,zero_add]
  by_cases rz:right=0
  ·left
   refine ⟨lz,?_⟩
   rw[sum,rz,add_zero]
  have h:=ukm (sum ▸ termN)
  rw[←sum] at h
  exact (le_max_iff.mp h).elim (fun h=> Or.inl ⟨lz,h⟩) (fun h=> Or.inr ⟨rz,h⟩)
 rcases plane with ⟨ln,h⟩|⟨rn,h⟩
 ·left
  have k:=leftB ln
  change 2*(xdc P+xdc R)+ix<=2*(A.layer.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
  omega
 ·right
  have pN:p≠0:=fun z=> rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have pc:=kNl s H 2 0 p pN p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+max 0 (xdc v-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at pc
  have qd:=utm bn q qn q2 width On
  have rb:=rightB rn
  change 4*(xdc P+xdc R)+3*ix<=4*(A.layer.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
     xdc (xvp (udN D)))-max 0 (xdc v-wY)-7
  omega
end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open Polynomial ubl ubY ucB ubQ
open ube BetaKernel.Table ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
theorem KdW {ix:ℕ} (H:uj3 D ix) (data:A.TerminalData B r) (input:NativeInputs A r):
  RoofRows48 (yR2 A B r) ix:=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have On:xvp (udN D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=xdc Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=xdc E₀
 let ε:=max 0 (xdc (planeValue s)-wY)
 let φ:=xdc (xvp (udN D))
 let ρ:=xdc R
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=xdc A.P
 have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have qdeg:=utm bn q qn q2 width On
 have kN:Kd≠0:=data.det_ne
 have phiPair:2*φ+max (2*(ix:ℤ)) ε+5*ix+3<=2*t:=by
  have u:=kNm s H 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+max (2*(ix:ℤ)) ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kPair:k+max (2*(ix:ℤ)) ε+3*ix+5<=2*t:=by
  have h:=K99 s H kN p2 q2 r2
  change k+max (2*(ix:ℤ)) ε+3*ix+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have kcap:k+ε+3*ix+5<=2*t:=by omega
 have phiCap:2*φ+ε+5*ix+3<=2*t:=by omega
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have Rn:R≠0:=data.R_ne
 have qcap:2*φ+1<=a+h:=by
  have d:=K9c q qn q2
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have bcap:h+2*ix+2<=t:=by
  have z:=H.2.1
  unfold h t
  omega
 refine ⟨by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·change (k:ℚ)+(ε:ℚ)+3*ix+5<=2*(t:ℚ)
  exact_mod_cast kcap
 ·change 2*(φ:ℚ)+(ε:ℚ)+5*ix+3<=2*(t:ℚ)
  exact_mod_cast phiCap
 ·change 2*(φ:ℚ)+1<=(a:ℚ)+(h:ℚ)
  exact_mod_cast qcap
 ·change (h:ℚ)+2*ix+2<=(t:ℚ)
  exact_mod_cast bcap
 ·
  have lim:=A.uCDo H bn qn Pn Rn p2 q2 width On
  rcases lim with lim|lim
  ·left
   change 2*((dp:ℚ)+(ρ:ℚ))+ix<=2*(dy:ℚ)+(t:ℚ)-4
   have h:2*(dp+ρ)+ix<=2*dy+t-4:=lim
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  ·right
   change 4*((dp:ℚ)+(ρ:ℚ))+3*ix<=4*(dy:ℚ)+2*((h:ℚ)+(t:ℚ)-(φ:ℚ))-(ε:ℚ)-7
   have z:4*(dp+ρ)+3*ix<=4*dy+2*(h+t-φ)-ε-7:=lim
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 ·
  have rcap:=K9b H r r2
  have nzShift:=ukT s p0 q r q2 r2
  have h:=K9a s ix q r qn nzShift qdeg rcap
  rcases h with first|second
  ·left
   change (e:ℚ)+ix<=(φ:ℚ)+(t:ℚ)-4
   have h:e+ix<=φ+t-4:=first
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast second
 ·change (k:ℚ)+5*ix+5<=2*(t:ℚ)
  have h:k+5*ix+5<=2*t:=by omega
  exact_mod_cast h
 ·change 2*(φ:ℚ)+7*ix+3<=2*(t:ℚ)
  have h:2*φ+7*ix+3<=2*t:=by omega
  exact_mod_cast h
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitFourthRoofNative48
