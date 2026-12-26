import ProximityPrize.SubmissionBinaryLower.FourthRoofShift48

set_option linter.all false

section UnitFourthRoofNative48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
namespace NativeAlphaData
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem first_plane_degree_cap48 (A:NativeAlphaData s p q R T) {ix:ℕ} (H:JetRoof48 D ix)
  (bn:D.gj 1≠0) (qn:q≠0) (Pn:A.P≠0) (Rn:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (On:rationalOdd (nativeBetaCoefficient D)≠0):
  let dp:=spatialDegree A.P
  let dy:ℤ:=A.layer.den.natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ε:=max 0 (spatialDegree (planeValue s)-wY)
  2*(dp+spatialDegree R)+ix≤2*dy+t-4 ∨
   4*(dp+spatialDegree R)+3*ix≤4*dy+2*(h+t-φ)-ε-7:=by
 let b:=planeMap (D.gj 1)
 let v:=planeValue s
 let v0:=planeMap p/planeMap q
 let P:=A.P
 let G:=planeMap A.G
 let γ:=planeMap (C A.gamma)
 let left:=rationalOdd (b*v)
 let right:=rationalOdd (b*v0)
 let term:=γ*planeMap Ndom*R/G*P
 have eq:left=right+term:=(A.plane_equations qn).1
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
 have td:spatialDegree term=(1572864:ℤ)-(A.layer.den.natDegree:ℤ)+spatialDegree R+spatialDegree P:=by
  unfold term
  rw[spatialDegree_mul (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn,
   spatialDegree_div (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn,
   spatialDegree_mul (mul_ne_zero γn Mn) Rn,spatialDegree_mul γn Mn]
  dsimp only[γ,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,locator_degree,gd]
  push_cast
  ring
 have leftB (ln:left≠0):
   2*spatialDegree left+ix≤(D.W_F:ℤ)-2*wY:=by
  have ld:left^2=planeMap ((D.Pj 1).comp (X^2)):=native_plane_coefficient_derivative s 1
  have h:=congrArg spatialDegree ld
  rw[spatialDegree_pow ln,spatialDegree_algebraMap,natDegree_comp_X_sq] at h
  have f:=H.2.2.1
  rw[Mi,natDegree_comp_X_sq] at f
  change 2*(D.Pj 1).natDegree+2*wY+ix≤ D.W_F at f
  have wf:5*wY≤ D.W_F+1:=D.hWF_lo
  omega
 have rightB (rn:right≠0):
   2*spatialDegree right≤((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have pN:p≠0:=fun z=> rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact alpha_odd_zero_of_flat general_derivative_zero)
  have d:=rationalOdd_spatial_cap (b*v0) rn
  unfold v0 at d
  rw[spatialDegree_mul (nz _ bn) (div_ne_zero (nz _ pN) (nz _ qn)),
   spatialDegree_div (nz _ pN) (nz _ qn),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*spatialDegree right+1≤((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have plane:(left≠0∧spatialDegree term≤ spatialDegree left) ∨
   (right≠0∧spatialDegree term≤ spatialDegree right):=by
  by_cases lz:left=0
  ·have rn:right≠0:=fun z=> termN (by rw[sum,lz,z,zero_add])
   right
   refine ⟨rn,?_⟩
   rw[sum,lz,zero_add]
  by_cases rz:right=0
  ·left
   refine ⟨lz,?_⟩
   rw[sum,rz,add_zero]
  have h:=spatialDegree_add_le (sum ▸ termN)
  rw[←sum] at h
  exact (le_max_iff.mp h).elim (fun h=> Or.inl ⟨lz,h⟩) (fun h=> Or.inr ⟨rz,h⟩)
 rcases plane with ⟨ln,h⟩|⟨rn,h⟩
 ·left
  have k:=leftB ln
  change 2*(spatialDegree P+spatialDegree R)+ix≤2*(A.layer.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
  omega
 ·right
  have pN:p≠0:=fun z=> rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact alpha_odd_zero_of_flat general_derivative_zero)
  have pc:=native_wronskian_cap48 s H 2 0 p pN p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+max 0 (spatialDegree v-wY)≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at pc
  have qd:=native_nonsquare_q_degree bn q qn q2 width On
  have rb:=rightB rn
  change 4*(spatialDegree P+spatialDegree R)+3*ix≤4*(A.layer.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
     spatialDegree (rationalOdd (nativeBetaCoefficient D)))-max 0 (spatialDegree v-wY)-7
  omega
end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open BetaKernel.Table
set_option maxHeartbeats 2000000
structure RoofRows48 (x:ℕ→ℚ) (e:ℚ):Prop where
 low:0≤ e
 ldet:x 10+x 12+3*e+5≤2*x 1
 lphi:2*x 13+x 12+5*e+3≤2*x 1
 ldeg:2*x 13+1≤ x 8+x 9
 lbs:x 9+2*e+2≤ x 1
 fst:2*(x 17+x 14)+e≤2*x 16+x 1-4 ∨
  4*(x 17+x 14)+3*e≤4*x 16+2*(x 9+x 1-x 13)-x 12-7
 sh:x 11+e≤ x 13+x 1-4∨terminalSmall.Predicate33 x
 lk:x 10+5*e+5≤2*x 1
 lq:2*x 13+7*e+3≤2*x 1
theorem RoofRows48.cut {x:ℕ→ℚ} {e:ℚ} (h:RoofRows48 x e) (row:DegreeRows x):
  x 11-x 13-x 1+7/2-x 12/2+e≤0 ∨
   (terminalSmall.Predicate33 x∧terminalSmall.Predicate35 x ∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e≤0):=by
 have n:=row.p8
 unfold terminalSmall.Predicate8 at n
 rcases h.sh with a|a
 ·left;linarith only[a,n]
 rcases row.polar with b|b
 ·left
  unfold terminalSmall.Predicate33 at a
  unfold terminalSmall.Predicate34 at b
  linarith only[a,b,h.ldet,h.low]
 right
 refine ⟨a,b,?_⟩
 rcases h.fst with c|c
 ·linarith only[c,h.lphi]
 linarith only[c,h.lbs]
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R BetaKernel.Table B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
theorem native_roof_rows48 {ix:ℕ} (H:JetRoof48 D ix) (data:A.TerminalData B r) (input:NativeInputs A r):
  RoofRows48 (terminalCoordinates A B r) ix:=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have On:rationalOdd (nativeBetaCoefficient D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=nativeDeterminantValue p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*nativeShiftedQuotient s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
 let ρ:=spatialDegree R
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have kN:Kd≠0:=data.det_ne
 have phiPair:2*φ+max (2*(ix:ℤ)) ε+5*ix+3≤2*t:=by
  have u:=native_wronskian_mx49 s H 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+max (2*(ix:ℤ)) ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kPair:k+max (2*(ix:ℤ)) ε+3*ix+5≤2*t:=by
  have h:=native_wronskian_quotient_cap48 s H kN p2 q2 r2
  change k+max (2*(ix:ℤ)) ε+3*ix+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have kcap:k+ε+3*ix+5≤2*t:=by omega
 have phiCap:2*φ+ε+5*ix+3≤2*t:=by omega
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have Rn:R≠0:=data.R_ne
 have qcap:2*φ+1≤ a+h:=by
  have d:=roof_q_cap48 q qn q2
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have bcap:h+2*ix+2≤ t:=by
  have z:=H.2.1
  unfold h t
  omega
 refine ⟨by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·change (k:ℚ)+(ε:ℚ)+3*ix+5≤2*(t:ℚ)
  exact_mod_cast kcap
 ·change 2*(φ:ℚ)+(ε:ℚ)+5*ix+3≤2*(t:ℚ)
  exact_mod_cast phiCap
 ·change 2*(φ:ℚ)+1≤(a:ℚ)+(h:ℚ)
  exact_mod_cast qcap
 ·change (h:ℚ)+2*ix+2≤(t:ℚ)
  exact_mod_cast bcap
 ·
  have lim:=A.first_plane_degree_cap48 H bn qn Pn Rn p2 q2 width On
  rcases lim with lim|lim
  ·left
   change 2*((dp:ℚ)+(ρ:ℚ))+ix≤2*(dy:ℚ)+(t:ℚ)-4
   have h:2*(dp+ρ)+ix≤2*dy+t-4:=lim
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  ·right
   change 4*((dp:ℚ)+(ρ:ℚ))+3*ix≤4*(dy:ℚ)+2*((h:ℚ)+(t:ℚ)-(φ:ℚ))-(ε:ℚ)-7
   have z:4*(dp+ρ)+3*ix≤4*dy+2*(h+t-φ)-ε-7:=lim
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 ·
  have rcap:=roof_r_cap48 H r r2
  have nzShift:=native_shifted_quotient_nonzero s p0 q r q2 r2
  have h:=native_shifted_degree_max48 s ix q r qn nzShift qdeg rcap
  rcases h with first|second
  ·left
   change (e:ℚ)+ix≤(φ:ℚ)+(t:ℚ)-4
   have h:e+ix≤φ+t-4:=first
   exact_mod_cast h
  ·right
   change (e:ℚ)≤2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast second
 ·change (k:ℚ)+5*ix+5≤2*(t:ℚ)
  have h:k+5*ix+5≤2*t:=by omega
  exact_mod_cast h
 ·change 2*(φ:ℚ)+7*ix+3≤2*(t:ℚ)
  have h:2*φ+7*ix+3≤2*t:=by omega
  exact_mod_cast h
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitFourthRoofNative48

section UnitG48Move
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
def Move48.tail51 (x:ℕ→ℚ) (z ee:ℚ):=0≤ee ∧
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<289811000000
structure Move48 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:Core48 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0≤ db
 tn:0≤ dt
 un:0≤ du
 sn:0≤ sl
 si:sl ≤ ix
 ht:z+4*dt≤x 8
 ha:x 8+4*ix+sl≤ x 1
 hb:x 9+2*ix+sl+2≤ x 1
 hm:x 10+4*ix+sl+5≤2*x 1
 bn:0≤ back
def Move48.limit51 (x:ℕ→ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*gain ≤
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def Move48.limitCold51 (x:ℕ→ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*gain ≤
  30417500000000+120076100*x 6+3051000000*o+415500000*d
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitG48Move
