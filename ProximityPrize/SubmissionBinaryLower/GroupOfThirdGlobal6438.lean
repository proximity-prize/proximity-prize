import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 900000
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "ext" => extend (algebraMap K L)
noncomputable def urW (D:ubN):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i => D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0/\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0\/
   (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0)
noncomputable def uo7 (D:ubN):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i => D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0/\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0\/(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0)/\
  (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0
noncomputable def u2S (D:ubN):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i => D.k i=1/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0/\
  (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4/\
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0
def uhd (i v r w g:ℤ):ℤ :=
 if g=0 then 0 else max 0 (2*r-w+2*i-4*v)
noncomputable def upo {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (x:L):ℤ :=
 uhd (ucY D x) (udQ D x)
   (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B))))
noncomputable def uqW {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):ℤ :=
 ∑ x∈YKJ (ext (planeMap (A.secondG B))),upo A B x
theorem VSE {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (S:Finset L) (sg:YKJ (ext (planeMap (A.secondG B)))⊆S) :
  (∑ x∈S,upo A B x)=uqW A B:=by
 symm
 apply Finset.sum_subset sg
 intro x _ hx
 let g:=ext (planeMap (A.secondG B))
 have e:=ucW g (insert x (YKJ g)) (Finset.subset_insert _ _)
 rw[Finset.sum_insert hx,ucW g _ (Finset.Subset.refl _)] at e
 have e0:ord x g=0:=by omega
 unfold upo uhd
 exact if_pos e0
noncomputable def yR2 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]):ℕ->ℚ
 | 0 => 1
 | 1 => ((D.W_F:ℤ)-5242874:ℤ)
 | 2 => D.W_F
 | 3 => ((D.n0+D.n1:ℕ):ℤ)
 | 4 => D.n0
 | 5 => D.n1
 | 6 => D.n3
 | 7 => (Finset.univ.filter fun i:BinaryIRSProfile.Index => D.k i=2/\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
 | 8 => ((D.gj 2).natDegree:ℤ)
 | 9 => (((D.gj 1).natDegree:ℤ)-2097152:ℤ)
 | 10 => xdc (udG p q r)
 | 11 => xdc (planeMap q*ud5 s q r)
 | 12 => ((max 0 (xdc (planeValue s)-wY):ℤ):ℚ)
 | 13 => xdc (xvp (udN D))
 | 14 => xdc R
 | 15 => xdc A.layer.next
 | 16 => (A.layer.den.natDegree:ℤ)
 | 17 => xdc A.P
 | 18 => xdc (xvp A.layer.next)
 | 19 => xdc B.next
 | 20 => (urW D).card
 | 22 => (u2S D).card
 | 23 => (uqW A B:ℤ)
 | 24 => (uo7 D).card
 | 25 => (uiU.spots D).card
 | _ => 0
noncomputable def zzh {D:ubN} (s:ubh D) (p q r:K[X]):E:=
 (ud5 s q r*udG p q r)⁻¹
structure TerminalHighDegrees (x:ℕ->ℚ) (g d k cost v s y:ℤ):Prop where
 degree_G:(g:ℚ)=524288+(x 18-x 19)/2
 degree_D:(d:ℚ)=(x 17+x 19)/2
 degree_K:(k:ℚ)=x 10/2
 degree_cost:(cost:ℚ)=1048576+x 13-x 11-x 10
 degree_V:(v:ℚ)=x 10/2-(x 17+x 19)
 degree_S:(s:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2)
 degree_Y:(y:ℚ)=x 15-2*x 19
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem VTA (data:A.TerminalData B r)
  (bn:D.gj 1≠0) (qn:q≠0) (p0:s.P0≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067) :
  TerminalHighDegrees (yR2 A B r)
   (xdc (planeMap (A.secondG B))) (xdc (A.terminalD B))
   (xdc A.terminalK) (xdc (zzh s p q r))
   (xdc (A.terminalV B)) (xdc data.S)
   (xdc (planeMap (k3t (C A.eta) B.num B.den))):=by
 let x:=yR2 A B r
 have dq:=(A.uln B bn width).2
 have odd:=congrArg xdc B.odd_eq
 have ed:=plane_ne B.den_ne
 rw[uc8 B.next_ne (pow_ne_zero 2 ed),udA ed,
  spatialDegree_algebraMap] at odd
 have g:(xdc (planeMap (A.secondG B)):ℚ)=524288+(x 18-x 19)/2:=by
  rw[spatialDegree_algebraMap,dq]
  change ((524288+B.den.natDegree:ℕ):ℚ)=524288+
   ((xdc (xvp A.layer.next):ℚ)-(xdc B.next:ℚ))/2
  have e:=congrArg (fun n:ℤ => (n:ℚ)) odd
  push_cast at e
  push_cast
  linarith only[e]
 obtain ⟨_,dd,kk⟩:=data.signed_degree_rows bn qn q2 width
 have d:(xdc (A.terminalD B):ℚ)=(x 17+x 19)/2:=by
  have e:=congrArg (fun n:ℤ => (n:ℚ)) dd
  push_cast at e
  change (xdc (A.terminalD B):ℚ)=
   ((xdc A.P:ℚ)+(xdc B.next:ℚ))/2
  linarith only[e]
 have k:(xdc A.terminalK:ℚ)=x 10/2:=by
  have e:=congrArg (fun n:ℤ => (n:ℚ)) kk
  push_cast at e
  change (xdc A.terminalK:ℚ)=(xdc (udG p q r):ℚ)/2
  linarith only[e]
 have on:xvp (udN D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (plane_ne A.layer.den_ne))
 have un:=ukT s p0 q r q2 r2
 have cost:(xdc (zzh s p q r):ℚ)=1048576+x 13-x 11-x 10:=by
  have u:=uc8 (plane_ne qn) un
  rw[spatialDegree_algebraMap,utm bn q qn q2 width on] at u
  unfold zzh
  rw[inv_eq_one_div,ufz one_ne_zero (mul_ne_zero un data.det_ne),uc8 un data.det_ne]
  have one:xdc (1:E)=0:=by simp[xdc]
  rw[one]
  have z:=congrArg (fun a:ℤ => (a:ℚ)) u
  push_cast at z ⊢
  change (0:ℚ)-((xdc (ud5 s q r):ℚ)+
   (xdc (udG p q r):ℚ))=
   1048576+(xdc (xvp (udN D)):ℚ)-
    (xdc (planeMap q*ud5 s q r):ℚ)-
    (xdc (udG p q r):ℚ)
  linarith only[z]
 have v:(xdc (A.terminalV B):ℚ)=x 10/2-(x 17+x 19):=by
  unfold NativeAlphaData.terminalV
  rw[ufz data.root_ne (pow_ne_zero 2 data.den_ne),udA data.den_ne]
  push_cast
  linarith only[k,d]
 have sd:(xdc data.S:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2):=by
  have ee:=(data.direction_degrees bn width).2
  have e:=congrArg (fun n:ℤ => (n:ℚ)) ee
  push_cast at e
  change (xdc data.S:ℚ)=(xdc (udG p q r):ℚ)+
   (xdc R:ℚ)-(524288+
   ((xdc (xvp A.layer.next):ℚ)-(xdc B.next:ℚ))/2)
  linarith only[e]
 have yd:(xdc (planeMap (k3t (C A.eta) B.num B.den)):ℚ)=x 15-2*x 19:=by
  rw[spatialDegree_algebraMap]
  change ((k3t (C A.eta) B.num B.den).natDegree:ℚ)=
   (xdc A.layer.next:ℚ)-2*(xdc B.next:ℚ)
  have e:=congrArg (fun n:ℤ => (n:ℚ)) (A.uAlc B)
  push_cast at e
  linarith only[e]
 exact ⟨g,d,k,cost,v,sd,yd⟩
end
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
structure NativeInputs (A:NativeAlphaData s p q R T) (r:K[X]):Prop where
 p0:s.P0≠0
 bn:D.gj 1≠0
 qn:q≠0
 p2:p^2=(D.gj 2*D.gj 0).derivative
 q2:q^2=(D.gj 2*D.gj 1).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 Tn:T≠0
 norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4
 width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067
 cap:∀ i,D.k i<=3
 primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
theorem VSQ (x:L) :
  uem D x<=ucY D x:=by
 unfold uem ucY
 by_cases h:x∈ui8 D
 ·obtain ⟨i,hi,hx⟩:=Finset.mem_map.mp h
  have hki:D.k i=1:=(Finset.mem_filter.mp hi).2
  rw[ite_eq_left h,ite_eq_left]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩
 ·rw[ite_eq_right h]
  split<;>decide
theorem u6G (data:A.TerminalData B r) (input:NativeInputs A r)
  {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
  let n:=data.pointNumbers x m
  ugh.Site kind.lowAllowance (uem D x) kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection):=by
 dsimp only
 obtain ⟨_,hi,hv⟩:=atSite.site_values
 have one:=VSQ (D:=D) x
 rw[hi] at one
 have ab:0<=uem D x:=by unfold uem;split<;>decide
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.cap input.primitive x
 rw[hi,hv] at hs
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 change ugh.Site kind.lowAllowance (uem D x) kind.threeCredit n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
 change 4*kind.threeCredit-3*kind.lowAllowance+uem D x<=n.resultantDirection at hs
 obtain ⟨hr,_,hk,_,_,_,hi01,hv01,_,_⟩:=uod pr
 have ai:kind.lowAllowance+kind.threeCredit<=1:=by
  cases kind<;>decide
 have e01:=pr.second_source_simple
 have rn:0<=2*n.terminalDenominator+n.finalSource:=by
  by_cases g0:n.secondNumerator=0
  ·exact (ul6 pr g0).2.1
  have gp:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
  by_cases hc:n.crossPolynomial<n.secondNumerator
  ·exact (ukb pr gp hc).2.2.1
  ·have hh:=(unb pr gp (le_of_not_gt hc)).2.1
   have i1:kind.lowAllowance<=1:=by omega
   have aj:1<=n.secondNumerator:=by omega
   linarith only[hh,i1,aj]
 refine ⟨by omega,one,ab,by omega,ai,by omega,by omega,by omega,rn,hk,?_⟩
 have hS:=pr.S_eq
 have hK:=pr.det_eq
 omega
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uqq :
  (B.den.natDegree:ℚ)=(yR2 A B r 18-yR2 A B r 19)/2:=by
 have h:=congrArg xdc B.odd_eq
 have dn:=plane_ne B.den_ne
 rw[uc8 B.next_ne (pow_ne_zero 2 dn),udA dn,spatialDegree_algebraMap] at h
 have hr:=congrArg (fun i:ℤ => (i:ℚ)) h
 push_cast at hr
 change (B.den.natDegree:ℚ) =
  ((xdc (xvp A.layer.next):ℚ)-(xdc B.next:ℚ))/2
 linarith only[hr]
theorem umx :
  ((k3t (C A.eta) B.num B.den).natDegree:ℚ)=xKB (yR2 A B r):=by
 have e:=congrArg (fun i:ℤ => (i:ℚ)) (A.uAlc B)
 push_cast at e
 change ((k3t (C A.eta) B.num B.den).natDegree:ℚ) =
  (xdc A.layer.next:ℚ)-2*(xdc B.next:ℚ)
 linarith only[e]
theorem u5t :
  (xdc A.P:ℚ)+(xdc B.next:ℚ)+xKB (yR2 A B r) =
   x_C (yR2 A B r):=by
 let x:=yR2 A B r
 change x 17+x 19+(x 15-2*x 19)=x 17+x 15-x 19
 ring
end
section
open ube BetaKernel.Table ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem u7r (data:A.TerminalData B r) (input:NativeInputs A r) :
  DegreeRows (yR2 A B r):=by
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
 let d₁:=xdc A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=xdc A.P
 let d₂:=xdc B.next
 let fo:=xdc (xvp A.layer.next)
 let x:=yR2 A B r
 have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have qdeg:=utm bn q qn q2 width On
 have kN:Kd≠0:=data.det_ne
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg xdc A.layer.odd_eq
  have dn:=plane_ne A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  unfold a t
  omega
 have aB:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  unfold h t
  omega
 have ap:terminalSmall.uhg x:=by change (0:ℚ)<=D.n0;positivity
 have av:terminalSmall.uhV x:=by change (0:ℚ)<=D.n1;positivity
 have aq:terminalSmall.uhZ x:=by change (0:ℚ)<=D.n3;positivity
 have aw:terminalSmall.uhl x:=by change (a:ℚ)<=(t:ℚ);exact_mod_cast aCap
 have al:terminalSmall.uhW x:=by change (h:ℚ)+2<=(t:ℚ);exact_mod_cast aB
 have aA:terminalSmall.uhN x:=by
  change (0:ℚ)<=(ε:ℚ)
  exact_mod_cast (le_max_left (0:ℤ) (xdc (planeValue s)-wY))
 have ab:terminalSmall.uhP x:=by
  change (k:ℚ)+(ε:ℚ)+5<=2*(t:ℚ)
  exact_mod_cast kcap
 have aj:terminalSmall.uhX x:=by
  change 2*(φ:ℚ)+(ε:ℚ)+3<=2*(t:ℚ)
  exact_mod_cast phiCap
 have ao:terminalSmall.uhh x:=by
  change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ)
  exact_mod_cast fdeg
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have Rn:R≠0:=data.R_ne
 have degree:=VTA data bn qn p0 q2 r2 width
 have sdeg:=degree.degree_S
 change (xdc data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2) at sdeg
 have ai:terminalSmall.uhY x:=by
  change (d₂:ℚ)<=(fo:ℚ)
  have eq:=congrArg xdc B.odd_eq
  have dn:=plane_ne B.den_ne
  rw[uc8 B.next_ne (pow_ne_zero _ dn),udA dn,
   spatialDegree_algebraMap] at eq
  have lower:d₂<=fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at eq
   omega
  exact_mod_cast lower
 have ak:terminalSmall.uhi x:=by
  change 2*(dp:ℚ)+(d₁:ℚ)+1<=(a:ℚ)+(h:ℚ)
  have b:=A.uAeb bn Pn
  have intH:2*dp+d₁+1<=a+h:=by unfold a h dp d₁;linarith only[b]
  exact_mod_cast intH
 have base16:terminalSmall.uhj x:=by
  change (e:ℚ)=2*(d₁:ℚ)+2*(dy:ℚ)+(dp:ℚ)+(-(fo:ℚ))+2*(ρ:ℚ)
  have b:=(data.signed_degree_rows bn qn q2 width).1
  have z:=congrArg (fun n:ℤ => (n:ℚ)) b
  push_cast at z
  change (e:ℚ)=1048576+(φ:ℚ)+(d₁:ℚ)+(dp:ℚ)-(d₂:ℚ)+
   2*(xdc data.S:ℚ)-2*(k:ℚ) at z
  have phid:(φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ):=by exact_mod_cast fdeg
  linarith only[z,sdeg,phid]
 have am:terminalSmall.uhk x:=by
  change (a:ℚ)+((d₁:ℚ)-2*(d₂:ℚ))+4*((k:ℚ)+(ρ:ℚ)-(524288+((fo:ℚ)-(d₂:ℚ))/2))+
   2097176<=9*(t:ℚ)
  have b:=Int.cast_le (R:=ℚ).mpr (data.resultant_degree_cap p2 q2 r2)
  push_cast at b
  have tQ:(t:ℚ)=(D.W_F:ℚ)-5242874:=by unfold t;push_cast;rfl
  rw[tQ]
  have b':((D.gj 2).natDegree:ℚ)+(d₁:ℚ)-2*(d₂:ℚ)+4*(xdc data.S:ℚ)+2097176<=9*((D.W_F:ℚ)-5242874):=b
  have aQ:(a:ℚ)=((D.gj 2).natDegree:ℚ):=Int.cast_natCast _
  rw[aQ]
  linarith only[b',sdeg]
 have plane:terminalSmall.Jn3 x:=by
  have lim:=A.uAec bn qn Pn Rn p2 q2 width On
  rcases lim with lim|lim
  ·left
   change (dp:ℚ)+(ρ:ℚ)<=(dy:ℚ)+(t:ℚ)/2+(-(2:ℚ))
   have h:2*(dp+ρ)<=2*dy+t-4:=lim
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  ·right
   change (dp:ℚ)+(ρ:ℚ)<=(dy:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ))
   have z:4*(dp+ρ)<=4*dy+2*(h+t-φ)-ε-7:=lim
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 have shifted:terminalSmall.Jop x:=by
  have rcap:=kHJ s r r2
  have nzShift:=ukT s p0 q r q2 r2
  have h:=kHI s q r qn nzShift qdeg rcap
  rcases h with first|second
  ·left
   change (e:ℚ)<=(φ:ℚ)+(t:ℚ)-4
   have h:e<=φ+t-4:=first
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast second
 have polar:terminalSmall.Joq x:=by
  have nzShift:=ukT s p0 q r q2 r2
  have EN:E₀≠0:=mul_ne_zero (plane_ne qn) nzShift
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=plane_ne (C_ne_zero.mpr ue4.2.1)
  have an:=plane_ne D.ucc
  have rel:E₀=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have bdeg:xdc b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (rel ▸ EN)
  rw[←rel,bdeg] at hd
  have h:=le_max_iff.mp hd
  rcases h with h|h
  ·left
   change (e:ℚ)<=(k:ℚ)
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(a:ℚ)+4*(ρ:ℚ)
   exact_mod_cast h
 have odd:2*x 18+1<=x 15:=by
  change 2*(xdc (xvp A.layer.next):ℚ)+1<=(xdc A.layer.next:ℚ)
  exact_mod_cast u5M _ A.nextOdd_ne
 have sr:Jaq x:=by
  have z:=NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive
  have hz:=Int.cast_le (R:=ℚ).mpr z
  push_cast at hz
  unfold Jaq x_B
  change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ)<=
   x 10+x 14-(524288+(x 18-x 19)/2)
  linarith only[hz,degree.degree_S]
 exact ⟨ap,av,aq,aA,aw,al,ab,aj,ao,
  ai,ak,base16,am,odd,plane,shifted,polar,sr⟩
private theorem a7 {F:Type*} [Field F] (a:F[X]) (an:a≠0) :
  (uby.denominator a).natDegree<=a.natDegree:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have gn:g≠0:=by
  intro z
  exact an (by rwa [z,zero_dvd_iff] at ga)
 have eq:g*uby.denominator a=a:=
  EuclideanDomain.mul_div_cancel' gn ga
 exact natDegree_le_of_dvd ⟨g,eq.symm.trans (mul_comm _ _)⟩ an
theorem VSP :
  ((uby.denominator (D.gj 2)).natDegree:ℚ)<=yR2 A B r 8:=by
 change ((uby.denominator (D.gj 2)).natDegree:ℚ)<=
  (((D.gj 2).natDegree:ℤ):ℚ)
 rw[Int.cast_natCast]
 exact Nat.cast_le.mpr (a7 _ D.ucc)
end
section
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
theorem zzi {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b c a1:ℤ)
  (b0:0<=a1) (bi:a1<=kind.lowAllowance)
  (slo:4*kind.threeCredit-3*kind.lowAllowance+a1<=2*n.determinantRoot-
   (n.secondNumerator-n.firstDirection)) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  b % 2=0 →
  44*v-50*δ+4*a1<=20*K+15*r-20*w-5*e+5*c:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
 change 4*v-3*δ+a1<=2*K-w at slo
 change a1<=δ at bi
 obtain ⟨am,aN,bl,_⟩:=YRf j hj
 obtain ⟨aj,aM,aZ⟩:=unj H G c am pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr_eq,hθ0,hK_lo,hshift,aC,al,hδ01,aF,hv1,hGpos_δ1⟩:=uod pr
 have aA:e=0\/e=1:=pr.second_source_simple
 have aP:0<=e:=by rcases aA with h' | h'<;>linarith only[b0,bi,h']
 have ak:e<=1:=by rcases aA with h' | h'<;>linarith only[b0,bi,h']
 have aR:0<=n.leading:=pr.leading_nonneg
 have hδ_ge0:0<=δ:=by rcases hδ01 with h' | h'<;>linarith only[b0,bi,h']
 rcases aM with hG0|hG_pos_cases
 ·
  obtain ⟨ho0,aY,hδ1_e0,aI,_,aX⟩:=ul6 pr hG0
  rcases aF with hv0|hv1'
  ·rcases hδ01 with hδ0|hδ1
   ·rcases aA with av|al'
    ·linarith only[b0,bi,aj,hshift,aI,aY,hv0,hδ0,av]
    ·have aO:=al hδ0 al'
     have hθ1:1<=n.wronskianOrder:=by
      have:=pr.wronskian;have:=pr.first_numerator_nonneg
      have:=pr.second_factor;omega
     by_cases h2w:2*w>r
     ·have aV:=aC (by linarith only[b0,bi,h2w,hδ0])
      linarith only[b0,bi,aj,aV,aI,aO,hθ1,hv0,hδ0,al']
     ·linarith only[b0,bi,aj,hshift,h2w,aO,hv0,hδ0,al']
   ·have av:=hδ1_e0 hδ1
    linarith only[b0,bi,aj,hshift,aI,aY,hv0,hδ1,av]
  ·obtain ⟨hδ0,_,aB,_,_⟩:=hv1 hv1'
   obtain ⟨aU,aW,_⟩:=aX hv1'
   linarith only[b0,bi,aj,aB,aU,aW,hv1',hδ0,ak]
 ·
  have aH:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[b0,bi,h',am]
  have be:n.secondDenominator=0:=by rcases pr.coprime_second with h' | h'<;>omega
  by_cases hwr:w<=r
  ·
   rcases aF with hv0|hv1'
   ·rcases hδ01 with hδ0|hδ1
    ·rcases aA with av|al'
     ·linarith only[b0,bi,aj,hshift,hwr,hv0,hδ0,av]
     ·have aO:=al hδ0 al'
      have hθ1:1<=n.wronskianOrder:=by
       have:=pr.wronskian;have:=pr.first_numerator_nonneg
       have:=pr.uiX;have:=pr.second_factor;omega
      by_cases h2w:2*w>r
      ·have aV:=aC (by linarith only[b0,bi,h2w,hδ0])
       linarith only[b0,bi,aj,aV,hwr,aO,hθ1,hv0,hδ0,al']
      ·linarith only[b0,bi,aj,hshift,h2w,aO,hv0,hδ0,al']
    ·linarith only[b0,bi,aj,hshift,hwr,hv0,hδ1,ak]
   ·obtain ⟨hδ0,_,aB,_,_⟩:=hv1 hv1'
    have aU:2<=r:=by
     by_cases hC:n.crossPolynomial<G
     ·exact (ukb pr aH hC).2.2.2.2 hv1'
     ·push Not at hC
      have b7:=(unb pr aH hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[b0,bi,b7,h',am,hδ0]
    linarith only[b0,bi,aj,aB,hwr,aU,hv1',hδ0,ak]
  ·
   push Not at hwr
   have hG16:16<=G:=by rcases hG_pos_cases with h' | h'<;>linarith only[b0,bi,h',am]
   obtain ⟨hC,huC,hθr,aY,aw⟩:=uwK pr (by omega) hwr
   rcases aw with ⟨hw_eq,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩ |
     ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,_,_⟩
   ·rcases hG_pos_cases with hGH|hG2H
    ·
     have aL:b<=4\/6<=b:=by omega
     rcases aL with hb4|hb6
     ·have aD:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[b0,bi,hb_eq,be,hw_eq,hGH]
      have aJ:H*b<=4*H:=by nlinarith only[hb4,am]
      have ao:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[b0,bi,aD,h2K,hw_eq,hGH,aJ]
      rcases aF with hv0|hv1'
      ·rcases hδ01 with hδ0|hδ1
       ·by_cases ha_pos:1<=n.leading
        ·linarith only[b0,bi,hGH,am,aj,hw_eq,h2K,ao,ha_pos,hv0,hδ0,ak]
        ·have aK:n.leading=0:=by omega
         rcases aA with av|al'
         ·linarith only[b0,bi,hGH,am,aj,hw_eq,h2K,ao,aK,hv0,hδ0,av]
         ·have aS:w % 2=1:=by
           have hrodd:r % 2=1:=by dsimp only[r];omega
           have ba:H % 2=0:=by obtain ⟨q,hq⟩:=aN;omega
           have:w=2*H-r:=by linarith only[b0,bi,hw_eq,hGH,aK]
           omega
          have aT:=h2K_odd hδ0 aS
          have ao':8*H+2<=10*r:=by
           linarith only[b0,bi,aD,aT,hw_eq,hGH,aK,aJ]
          linarith only[b0,bi,hGH,am,aj,hw_eq,aT,ao',aK,hv0,hδ0,al']
       ·linarith only[b0,bi,hGH,am,aj,hw_eq,h2K,ao,aR,hv0,hδ1,ak,slo,aD,aJ]
      ·have ⟨hδ0,ha1,aB,_,_⟩:=hv1 hv1'
       have ao':8*H+14<=10*r:=by
        linarith only[aD,aB,hw_eq,hGH,ha1,aJ]
       linarith only[b0,bi,hGH,am,aj,hw_eq,aB,ao',ha1,hv1',hδ0,ak]
     ·have a_:6*H+4*r-4*w<=4*K:=by
       have b9:6*H<=H*b:=by nlinarith only[hb6,am]
       linarith only[b0,bi,b9,hb_eq,be]
      let t:=3*r-2*H
      have aq:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[b0,bi,hw_2r,hw_eq,hGH]
      have aG:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[b0,bi,h5w,hw_eq,hGH]
      have ht_ne0:t % 3≠0:=YRQ r H bl
      have ai:25*t-40*n.leading-5*e<=20*K+15*r-20*w-5*e:=by
       dsimp only[t];linarith only[b0,bi,a_,hw_eq,hGH]
      rcases aF with hv0|hv1'
      ·rcases hδ01 with hδ0|hδ1
       ·by_cases ht16:16<=t
        ·linarith only[b0,bi,aj,ai,aG,ht16,hv0,hδ0,aP,ak]
        ·rcases aA with av|al'
         ·have htev:t % 2=0:=by
           have hrev:r % 2=0:=by dsimp only[r];omega
           have ba:H % 2=0:=by obtain ⟨q,hq⟩:=aN;omega
           have:(3*r-2*H) % 2=0:=by omega
           exact this
          have ap:t=2\/t=4\/t=8\/t=10\/t=14:=by omega
          rcases ap with h' | h' | h' | h' | h'
          ·have ab:n.leading<=1:=by omega
           linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,av]
          ·have ab:n.leading<=2:=by omega
           linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,av]
          ·have ab:n.leading<=5:=by omega
           linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,av]
          ·have ab:n.leading<=6:=by omega
           linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,av]
          ·have ab:n.leading<=8:=by omega
           linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,av]
         ·by_cases ht5:5<=t
          ·linarith only[b0,bi,aj,ai,aG,ht5,hv0,hδ0,al']
          ·have ap:t=1\/t=2\/t=4:=by omega
           rcases ap with h' | h' | h'
           ·have ab:n.leading<=0:=by omega
            linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,al']
           ·have ab:n.leading<=1:=by omega
            linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,al']
           ·have ab:n.leading<=2:=by omega
            linarith only[b0,bi,aj,ai,h',ab,hv0,hδ0,al']
       ·have al':=hGpos_δ1 aH hδ1
        linarith only[b0,bi,aj,ai,aq,aG,aR,hv0,hδ1,al']
      ·have ⟨hδ0,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[b0,bi,aj,ai,aq,aG,ha1,hv1',hδ0,ak]
    ·have ⟨hc23,_⟩:=aZ hG2H
     let t:=3*r-2*G
     have aq:n.leading-δ+4*v<=t:=by
      dsimp[t];linarith only[b0,bi,hw_2r,hw_eq]
     have aG:5*n.leading<=3*t-2*e+5*δ+2:=by
      dsimp[t];linarith only[b0,bi,h5w,hw_eq]
     have par:(t-e)%2=0:=by
      dsimp[t,r,e]
      omega
     rcases aF with hv0|hv1'
     ·have cut : -12*δ<=5*t-6*n.leading-3*e:=by
       clear * - aq aG par aA hδ01 aR hv0
       clear_value t
       have cases:t<=1\/2<=t:=by omega
       rcases cases with ht|ht<;>rcases hδ01 with h|h<;>rcases aA with x|x<;>omega
      dsimp[t] at cut
      linarith only[b0,bi,cut,hc23,hw_eq,h2K,hv0,slo]
     ·have ⟨hδ0,_,aB,_,_⟩:=hv1 hv1'
      dsimp[t] at aq aG
      linarith only[b0,bi,hc23,hw_eq,aR,aB,aq,aG,hv1',hδ0,ak]
   ·linarith only[b0,bi,aj,hδ1,hv0,hw_r1,hK_m1,hr_le1,ak,slo]
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def u9x (degR zDen degK degU degY nLow nThree nOne:ℚ):Prop:=
 10*524288-10*degR+(15/2:ℚ)*zDen<=
  5*degK+(15/2:ℚ)*degU-(15/8:ℚ)*degY+25*nLow-25*nThree-5*nOne
private theorem a8 (i b v K d e w c:ℤ)
  (bi:b<=i) (iv:i+v<=1) (ev:2∣c)
  (row:44*v-50*i+4*b<=20*K+15*(2*d+e)-20*w-5*e+5*c) :
  50*v-50*i+10*b<=20*K+15*(2*d+e)-20*w-5*e+5*c:=by
 obtain ⟨k,rfl⟩:=ev
 omega
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma a9 (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem VU5
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (aK:xmE root=0) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9x degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (planeMap e)) ^ (2 ^ (j-2))≠0:=pow_ne_zero _ (lift _ (a9 _ en))
 have cn:C₄≠0:=fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have ratioN:upA A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz => ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
 have aj:∀ x:L,ord x root % 2=0:=
  (utr root rn).2.2.2.2.2.1 aK
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let sites:Finset L:=
  ((YKJ gV ∪ YKJ rV) ∪ (YKJ kV ∪ YKJ dV)) ∪
  (YKJ yV ∪ (uil D ∪ ui8 D))
 have aD:YKJ gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aB:YKJ rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have av:YKJ kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aA:YKJ dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aG:YKJ yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have ap:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have aw:ui8 D ⊆ sites:=by intro x hx;simp[sites,hx]
 have aC:∀ x∈sites,
   50*udQ D x-50*ucY D x+10*uem D x<=
    20*ord x kV+15*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-5*ord x yV +
    5*uf0 j J x:=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,aI⟩:=atSite.site_values
  rw[hδ_eq,aI]
  have ai:=uk9 j J Jn x
  have ak:=uk9 j e en x
  dsimp only at ai ak
  rw[← gPow] at ai
  rw[← dPow] at ak
  have ab:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr ai.2.1
  have aJ:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr ak.2.1
  have am:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have ab':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=ab
   dsimp only[H]
   rw[ai.2.2.1,mul_sub,Int.mul_ediv_cancel' ab']
  have aH:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have st:=ucl.u6G data
   ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ atSite pr
  have aR:2∣uf0 j J x:=by
   have hh:2∣H:=dvd_trans (by decide:(2:ℤ)∣16) (YRf j level).2.1
   rw[am]
   exact dvd_sub (dvd_trans hh ab) (dvd_mul_of_dvd_left hh _)
  apply a8 _ _ _ _ _ _ _ _ st.bi st.iv aR
  exact zzi pr j level (ord x root) (uf0 j J x)
   (uem D x) st.bn st.bi st.so ab aJ am aH (aj x)
 have ao:=Finset.sum_le_sum aC
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW gV sites aD,ucW rV sites aB,
  ucW kV sites av,ucW dV sites aA,
  ucW yV sites aG] at ao
 have aq:=uo9 D cap sites ap
 have al:=umP D sites
 have aF:=u09 A B j J e Jn en df gPow dPow sites
 obtain ⟨aS,aO,aP,aN,aM⟩:=utx data bn qn q2 width
 have aL :
   80*524288-80*xdc R+60*(B.den.natDegree:ℤ)<=
    40*xdc (udG p q r) +
    60*(xdc A.P+xdc B.next+((k3t (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((k3t (C A.eta) B.num B.den).natDegree:ℤ) +
    200*((D.n0+D.n1:ℕ):ℤ)-200*(D.n3:ℤ)-40*(D.n1:ℤ):=by
  rw[urE D sites aw,aq,aS,aP,aN] at ao
  linarith only[ao,al,aF,aO,aM]
 have hQ:=Int.cast_le (R:=ℚ).mpr aL
 push_cast at hQ
 unfold u9x
 push_cast
 linarith only[hQ]
