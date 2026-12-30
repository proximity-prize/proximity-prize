import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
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
 Finset.univ.filter fun i=>D.k i=2 /\ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 /\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0 \/
   (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0)
noncomputable def uo7 (D:ubN):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=2 /\ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 /\
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0 \/ (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0) /\
  (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0
noncomputable def u2S (D:ubN):Finset BinaryIRSProfile.Index:=
 Finset.univ.filter fun i=>D.k i=1 /\ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 /\
  (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4 /\
  (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 5=0
def uhd (i v r w g:ℤ):ℤ :=
 if g=0 then 0 else max 0 (2*r-w+2*i-4*v)
noncomputable def upo {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(x:L):ℤ :=
 uhd (ucY D x) (udQ D x)
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B))))
noncomputable def uqW {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : ℤ :=
 ∑ x∈terminalSupport (ext (planeMap (A.secondG B))),upo A B x
lemma uACI {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(S:Finset L)(b:terminalSupport (ext (planeMap (A.secondG B)))⊆S) :
  (∑ x∈S,upo A B x)=uqW A B:=by
 symm
 apply Finset.sum_subset b;intro x _ hx;let g:=ext (planeMap (A.secondG B));have e:=ucW g (insert x (terminalSupport g)) (Finset.subset_insert _ _);rw[Finset.sum_insert hx,ucW g _ (Finset.Subset.refl _)] at e;have a:ord x g=0:=by omega
 unfold upo uhd;exact if_pos a
noncomputable def terminalCoordinates {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(r:K[X]):ℕ->ℚ
 | 0=>1
 | 1=>((D.W_F:ℤ)-5242874:ℤ)
 | 2=>D.W_F
 | 3=>((D.n0+D.n1:ℕ):ℤ)
 | 4=>D.n0
 | 5=>D.n1
 | 6=>D.n3
 | 7=>(Finset.univ.filter fun i:BinaryIRSProfile.Index=>D.k i=2 /\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card
 | 8=>((D.gj 2).natDegree:ℤ)
 | 9=>(((D.gj 1).natDegree:ℤ)-2097152:ℤ)
 | 10=>spatialDegree (udG p q r)
 | 11=>spatialDegree (planeMap q*ud5 s q r)
 | 12=>((max 0 (spatialDegree (planeValue s)-wY):ℤ):ℚ)
 | 13=>spatialDegree (rationalOdd (udN D))
 | 14=>spatialDegree R
 | 15=>spatialDegree A.layer.next
 | 16=>(A.layer.den.natDegree:ℤ)
 | 17=>spatialDegree A.P
 | 18=>spatialDegree (rationalOdd A.layer.next)
 | 19=>spatialDegree B.next
 | 20=>(urW D).card
 | 22=>(u2S D).card
 | 23=>(uqW A B:ℤ)
 | 24=>(uo7 D).card
 | 25=>(uiU.spots D).card
 | _=>0
noncomputable def terminalCost {D:ubN}(s:ubh D)(p q r:K[X]):E :=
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
lemma uA9r (data:A.TerminalData B r)(b:D.gj 1≠0)(f:q≠0)(p0:s.P0≠0)(c:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402) :
  TerminalHighDegrees (terminalCoordinates A B r)
   (spatialDegree (planeMap (A.secondG B))) (spatialDegree (A.terminalD B))
   (spatialDegree A.terminalK) (spatialDegree (terminalCost s p q r))
   (spatialDegree (A.terminalV B)) (spatialDegree data.S)
   (spatialDegree (planeMap (alphaY (C A.eta) B.num B.den))):=by
 let x:=terminalCoordinates A B r;have l:=(A.uln B b width).2;have h:=congrArg spatialDegree B.odd_eq;have i:=plane_ne B.den_ne
 rw[uc8 B.next_ne (pow_ne_zero 2 i),udA i,
  spatialDegree_algebraMap] at h
 have g:(spatialDegree (planeMap (A.secondG B)):ℚ)=524288+(x 18-x 19)/2:=by
  rw[spatialDegree_algebraMap,l]
  change ((524288+B.den.natDegree:ℕ):ℚ)=524288+
   ((spatialDegree (rationalOdd A.layer.next):ℚ)-(spatialDegree B.next:ℚ))/2
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) h
  push_cast at e
  push_cast
  linarith only[e]
 obtain ⟨_,dd,kk⟩:=data.signed_degree_rows b f c width
 have d:(spatialDegree (A.terminalD B):ℚ)=(x 17+x 19)/2:=by
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) dd
  push_cast at e
  change (spatialDegree (A.terminalD B):ℚ)=
   ((spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ))/2
  linarith only[e]
 have k:(spatialDegree A.terminalK:ℚ)=x 10/2:=by
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) kk
  push_cast at e
  change (spatialDegree A.terminalK:ℚ)=(spatialDegree (udG p q r):ℚ)/2;linarith only[e]
 have on:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq];exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (plane_ne A.layer.den_ne))
 have un:=ukT s p0 q r c m
 have j:(spatialDegree (terminalCost s p q r):ℚ)=1048576+x 13-x 11-x 10:=by
  have u:=uc8 (plane_ne f) un;rw[spatialDegree_algebraMap,utm b q f c width on] at u;unfold terminalCost;rw[inv_eq_one_div,ufz one_ne_zero (mul_ne_zero un data.det_ne),uc8 un data.det_ne];have one:spatialDegree (1:E)=0:=by simp[spatialDegree]
  rw[one];have z:=congrArg (fun a:ℤ=>(a:ℚ)) u
  push_cast at z ⊢
  change (0:ℚ)-((spatialDegree (ud5 s q r):ℚ)+
   (spatialDegree (udG p q r):ℚ))=
   1048576+(spatialDegree (rationalOdd (udN D)):ℚ)-
    (spatialDegree (planeMap q*ud5 s q r):ℚ)-
    (spatialDegree (udG p q r):ℚ)
  linarith only[z]
 have v:(spatialDegree (A.terminalV B):ℚ)=x 10/2-(x 17+x 19):=by
  unfold NativeAlphaData.terminalV;rw[ufz data.root_ne (pow_ne_zero 2 data.den_ne),udA data.den_ne]
  push_cast
  linarith only[k,d]
 have o:(spatialDegree data.S:ℚ)=x 10+x 14-(524288+(x 18-x 19)/2):=by
  have ee:=(data.direction_degrees b width).2;have e:=congrArg (fun n:ℤ=>(n:ℚ)) ee
  push_cast at e
  change (spatialDegree data.S:ℚ)=(spatialDegree (udG p q r):ℚ)+
   (spatialDegree R:ℚ)-(524288+
   ((spatialDegree (rationalOdd A.layer.next):ℚ)-(spatialDegree B.next:ℚ))/2)
  linarith only[e]
 have yd:(spatialDegree (planeMap (alphaY (C A.eta) B.num B.den)):ℚ)=x 15-2*x 19:=by
  rw[spatialDegree_algebraMap]
  change ((alphaY (C A.eta) B.num B.den).natDegree:ℚ)=
   (spatialDegree A.layer.next:ℚ)-2*(spatialDegree B.next:ℚ)
  have e:=congrArg (fun n:ℤ=>(n:ℚ)) (A.uAlc B)
  push_cast at e
  linarith only[e]
 exact ⟨g,d,k,j,v,o,yd⟩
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
 width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402
 cap:∀ i,D.k i<=3
 primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
lemma uAjE (x:L) :
  uem D x <= ucY D x:=by unfold uem ucY;by_cases h:x∈ui8 D;{obtain ⟨i,hi,hx⟩:=Finset.mem_map.mp h;have a:D.k i=1:=(Finset.mem_filter.mp hi).2;rw[ite_eq_left h,ite_eq_left];exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩};{rw[ite_eq_right h];split<;>decide}
lemma u6G (data:A.TerminalData B r)(b:NativeInputs A r)
  {x:L} {a:TerminalSiteKind}(i:TerminalSiteAt D x a)
  {m:ℤ}(c:TerminalPointRows a (data.pointNumbers x m)) :
  let n:=data.pointNumbers x m
  ugh.Site a.lowAllowance (uem D x) a.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection):=by
 dsimp only;obtain ⟨_,hi,hv⟩:=i.site_values;have d:=uAjE (D:=D) x;rw[hi] at d;have j:0<=uem D x:=by unfold uem;split<;>decide
 have h:=data.S_order_lower A B b.p0 b.bn b.qn b.p2 b.q2 b.r2
  b.Tn b.norm b.cap b.primitive x
 rw[hi,hv] at h;let n:=data.pointNumbers x m;change TerminalPointRows a n at c
 change ugh.Site a.lowAllowance (uem D x) a.threeCredit n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
 change 4*a.threeCredit-3*a.lowAllowance+uem D x<=n.resultantDirection at h;obtain ⟨hr,_,hk,_,_,_,hi01,hv01,_,_⟩:=uod c
 have l:a.lowAllowance+a.threeCredit<=1:=by
  cases a<;>decide
 have s:=c.second_source_simple
 have q:0<=2*n.terminalDenominator+n.finalSource:=by
  by_cases e:n.secondNumerator=0
  .exact (ul6 c e).2.1
  have f:0<n.secondNumerator:=lt_of_le_of_ne c.second_numerator_nonneg (Ne.symm e)
  by_cases g:n.crossPolynomial<n.secondNumerator
  .exact (ukb c f g).2.2.1
  .have o:=(unb c f (le_of_not_gt g)).2.1
   have p:a.lowAllowance<=1:=by omega
   have k:1<=n.secondNumerator:=by omega
   linarith only[o,p,k]
 refine ⟨by omega,d,j,by omega,l,by omega,by omega,by omega,q,hk,?_⟩
 have v:=c.S_eq;have t:=c.det_eq;omega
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
lemma uqq :
  (B.den.natDegree:ℚ)=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
 have h:=congrArg spatialDegree B.odd_eq;have a:=plane_ne B.den_ne;rw[uc8 B.next_ne (pow_ne_zero 2 a),udA a,spatialDegree_algebraMap] at h;have b:=congrArg (fun i:ℤ=>(i:ℚ)) h
 push_cast at b
 change (B.den.natDegree:ℚ) =
  ((spatialDegree (rationalOdd A.layer.next):ℚ)-(spatialDegree B.next:ℚ))/2
 linarith only[b]
lemma umx :
  ((alphaY (C A.eta) B.num B.den).natDegree:ℚ)=yDegree (terminalCoordinates A B r):=by
 have e:=congrArg (fun i:ℤ=>(i:ℚ)) (A.uAlc B)
 push_cast at e
 change ((alphaY (C A.eta) B.num B.den).natDegree:ℚ) =
  (spatialDegree A.layer.next:ℚ)-2*(spatialDegree B.next:ℚ)
 linarith only[e]
lemma u5t :
  (spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+yDegree (terminalCoordinates A B r) =
   uDegree (terminalCoordinates A B r):=by let x:=terminalCoordinates A B r;change x 17+x 19+(x 15-2*x 19)=x 17+x 15-x 19;ring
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
lemma u7r (data:A.TerminalData B r)(au:NativeInputs A r) :
  DegreeRows (terminalCoordinates A B r):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=au
 have On:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq];exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
 let t:ℤ:=(D.W_F:ℤ)-5242874;let a:ℤ:=(D.gj 2).natDegree;let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152;let l:=udG p q r;let k:=spatialDegree l;let E₀:=planeMap q*ud5 s q r;let e:=spatialDegree E₀;let ε:=max 0 (spatialDegree (planeValue s)-wY);let φ:=spatialDegree (rationalOdd (udN D));let ρ:=spatialDegree R;let d₁:=spatialDegree A.layer.next;let dy:ℤ:=A.layer.den.natDegree;let c:=spatialDegree A.P;let d₂:=spatialDegree B.next;let d:=spatialDegree (rationalOdd A.layer.next);let x:=terminalCoordinates A B r;have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
 have y:=utm bn q qn q2 width On;have kN:l≠0:=data.det_ne
 have al:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2;change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u;change (q.natDegree:ℤ)=1048576+φ at y;unfold t;omega
 have aB:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2;change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h;unfold t;omega
 have v:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq;have g:=plane_ne A.layer.den_ne;rw[uc8 A.layer.next_ne (pow_ne_zero _ g),udA g,spatialDegree_algebraMap] at eq;exact eq
 have ax:a<= t:=by
  have e:=D.uh3 2;change (D.gj 2).natDegree<= D.W_F+1-5242875 at e;unfold a t;omega
 have az:h+2<= t:=by
  have e:=D.uh3 1;change (D.gj 1).natDegree<= D.W_F+1-3145725 at e;unfold h t;omega
 have am:terminalSmall.uhg x:=by change (0:ℚ)<= D.n0;positivity
 have ao:terminalSmall.uhV x:=by change (0:ℚ)<= D.n1;positivity
 have ap:terminalSmall.uhZ x:=by change (0:ℚ)<= D.n3;positivity
 have ar:terminalSmall.uhl x:=by change (a:ℚ)<=(t:ℚ);exact_mod_cast ax
 have ad:terminalSmall.uhW x:=by change (h:ℚ)+2<=(t:ℚ);exact_mod_cast az
 have aq:terminalSmall.uhN x:=by
  change (0:ℚ)<=(ε:ℚ);exact_mod_cast (le_max_left (0:ℤ) (spatialDegree (planeValue s)-wY))
 have ae:terminalSmall.uhP x:=by
  change (k:ℚ)+(ε:ℚ)+5<=2*(t:ℚ);exact_mod_cast aB
 have af:terminalSmall.uhX x:=by
  change 2*(φ:ℚ)+(ε:ℚ)+3<=2*(t:ℚ);exact_mod_cast al
 have ag:terminalSmall.uhh x:=by
  change (φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ);exact_mod_cast v
 have Pn:A.P≠0:=by
  intro z;have eq:=A.cross_eq B;rw[z] at eq;exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have m:R≠0:=data.R_ne;have o:=uA9r data bn qn p0 q2 r2 width;have j:=o.degree_S;change (spatialDegree data.S:ℚ)=(k:ℚ)+(ρ:ℚ)-(524288+((d:ℚ)-(d₂:ℚ))/2) at j
 have ah:terminalSmall.uhY x:=by
  change (d₂:ℚ)<=(d:ℚ);have eq:=congrArg spatialDegree B.odd_eq;have g:=plane_ne B.den_ne
  rw[uc8 B.next_ne (pow_ne_zero _ g),udA g,
   spatialDegree_algebraMap] at eq
  have av:d₂<= d:=by
   change d=d₂+2*(B.den.natDegree:ℤ) at eq;omega
  exact_mod_cast av
 have ai:terminalSmall.uhi x:=by
  change 2*(c:ℚ)+(d₁:ℚ)+1<=(a:ℚ)+(h:ℚ);have b:=A.uAeb bn Pn;have aA:2*c+d₁+1<= a+h:=by unfold a h c d₁;linarith only[b]
  exact_mod_cast aA
 have aj:terminalSmall.uhj x:=by
  change (e:ℚ)=2*(d₁:ℚ)+2*(dy:ℚ)+(c:ℚ)+(-(d:ℚ))+2*(ρ:ℚ);have b:=(data.signed_degree_rows bn qn q2 width).1;have z:=congrArg (fun n:ℤ=>(n:ℚ)) b
  push_cast at z
  change (e:ℚ)=1048576+(φ:ℚ)+(d₁:ℚ)+(c:ℚ)-(d₂:ℚ)+
   2*(spatialDegree data.S:ℚ)-2*(k:ℚ) at z
  have aC:(φ:ℚ)=(d₁:ℚ)+2*(dy:ℚ):=by exact_mod_cast v
  linarith only[z,j,aC]
 have ak:terminalSmall.uhk x:=by
  change (a:ℚ)+((d₁:ℚ)-2*(d₂:ℚ))+4*((k:ℚ)+(ρ:ℚ)-(524288+((d:ℚ)-(d₂:ℚ))/2))+
   2097176<=9*(t:ℚ)
  have b:=Int.cast_le (R:=ℚ).mpr (data.resultant_degree_cap p2 q2 r2)
  push_cast at b
  have tQ:(t:ℚ)=(D.W_F:ℚ)-5242874:=by unfold t;push_cast;rfl
  rw[tQ];have b':((D.gj 2).natDegree:ℚ)+(d₁:ℚ)-2*(d₂:ℚ)+4*(spatialDegree data.S:ℚ)+2097176<=9*((D.W_F:ℚ)-5242874):=b;have aQ:(a:ℚ)=((D.gj 2).natDegree:ℚ):=Int.cast_natCast _;rw[aQ];linarith only[b',j]
 have plane:terminalSmall.FirstPlaneUpper x:=by
  have f:=A.uAec bn qn Pn m p2 q2 width On;rcases f with f|f
  .left
   change (c:ℚ)+(ρ:ℚ)<=(dy:ℚ)+(t:ℚ)/2+(-(2:ℚ));have h:2*(c+ρ)<=2*dy+t-4:=f;have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  .right
   change (c:ℚ)+(ρ:ℚ)<=(dy:ℚ)+((h:ℚ)+(t:ℚ)-(φ:ℚ))/2+(-((ε:ℚ)/4))+(-(7/4:ℚ));have z:4*(c+ρ)<=4*dy+2*(h+t-φ)-ε-7:=f;have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 have ac:terminalSmall.ShiftedUpper x:=by
  have aD:=uAGm s r r2;have i:=ukT s p0 q r q2 r2;have h:=uAGp s q r qn i y aD;rcases h with first|second
  .left
   change (e:ℚ)<=(φ:ℚ)+(t:ℚ)-4;have h:e<=φ+t-4:=first;exact_mod_cast h
  .right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2;exact_mod_cast second
 have aw:terminalSmall.PolarUpper x:=by
  have i:=ukT s p0 q r q2 r2;have EN:E₀≠0:=mul_ne_zero (plane_ne qn) i;let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4;have aa:=plane_ne (C_ne_zero.mpr ue4.2.1);have an:=plane_ne D.ucc;have ab:E₀=l+b:=utn s p q r p2 q2 r2 R T norm
  have ay:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero aa (pow_ne_zero _ an)) (pow_ne_zero _ m),
    uc8 aa (pow_ne_zero _ an),udA an,udA m,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (ab ▸ EN);rw[<-ab,ay] at hd;have h:=le_max_iff.mp hd;rcases h with h|h
  .left
   change (e:ℚ)<=(k:ℚ);exact_mod_cast h
  .right
   change (e:ℚ)<=2*(a:ℚ)+4*(ρ:ℚ);exact_mod_cast h
 have odd:2*x 18+1<=x 15:=by
  change 2*(spatialDegree (rationalOdd A.layer.next):ℚ)+1<=(spatialDegree A.layer.next:ℚ);exact_mod_cast u5M _ A.nextOdd_ne
 have sr:sRow x:=by
  have z:=NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive;have hz:=Int.cast_le (R:=ℚ).mpr z
  push_cast at hz
  unfold sRow qDegree
  change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ) <=
   x 10+x 14-(524288+(x 18-x 19)/2)
  linarith only[hz,o.degree_S]
 exact ⟨am,ao,ap,aq,ar,ad,ae,af,ag,
  ah,ai,aj,ak,odd,plane,ac,aw,sr⟩
private lemma uDGu {F:Type*} [Field F](a:F[X])(b:a≠0) :
  (uby.denominator a).natDegree<=a.natDegree:=by
 let g:=EuclideanDomain.gcd a a.derivative;have c:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have e:g≠0:=by
  intro z;exact b (by rwa[z,zero_dvd_iff] at c)
 have d:g*uby.denominator a=a :=
  EuclideanDomain.mul_div_cancel' e c
 exact natDegree_le_of_dvd ⟨g,d.symm.trans (mul_comm _ _)⟩ b
lemma uAHe :
  ((uby.denominator (D.gj 2)).natDegree:ℚ)<=terminalCoordinates A B r 8:=by
 change ((uby.denominator (D.gj 2)).natDegree:ℚ) <=
  (((D.gj 2).natDegree:ℤ):ℚ)
 rw[Int.cast_natCast];exact Nat.cast_le.mpr (uDGu _ D.ucc)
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
lemma uCTj {p:TerminalSiteKind} {n:TerminalPointNumbers}(f:TerminalPointRows p n)(j:ℕ)(hj:4<=j)(b c y:ℤ)(d:0<=y)(a:y<=p.lowAllowance)(af:4*p.threeCredit-3*p.lowAllowance+y<=2*n.determinantRoot-
   (n.secondNumerator-n.firstDirection)) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=p.lowAllowance
  let v:=p.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G -> H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  b % 2=0 ->
  44*v-50*δ+4*y<=20*K+15*r-20*w-5*e+5*c:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
 change 4*v-3*δ+y<=2*K-w at af
 change y<=δ at a
 obtain ⟨hH16,hH16d,hH3,_⟩:=H_properties j hj
 obtain ⟨hc0,hG_cases,hG_2H⟩:=unj H G c hH16 f.second_numerator_nonneg hGdiv hc
 obtain ⟨hr_eq,hθ0,hK_lo,hshift,hshift_gt,he1,hδ01,hv01,hv1,hGpos_δ1⟩:=uod f
 have l:e=0\/e=1:=f.second_source_simple
 have ap:0<=e:=by rcases l with h' | h'<;>linarith only[d,a,h']
 have k:e<=1:=by rcases l with h' | h'<;>linarith only[d,a,h']
 have ae:0<=n.leading:=f.leading_nonneg
 have aA:0<=δ:=by rcases hδ01 with h' | h'<;>linarith only[d,a,h']
 rcases hG_cases with hG0 | hG_pos_cases
 ·
  obtain ⟨ho0,hr0,hδ1_e0,hw_le,_,hv1_A⟩:=ul6 f hG0
  rcases hv01 with hv0 | hv1'
  .rcases hδ01 with hδ0 | hδ1
   .rcases l with he0 | he1'
    .linarith only[d,a,hc0,hshift,hw_le,hr0,hv0,hδ0,he0]
    .have aa:=he1 hδ0 he1'
     have aj:1<=n.wronskianOrder:=by
      have:=f.wronskian;have:=f.first_numerator_nonneg
      have:=f.second_factor;omega
     by_cases z:2*w>r
     .have ak:=hshift_gt (by linarith only[d,a,z,hδ0])
      linarith only[d,a,hc0,ak,hw_le,aa,aj,hv0,hδ0,he1']
     .linarith only[d,a,hc0,hshift,z,aa,hv0,hδ0,he1']
   .have he0:=hδ1_e0 hδ1
    linarith only[d,a,hc0,hshift,hw_le,hr0,hv0,hδ1,he0]
  .obtain ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
   obtain ⟨hr2,hwle0,_⟩:=hv1_A hv1'
   linarith only[d,a,hc0,h2Kw,hr2,hwle0,hv1',hδ0,k]
 ·
  have hGpos:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[d,a,h',hH16]
  have am:n.secondDenominator=0:=by rcases f.coprime_second with h' | h'<;>omega
  by_cases s:w <= r
  ·
   rcases hv01 with hv0 | hv1'
   .rcases hδ01 with hδ0 | hδ1
    .rcases l with he0 | he1'
     .linarith only[d,a,hc0,hshift,s,hv0,hδ0,he0]
     .have aa:=he1 hδ0 he1'
      have aj:1<=n.wronskianOrder:=by
       have:=f.wronskian;have:=f.first_numerator_nonneg
       have:=f.uiX;have:=f.second_factor;omega
      by_cases z:2*w>r
      .have ak:=hshift_gt (by linarith only[d,a,z,hδ0])
       linarith only[d,a,hc0,ak,s,aa,aj,hv0,hδ0,he1']
      .linarith only[d,a,hc0,hshift,z,aa,hv0,hδ0,he1']
    .linarith only[d,a,hc0,hshift,s,hv0,hδ1,k]
   .obtain ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
    have hr2:2 <= r:=by
     by_cases hC:n.crossPolynomial<G
     .exact (ukb f hGpos hC).2.2.2.2 hv1'
     .push Not at hC
      have aw:=(unb f hGpos hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[d,a,aw,h',hH16,hδ0]
    linarith only[d,a,hc0,h2Kw,s,hr2,hv1',hδ0,k]
  ·
   push Not at s
   have aD:16<=G:=by rcases hG_pos_cases with h' | h'<;>linarith only[d,a,h',hH16]
   obtain ⟨hC,huC,hθr,hr0,hmain_or_corner⟩:=uwK f (by omega) s
   rcases hmain_or_corner with ⟨hw_eq,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩ |
     ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,_,_⟩
   .rcases hG_pos_cases with hGH | hG2H
    ·
     have an:b<=4\/6<=b:=by omega
     rcases an with hb4 | hb6
     .have ab:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[d,a,hb_eq,am,hw_eq,hGH]
      have ac:H*b<=4*H:=by nlinarith only[hb4,hH16]
      have ai:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[d,a,ab,h2K,hw_eq,hGH,ac]
      rcases hv01 with hv0 | hv1'
      .rcases hδ01 with hδ0 | hδ1
       .by_cases ao:1<=n.leading
        .linarith only[d,a,hGH,hH16,hc0,hw_eq,h2K,ai,ao,hv0,hδ0,k]
        .have ad:n.leading=0:=by omega
         rcases l with he0 | he1'
         .linarith only[d,a,hGH,hH16,hc0,hw_eq,h2K,ai,ad,hv0,hδ0,he0]
         .have aq:w % 2=1:=by
           have aC:r % 2=1:=by dsimp only[r];omega
           have av:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:w=2*H-r:=by linarith only[d,a,hw_eq,hGH,ad]
           omega
          have al:=h2K_odd hδ0 aq
          have ah:8*H+2<=10*r:=by
           linarith only[d,a,ab,al,hw_eq,hGH,ad,ac]
          linarith only[d,a,hGH,hH16,hc0,hw_eq,al,ah,ad,hv0,hδ0,he1']
       .linarith only[d,a,hGH,hH16,hc0,hw_eq,h2K,ai,ae,hv0,hδ1,k,af,ab,ac]
      .have ⟨hδ0,ha1,h2Kw,_,_⟩:=hv1 hv1'
       have ah:8*H+14<=10*r:=by
        linarith only[ab,h2Kw,hw_eq,hGH,ha1,ac]
       linarith only[d,a,hGH,hH16,hc0,hw_eq,h2Kw,ah,ha1,hv1',hδ0,k]
     .have ar:6*H+4*r-4*w<=4*K:=by
       have au:6*H<=H*b:=by nlinarith only[hb6,hH16]
       linarith only[d,a,au,hb_eq,am]
      let t:=3*r-2*H
      have o:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[d,a,hw_2r,hw_eq,hGH]
      have m:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[d,a,h5w,hw_eq,hGH]
      have aB:t % 3≠0:=uBOg r H hH3
      have i:25*t-40*n.leading-5*e<=20*K+15*r-20*w-5*e:=by
       dsimp only[t];linarith only[d,a,ar,hw_eq,hGH]
      rcases hv01 with hv0 | hv1'
      .rcases hδ01 with hδ0 | hδ1
       .by_cases ax:16<=t
        .linarith only[d,a,hc0,i,m,ax,hv0,hδ0,ap,k]
        .rcases l with he0 | he1'
         .have aF:t % 2=0:=by
           have aE:r % 2=0:=by dsimp only[r];omega
           have av:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:(3*r-2*H) % 2=0:=by omega
           exact this
          have ag:t=2\/t=4\/t=8\/t=10\/t=14:=by omega
          rcases ag with h' | h' | h' | h' | h'
          .have g:n.leading<=1:=by omega
           linarith only[d,a,hc0,i,h',g,hv0,hδ0,he0]
          .have g:n.leading<=2:=by omega
           linarith only[d,a,hc0,i,h',g,hv0,hδ0,he0]
          .have g:n.leading<=5:=by omega
           linarith only[d,a,hc0,i,h',g,hv0,hδ0,he0]
          .have g:n.leading<=6:=by omega
           linarith only[d,a,hc0,i,h',g,hv0,hδ0,he0]
          .have g:n.leading<=8:=by omega
           linarith only[d,a,hc0,i,h',g,hv0,hδ0,he0]
         .by_cases ay:5<=t
          .linarith only[d,a,hc0,i,m,ay,hv0,hδ0,he1']
          .have ag:t=1\/t=2\/t=4:=by omega
           rcases ag with h' | h' | h'
           .have g:n.leading<=0:=by omega
            linarith only[d,a,hc0,i,h',g,hv0,hδ0,he1']
           .have g:n.leading<=1:=by omega
            linarith only[d,a,hc0,i,h',g,hv0,hδ0,he1']
           .have g:n.leading<=2:=by omega
            linarith only[d,a,hc0,i,h',g,hv0,hδ0,he1']
       .have he1':=hGpos_δ1 hGpos hδ1
        linarith only[d,a,hc0,i,o,m,ae,hv0,hδ1,he1']
      .have ⟨hδ0,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[d,a,hc0,i,o,m,ha1,hv1',hδ0,k]
    .have ⟨hc23,_⟩:=hG_2H hG2H
     let t:=3*r-2*G
     have o:n.leading-δ+4*v<=t:=by
      dsimp[t];linarith only[d,a,hw_2r,hw_eq]
     have m:5*n.leading<=3*t-2*e+5*δ+2:=by
      dsimp[t];linarith only[d,a,h5w,hw_eq]
     have az:(t-e)%2=0:=by
      dsimp[t,r,e]
      omega
     rcases hv01 with hv0 | hv1'
     .have cut : -12*δ<=5*t-6*n.leading-3*e:=by
       clear*-o m az l hδ01 ae hv0
       clear_value t
       have cases:t<=1\/2<= t:=by omega
       rcases cases with ht|ht<;>rcases hδ01 with h|h<;>rcases l with x|x<;>omega
      dsimp[t] at cut
      linarith only[d,a,cut,hc23,hw_eq,h2K,hv0,af]
     .have ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
      dsimp[t] at o m
      linarith only[d,a,hc23,hw_eq,ae,h2Kw,o,m,hv1',hδ0,k]
   .linarith only[d,a,hc0,hδ1,hv0,hw_r1,hK_m1,hr_le1,k,af]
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
def u9x (c h b d e f a g:ℚ):Prop :=
 10*524288-10*c+(15/2:ℚ)*h <=
  5*b+(15/2:ℚ)*d-(15/8:ℚ)*e+25*f-25*a-5*g
private lemma uDig (i b v K d e w c:ℤ)(g:b <= i)(h:i+v<=1)(a:2∣c)(f:44*v-50*i+4*b<=20*K+15*(2*d+e)-20*w-5*e+5*c) :
  50*v-50*i+10*b<=20*K+15*(2*d+e)-20*w-5*e+5*c:=by obtain ⟨k,rfl⟩:=a;omega
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma uCb2 (f:K[X])(h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma uA9s
  (data:A.TerminalData B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(p2:p ^ 2=(D.gj 2*D.gj 0).derivative)(q2:q ^ 2=(D.gj 2*D.gj 1).derivative)(r2:r ^ 2=(D.gj 1*D.gj 0).derivative)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap:∀ i,D.k i<=3)(ae:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(j:ℕ)(ab:4<=j)(J e:K[X])(Jn:J≠0)(n:e≠0)(df:(J*e).derivative≠0)(aj:A.secondG B=J ^ (2 ^ j))(ac:B.den=e ^ (2 ^ j))(c b:EL)(ah:c ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))(af:upA A B j e c=b ^ (2 ^ (j-4)))(aH:rationalDerivative b=0) :
  let aE:ℚ:=spatialDegree R;let aJ:ℚ:=(B.den.natDegree:ℤ);let aD:ℚ:=spatialDegree (udG p q r);let ai:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ);let aF:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+ai;let aI:ℚ:=((D.n0+D.n1:ℕ):ℤ);let az:ℚ:=(D.n3:ℤ)
  u9x aE aJ aD aF ai aI az ((D.n1:ℤ):ℚ):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ);have d (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn;have Dn:=d _ data.den_ne;have Vn:=d _ data.terminalV_ne;have Sn:=d _ data.S_ne;have Yn:=d _ (A.ulL B);have zn:(ext (planeMap e)) ^ (2 ^ (j-2))≠0:=pow_ne_zero _ (d _ (uCb2 _ n))
 have cn:c≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- ah,z,zero_pow (by decide)])
 have aA:upA A B j e c≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn;have rn:b≠0:=fun hz=>aA (by rw[af,hz,zero_pow (by positivity)])
 have ak:∀ x:L,ord x b % 2=0 :=
  (utr b rn).2.2.2.2.2.1 aH
 let o:=ext (planeMap (A.secondG B));let v:=ext R;let t:=ext A.terminalK;let l:=ext (A.terminalD B);let g:=ext (A.terminalY B)
 let a:Finset L :=
  ((terminalSupport o ∪ terminalSupport v) ∪ (terminalSupport t ∪ terminalSupport l)) ∪
  (terminalSupport g ∪ (uil D ∪ ui8 D))
 have au:terminalSupport o ⊆ a:=by intro x hx;simp[a,hx]
 have ax:terminalSupport v ⊆ a:=by intro x hx;simp[a,hx]
 have av:terminalSupport t ⊆ a:=by intro x hx;simp[a,hx]
 have ar:terminalSupport l ⊆ a:=by intro x hx;simp[a,hx]
 have ay:terminalSupport g ⊆ a:=by intro x hx;simp[a,hx]
 have am:uil D ⊆ a:=by intro x hx;simp[a,hx]
 have aw:ui8 D ⊆ a:=by intro x hx;simp[a,hx]
 have aq:∀ x∈a,
   50*udQ D x-50*ucY D x+10*uem D x <=
    20*ord x t+15*(2*ord x l+ord x g) -
    20*(ord x o-ord x v)-5*ord x g +
    5*uf0 j J x:=by
  intro x _;obtain ⟨kind,atSite⟩:=ujT D cap x;obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap ae x atSite;obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values;rw[hδ_eq,hv_eq];have h:=uk9 j J Jn x;have aa:=uk9 j e n x;dsimp only at h aa;rw[<- aj] at h;rw[<- ac] at aa
  have y:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr h.2.1
  have aC:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr aa.2.1
  have ag:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have ao:((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=y;dsimp only[H];rw[h.2.2.1,mul_sub,Int.mul_ediv_cancel' ao]
  have aB:=u1K data j ab e n ac c b ah af rn x m pr
  have f:=ucl.u6G data
   ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,ae⟩ atSite pr
  have aK:2∣uf0 j J x:=by
   have hh:2∣H:=dvd_trans (by decide:(2:ℤ)∣16) (H_properties j ab).2.1
   rw[ag];exact dvd_sub (dvd_trans hh y) (dvd_mul_of_dvd_left hh _)
  apply uDig _ _ _ _ _ _ _ _ f.bi f.iv aK
  exact uCTj pr j ab (ord x b) (uf0 j J x)
   (uem D x) f.bn f.bi f.so y aC ag aB (ak x)
 have ad:=Finset.sum_le_sum aq
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  ucW o a au,ucW v a ax,
  ucW t a av,ucW l a ar,
  ucW g a ay] at ad
 have an:=uo9 D cap a am;have al:=umP D a;have ap:=u09 A B j J e Jn n df aj ac a;obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have aG :
   80*524288-80*spatialDegree R+60*(B.den.natDegree:ℤ) <=
    40*spatialDegree (udG p q r) +
    60*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
    200*((D.n0+D.n1:ℕ):ℤ)-200*(D.n3:ℤ)-40*(D.n1:ℤ):=by
  rw[urE D a aw,an,hdG,hdY,hdR] at ad;linarith only[ad,al,ap,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr aG
 push_cast at hQ
 unfold u9x
 push_cast
 linarith only[hQ]
