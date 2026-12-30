import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import Mathlib.Data.Nat.Find
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:Ndom≠0:=fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega
private lemma u41 (x:L)(γ:K)(γn:γ≠0)(d source a:K[X])(g:source.Separable)(n:a≠0)(m:Ndom*d^4=(C γ)^4*source+a^4)(c:ord x (ext (planeMap Ndom))=1):
  ord x (ext (planeMap source))=(if 0<ord x (ext (planeMap a)) then 1 else 0):=by
 let μ:=jK γ;let yy:=(source.map jK).eval x;let i:=(a.map jK).eval x;have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have s:(Ndom.map jK).rootMultiplicity x=1:=by
  rw[ucj] at c;exact_mod_cast c
 have j:(Ndom.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=> (p.map jK).eval x) m
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,j,zero_mul] at h
 change 0=μ^4*yy+i^4 at h;have r:=rootMultiplicity_le_one_of_separable (g.map (f:=jK)) x;have o:=(g.map (f:=jK)).ne_zero;have k:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n;rw[ucj,ucj]
 by_cases z:i=0
 .have b:yy=0:=(mul_eq_zero.mp (by simpa only[z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have q:=(rootMultiplicity_pos o).mpr b;have l:=(rootMultiplicity_pos k).mpr z;rw[if_pos (by exact_mod_cast l)]
  omega
 .have b:yy≠0:=fun e=> pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero b,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
lemma uA9d {D:ubN}(s:ubh D)(y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by rw[(unF s).1,uuk];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow];exact (u5G _ _ _ _ _).symm
lemma uAil {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(n:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(data:A.TerminalData B r)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(av: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (y:K)(e m:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)));let h:=ord x (ext (planeMap (D.gj 1)))-e;let o:=ord x (ext A.layer.next);let g:=ord x (ext (planeMap A.G));let g₁:=ord x (ext (planeMap (A.secondG B)));let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)));let ad:=ord x (ext (planeMap A.Y));let i:=ucY D x;let θ:=ord x (ext (planeMap q));let ρ:=ord x (ext R);let k:=ord x (ext (udG p q r));let loss:=-ord x (ext (ud5 s q r));let ak:=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h));let V:=ext (planeValue s+planeMap (C y));let cY:=ext (planeMap (D.f1.eval (C y)))
   ((e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) /\
   ord x (ext (planeMap Ndom))=e /\
   0<= a /\ -i<= h /\ -i<= o/\a+h=2*o+ad/\θ=o+2*g /\
   0<= m/\m+4*udQ D x<=2*θ/\2*((m+1)/2)-2*i+4*udQ D x<= k /\
   loss<= max 0 (2*m-θ)+2*i /\
   (V=0\/e-i-m<= ord x V)/\(0< m-> V≠0/\ord x V=e-i-m) /\
   (cY=0\/3*(e-i)<= ord x cY) /\
   (z=0\/z=1)/\(ad=0\/ad=1)/\o=2*ord x (ext B.next)+z /\
   ((m+1)/2>θ-m->θ-m-i-a=2*ρ) /\
   min ((m+1)/2) (θ-m)-i<= a+2*ρ /\
   g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<= ord x (ext A.P) /\
   (-ak<= ord x (ext R^4+ext (planeMap Ndom)*ext T^4)) /\
   (-(ak+1)<=4*ord x (ext T)) /\
   (e=1->ad=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0)):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let j:=ext (planeMap q);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue s));let g:=ext (planeMap A.G);let w:=ext (planeMap (A.secondG B));let t:=ext (planeMap A.Y);let ac:=ext (planeMap (alphaY (C A.eta) B.num B.den));let d:=ext A.layer.next;let l:=ext B.next;let α:=ord x a;let i:=ucY D x;let c:=udQ D x;let γ:=ext (planeMap (C A.gamma));let R₀:=ext R;let T₀:=ext T;let W:=R₀^4+M*T₀^4;let zd:=ext (planeMap B.den);have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ n);have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn);have ag:j≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have fN:d≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne;have ah:l≠0:=(_root_.map_ne_zero ext).mpr B.next_ne;have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne));have γ0:ord x γ=0:=uiZ x _;have aq:R₀≠0:=(_root_.map_ne_zero ext).mpr Rn;have aH:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn;have aL:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.den_ne);have an:=(A.uln B n width).1;have am:w≠0:=(_root_.map_ne_zero ext).mpr (nz _ an);have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.uABu n width).1;have yp:A.Y.Separable:=uic A.layer.coprime;have aj:(alphaY (C A.eta) B.num B.den).Separable:=uic B.coprime;have yn:t≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero);have aJ:ac≠0:=(_root_.map_ne_zero ext).mpr (nz _ aj.ne_zero)
 have qR:j=d*g^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;simpa only[j,d,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=> ag (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have ai:=congrArg (ord x) qR;rw[ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at ai;change ord x j=ord x d+2*ord x g at ai
 have aB:ext A.Q=l*w^2:=by
  have h:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian;simpa only[l,w,map_mul,map_pow] using congrArg ext h
 have al:=congrArg (ord x) aB;rw[ord_mul x ah (pow_ne_zero _ am),ord_pow x am] at al;change ord x (ext A.Q)=ord x l+2*ord x w at al
 have aA:d=l^2*ac:=by
  have h:=B.factor;simpa only[d,l,ac,map_mul,map_pow] using congrArg ext h
 have af:=congrArg (ord x) aA;rw[ord_mul x (pow_ne_zero _ ah) aJ,ord_pow x ah] at af;change ord x d=2*ord x l+ord x ac at af
 have ab:a*b=M*(d^2*t):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
   unfold udN;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.layer.factor] at aa;have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y):=aa;simpa only[a,b,M,d,t,map_mul,map_pow] using congrArg ext h
 have ae:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at ae
 change ord x a+ord x b=ord x M+(2*ord x d+ord x t) at ae
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M];rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have aG:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have az:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only[H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have z0 (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have aC:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (planeMap P))=0\/ord x (ext (planeMap P))=1:=by
  rw[ucj];have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x;omega
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  uA9c s p0 n p q r qn p2 q2 r2 cap av x
 let V:=ext (planeValue s+planeMap (C y));let P:=ext (planeMap (p+q*C y));let cY:=ext (planeMap (D.f1.eval (C y)));let h:=ord x b-e;let aK:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have ay:H=a*V^4+b*V^2+cY:=by
  simpa only[H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (uA9d s y)
 obtain ⟨Wn,Wl,To⟩:=uARi (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x aN bN MN aH Md aG az ay e i m me vO cO
 obtain ⟨l₀,b₀,_⟩:=A.shifted_odd_plane_equations qn y
 have aE:j*V+P=M*a*(γ*R₀)^2:=by
  simpa only[j,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
 have au:P=0\/(m+1)/2+(e-i)<= ord x P:=by simpa only[add_sub_assoc] using pO
 have ap:=uAZc (a:=a) (p:=P) (q:=j) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
  x aN ag MN γN aq γ0 aE e i m me m0 (z0 q) vO au positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site;rcases site with h|h|h
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
 have bd:rationalOdd (b*V)=rationalOdd (b*P/j)+γ*M*R₀/g*ext A.P:=by
  have e:=congrArg ext b₀;simp only[map_mul,map_add,map_div₀,<-uts] at e;rw[mul_div_assoc b P j];simpa only[b,V,P,j,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
 have aF (Pn:A.P≠0):=
  uARh x bN ag MN gn γN aq ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   au bD
 have factor:α+h=2*ord x d+ord x t:=by
  rw[me] at ae;unfold α h;linarith only[ae]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have Pn:A.P≠0:=by
  intro z;have ar:=A.cross_eq B;rw[z] at ar;exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) ar.symm
 have aI:=(A.u15 n x).1
 refine ⟨y,e,m,site,me,aC,bh,aI,factor,ai,m0,mθ,kC,uC,vO,positive,cO,
  bo _ aj,bo _ yp,af,ap.2,ap.1,aF Pn,Wl,To,?_⟩
 intro en;have ao:ord x M=1:=me.trans en;have aw:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;have ax:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
 exact ⟨u41 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
  (fun z=> gn (by dsimp only[g];rw[z,map_zero,map_zero])) aw ao,
  u41 x A.gamma A.gamma_ne B.den _ _ aj an ax ao⟩
end
section
open Polynomial ubl ubY ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
lemma uAd5 {F:Type*} [Field F] [CharP F 2](a b:F[X])(c:a≠0)(f:b≠0)(h:(a*b).derivative≠0)(S:Finset F):
  (∑ x∈S,((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2))<=(a*b).derivative.natDegree:=by
 have g (x:F) (_:x∈S):
   ((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2)<=
    ((a*b).derivative.rootMultiplicity x:ℤ):=by
  have d:=(uAc0 x (a*b) (mul_ne_zero c f) h).1;rw[rootMultiplicity_mul (mul_ne_zero c f)] at d
  push_cast at d
  omega
 have d:=uj9 (a*b).derivative S;have e:(∑ x∈S,((a*b).derivative.rootMultiplicity x:ℤ))<=(a*b).derivative.natDegree:=by exact_mod_cast d
 exact (Finset.sum_le_sum g).trans e
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
end NativeAlphaData
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma u8l (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
  IsCoprime (A.secondG B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let a:=C A.gamma⁻¹
 have unit:a*C A.gamma=1:=by
  unfold a
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*a,v-u*a*A.nu,?_⟩
 unfold secondG alphaG
 calc
  _=u*(a*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
lemma uBFf (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(k:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  ∃ j:ℕ,∃ a e:K[X],j<=19/\a≠0/\e≠0/\IsCoprime a e /\
   A.secondG B=a^(2^j)/\B.den=e^(2^j)/\(a*e).derivative≠0:=by
 obtain ⟨gn,gd⟩:=A.uln B k width;let b (j:ℕ):Prop:=∃ a e:K[X],A.secondG B=a^(2^j)/\B.den=e^(2^j);have base:b 0:=⟨A.secondG B,B.den,by simp⟩
 have bound (j:ℕ) (h:b j):j<=19:=by
  obtain ⟨a,e,h₁,h₂⟩:=h;have deg:=gd;rw[h₁,h₂,natDegree_pow a (2^j),natDegree_pow e (2^j)] at deg;have f:=Nat.dvd_sub (dvd_mul_right (2^j) a.natDegree) (dvd_mul_right (2^j) e.natDegree);rw[show (2:ℕ)^j*a.natDegree-(2:ℕ)^j*e.natDegree=524288 by omega] at f
  have le:(2:ℕ)^j<=2^19:=Nat.le_of_dvd (by decide:0<524288) f
  by_contra! late
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) late)) le
 let j:=Nat.findGreatest b 19;have m:j<=19:=Nat.findGreatest_le _;obtain ⟨a,e,h₁,h₂⟩:b j:=Nat.findGreatest_spec (by decide:0<=19) base
 have c:0<(2:ℕ)^j:=by positivity
 have i:a≠0:=fun z=> gn (by rw[h₁,z,zero_pow (Nat.ne_of_gt c)])
 have en:e≠0:=fun z=> B.den_ne (by rw[h₂,z,zero_pow (Nat.ne_of_gt c)])
 have g:a∣A.secondG B:=by rw[h₁];simpa only[pow_one] using pow_dvd_pow a c
 have l:e∣B.den:=by rw[h₂];simpa only[pow_one] using pow_dvd_pow e c
 have d:=((A.u8l B).of_isCoprime_of_dvd_left g).of_isCoprime_of_dvd_right l;refine ⟨j,a,e,m,i,en,d,h₁,h₂,?_⟩;intro z;obtain ⟨az,ez⟩:=(uAtG d).mp z;obtain ⟨a',aR⟩:=(uiP _).mp az;obtain ⟨e',eR⟩:=(uiP _).mp ez
 have next:b (j+1):=by
  refine ⟨a',e',?_,?_⟩
  .rw[h₁,aR,<-pow_mul,pow_succ,Nat.mul_comm 2]
  .rw[h₂,eR,<-pow_mul,pow_succ,Nat.mul_comm 2]
 have h:=Nat.le_findGreatest (bound _ next) next;change j+1<= j at h;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 580000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
noncomputable def uf0 (j:ℕ)(a:K[X])(x:L):ℤ:=
 ((2^j:ℕ):ℤ)*(((a.map jK).rootMultiplicity x:ℤ)-((a.map jK).rootMultiplicity x:ℤ)%2)
private lemma uC8j (a:K[X])(c:a≠0)(j:ℕ)(x:L):
  ord x (ext (planeMap (a^(2^j))))=((2^j:ℕ):ℤ)*(ord x (ext (planeMap a))):=by
 have b:ext (planeMap a)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr c)
 rw[map_pow,map_pow,ord_pow x b]
lemma uk9 (j:ℕ)(a:K[X])(l:a≠0)(x:L):
  let H:=((2^j:ℕ):ℤ);let g:=ord x (ext (planeMap (a^(2^j))));let d:=uf0 j a x
  0<= g/\g%H=0/\d=H*(g/H-(g/H)%2) /\
   0<= d/\g-H<= d/\(g<=0\/H<= g)/\(g<= H\/2*H<= g):=by
 let H:ℤ:=((2^j:ℕ):ℤ);let n:ℤ:=(a.map jK).rootMultiplicity x;have f:0<= n:=by positivity
 have c:0< H:=by positivity
 have g:ord x (ext (planeMap (a^(2^j))))=H*n:=by
  rw[uC8j a l,ucj]
 change 0<= ord x (ext (planeMap (a^(2^j)))) /\
  ord x (ext (planeMap (a^(2^j))))%H=0 /\
  uf0 j a x=H*(ord x (ext (planeMap (a^(2^j))))/H-
   (ord x (ext (planeMap (a^(2^j))))/H)%2)/\_
 rw[g];have i:H*n/H=n:=Int.mul_ediv_cancel_left _ (ne_of_gt c);have k:(H*n)%H=0:=by rw[Int.mul_emod_right]
 have m:0<= n-n%2:=by omega
 have o:n-1<= n-n%2:=by omega
 refine ⟨mul_nonneg c.le f,k,?_,mul_nonneg c.le m,?_,?_,?_⟩
 .rw[i]
  rfl
 .have b:=mul_le_mul_of_nonneg_left o c.le
  change H*n-H<= H*(n-n%2);linarith only[b]
 .rcases eq_or_lt_of_le f with e|e
  .left
   rw[<-e,mul_zero]
  .right
   have h:1<= n:=by omega
   simpa only[mul_one] using mul_le_mul_of_nonneg_left h c.le
 .by_cases h:n<=1
  .left
   simpa only[mul_one] using mul_le_mul_of_nonneg_left h c.le
  .right
   have e:2<= n:=by omega
   simpa only[mul_comm H (2:ℤ)] using mul_le_mul_of_nonneg_left e c.le
lemma uDiI (j:ℕ)(c:4<= j)(a z:ℤ)(p:a=((2^(j-4):ℕ):ℤ)*z):
  16*a<=5*((2^j:ℕ):ℤ)\/6*((2^j:ℕ):ℤ)<=16*a:=by
 have e:(2:ℕ)^j=16*2^(j-4):=by
  rw[<-show (2:ℕ)^4=16 by decide,<-pow_add,Nat.add_sub_of_le c]
 have w:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast e
 have b:0<=16*((2^(j-4):ℕ):ℤ):=by positivity
 by_cases h:z<=5
 .left
  rw[p,w]
  calc
   _=(16*((2^(j-4):ℕ):ℤ))*z:=by ring
   _<=(16*((2^(j-4):ℕ):ℤ))*5:=mul_le_mul_of_nonneg_left h b
   _=_:=by ring
 .right
  rw[p,w]
  calc
   _=(16*((2^(j-4):ℕ):ℤ))*6:=by ring
   _<=(16*((2^(j-4):ℕ):ℤ))*z:=mul_le_mul_of_nonneg_left (by omega) b
   _=_:=by ring
