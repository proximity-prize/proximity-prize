import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma uy1 (a:K[X])(h:a≠0):planeMap a≠0:=
 fun z=> h ((IsFractionRing.injective K[X] E) (by simpa using z))
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma u1t (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(e:A.P=0):
  ∃ k:K,k≠0/\B.den=C k*A.layer.den/\B.num=C k*A.layer.num /\
   A.secondG B=C k*A.G /\
   alphaY (C A.eta) B.num B.den=(C k)^4*A.Y /\
   A.secondPhi B=planeMap (C k)*A.phi:=by
 have zero:A.cross B=0:=by
  have i:planeMap (A.cross B)=0:=
   sq_eq_zero_iff.mp ((mul_eq_zero.mp ((A.cross_eq B).symm.trans e)).resolve_left B.next_ne)
  exact (IsFractionRing.injective K[X] E) (by simpa using i)
 have cross:A.layer.num*B.den=B.num*A.layer.den:=
  (eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have d₁:A.layer.den∣B.den:=by
  apply A.layer.coprime.symm.dvd_of_dvd_mul_right;rw[mul_comm,cross,mul_comm];exact dvd_mul_right _ _
 have d₂:B.den∣A.layer.den:=by
  apply B.coprime.symm.dvd_of_dvd_mul_right;rw[mul_comm,<-cross,mul_comm];exact dvd_mul_right _ _
 have deg:B.den.natDegree<= A.layer.den.natDegree:=natDegree_le_of_dvd d₂ A.layer.den_ne;obtain ⟨g,hg⟩:=d₁;have d:g≠0:=fun z=> B.den_ne (by rw[hg,z,mul_zero])
 have f:g.natDegree=0:=by
  rw[hg,natDegree_mul A.layer.den_ne d] at deg;clear*-deg;omega
 let k:=g.coeff 0;have c:g=C k:=eq_C_of_natDegree_eq_zero f;have h:k≠0:=fun z=> d (by rw[c,z,map_zero])
 have a:B.den=C k*A.layer.den:=by rw[hg,c,mul_comm]
 have b:B.num=C k*A.layer.num:=by
  apply mul_right_cancel₀ A.layer.den_ne;rw[<-cross,a];ring
 refine ⟨k,h,a,b,?_,?_,?_⟩
 .unfold secondG G alphaG
  rw[a,b];ring
 .unfold NativeAlphaData.Y alphaY
  rw[a,b];ring
 .unfold secondPhi phi secondG G alphaG
  rw[a,b];simp only[map_add,map_mul];ring
lemma uAld (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(c:A.P=0)(d:A.secondPhi B≠0):
  B.den.natDegree=A.layer.den.natDegree/\A.phi≠0 /\
   spatialDegree (A.secondPhi B)=spatialDegree A.phi /\
   spatialDegree (rationalOdd A.layer.next)=spatialDegree B.next+2*(A.layer.den.natDegree:ℤ):=by
 obtain ⟨k,kn,hd,_,_,_,hp⟩:=A.u1t B c;have b:=C_ne_zero.mpr kn
 have deg:B.den.natDegree=A.layer.den.natDegree:=by
  rw[hd,natDegree_mul b A.layer.den_ne,natDegree_C,zero_add]
 have ph:A.phi≠0:=fun z=> d (by rw[hp,z,mul_zero])
 have e:spatialDegree (A.secondPhi B)=spatialDegree A.phi:=by
  rw[hp,uc8 (uy1 _ b) ph,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
 have u:=congrArg spatialDegree B.odd_eq;have a:=uy1 _ B.den_ne;rw[uc8 B.next_ne (pow_ne_zero 2 a),udA a,spatialDegree_algebraMap,deg] at u;refine ⟨deg,ph,e,?_⟩;omega
lemma uDKg (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(f:A.P=0)(g:A.secondPhi B≠0)(h:D.gj 1≠0)(d:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(b:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(e:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  -2*spatialDegree (A.secondPhi B)=
   2*(524288+spatialDegree A.layer.next+A.layer.den.natDegree)-
    spatialDegree (planeMap q*ud5 s q r):=by
 obtain ⟨_,yn,yd,_⟩:=A.uAld B f g;have c:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have a:planeMap A.G≠0:=fun z=> uy1 q d
  (by rw[c,z,zero_pow (by decide),mul_zero])
 have i:planeMap q*ud5 s q r=(A.layer.next*planeMap A.G*A.phi)^2:=by
  rw[A.shifted_eq r p2 b j e];linear_combination (A.layer.next*A.phi^2)*c
 rw[i,udA (mul_ne_zero (mul_ne_zero A.layer.next_ne a) yn),
  uc8 (mul_ne_zero A.layer.next_ne a) yn,uc8 A.layer.next_ne a,
  spatialDegree_algebraMap,A.G_degree h d b width,yd]
 push_cast
 ring
end NativeAlphaData
end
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
private lemma u8r {D:ubN}(s:ubh D)(y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by rw[(unF s).1,uuk];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow];exact (u5G _ _ _ _ _).symm
private lemma uAl2 (x:L) {a b c V H M R T:G} {m j:ℤ}(e:a≠0)(p:b≠0)(f:M≠0)(g:R≠0)(k:V≠0)(nm:H/a=M^3*R^4+M^4*T^4)(v:H=a*V^4+b*V^2+c)(r:ord x a=1)(ob:ord x b=1+4*j)(om:ord x M=1)(ov:ord x V=1-m)(oc:c=0\/3<=ord x c)(z:2*j<m)(n:(2-m)%2=0):False:=by
 have i:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[ord_mul x p (pow_ne_zero _ k),ord_pow x k,ob,ov] <;>
  rfl
 have d:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases l:c=0
  .rw[l,add_zero,i]
  have t:=oc.resolve_left l
  exact (uiJ x (mul_ne_zero p (pow_ne_zero _ k)) l (by clear*-t i z;omega)).2.trans i
 have w:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have y:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff e).mp nm
  calc
   b*V^2+c = H+a*V^4:=by
    rw[v,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _:=by
    rw[y,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[w] at d
 have q:=mul_ne_zero e (mul_ne_zero (pow_ne_zero 3 f) (pow_ne_zero 4 g))
 have h:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[ord_mul x e (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ g)),
   ord_mul x (pow_ne_zero _ f) (pow_ne_zero _ g),ord_pow x f,ord_pow x g,r,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,h] at d
  clear*-d n;omega
 have s:=mul_ne_zero e (pow_ne_zero 4 zero)
 have o:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[ord_mul x e (pow_ne_zero _ zero),ord_pow x zero,r] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x q s lt).2,h] at d
  clear*-d n;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-ge h o;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x s q lt).2,o] at d
 clear*-d n;omega
private lemma uAjV (x:L) {a b c V H M R T:G} {m j α h:ℤ}(e:a≠0)(r:b≠0)(f:M≠0)(g:R≠0)(n:V≠0)(nm:H/a=M^3*R^4+M^4*T^4)(y:H=a*V^4+b*V^2+c)(t:ord x a=α)(ob:ord x b=1+h)(om:ord x M=1)(ov:ord x V=1-m)(oc:c=0\/3<=ord x c)(hm:h<2*m)(p:(α+1-m)%2=0)(k:α+h=4*j\/α+h=4*j+1):False:=by
 have l:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[ord_mul x r (pow_ne_zero _ n),ord_pow x n,ob,ov] <;>
  rfl
 have d:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases o:c=0
  .rw[o,add_zero,l]
  have w:=oc.resolve_left o
  exact (uiJ x (mul_ne_zero r (pow_ne_zero _ n)) o (by clear*-w l hm;omega)).2.trans l
 have z:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff e).mp nm
  calc
   b*V^2+c = H+a*V^4:=by
    rw[y,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _:=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[z] at d
 have s:=mul_ne_zero e (mul_ne_zero (pow_ne_zero 3 f) (pow_ne_zero 4 g))
 have i:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[ord_mul x e (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ g)),
   ord_mul x (pow_ne_zero _ f) (pow_ne_zero _ g),ord_pow x f,ord_pow x g,t,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,i] at d
  clear*-d p k;omega
 have v:=mul_ne_zero e (pow_ne_zero 4 zero)
 have q:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[ord_mul x e (pow_ne_zero _ zero),ord_pow x zero,t] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x s v lt).2,i] at d
  clear*-d p k;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-ge i q;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x v s lt).2,q] at d
 clear*-d p k;omega
lemma uA9b {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(aI: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)));let h:=ord x (ext (planeMap (D.gj 1)))-e;let g:=ord x (ext (planeMap A.G));let g₁:=ord x (ext (planeMap (A.secondG B)));let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)));let y:=ord x (ext (planeMap A.Y));let i:=ucY D x;let θ:=ord x (ext (planeMap q));let ρ:=ord x (ext R);let k:=ord x (ext (udG p q r))-4*udQ D x;let aU:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) aU piBound (ord x (ext (planeMap B.den))) i e /\
   ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q) /\
   (-piBound-1+e<=4*ρ) /\
   (0<g→m+i-e<= a+2*ord x (ext A.Q)) /\
   ord x (ext (planeMap Ndom))=e /\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0)) /\
   (e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1) /\
   (e=1→i=0->∀ j:ℤ,ord x (ext A.layer.next)=2*j→m<=a\/2*m<=h) /\
   (uem D x=1->(a=0\/0< m)→m+1<=k+2*i):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let o:=ext (planeMap q);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue s));let g:=ext (planeMap A.G);let ae:=ext (planeMap (A.secondG B));let t:=ext (planeMap A.Y);let af:=ext (planeMap (alphaY (C A.eta) B.num B.den));let n:=ext A.layer.next;let ag:=ext B.next;let α:=ord x a;let i:=ucY D x;let c:=udQ D x;let γ:=ext (planeMap (C A.gamma));let R₀:=ext R;let T₀:=ext T;let W:=R₀^4+M*T₀^4;let zd:=ext (planeMap B.den);let Φ:=ext (A.secondPhi B);have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn);have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn);have ai:o≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have fN:n≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne;have ar:ag≠0:=(_root_.map_ne_zero ext).mpr B.next_ne;have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne));have γ0:ord x γ=0:=uiZ x _;have ac:R₀≠0:=(_root_.map_ne_zero ext).mpr Rn;have ax:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn;have Φne:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn;have aX:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.den_ne);have az:=(A.uln B bn width).1;have aq:ae≠0:=(_root_.map_ne_zero ext).mpr (nz _ az);have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.uABu bn width).1;have yp:A.Y.Separable:=uic A.layer.coprime;have ay:(alphaY (C A.eta) B.num B.den).Separable:=uic B.coprime;have yn:t≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero);have aH:af≠0:=(_root_.map_ne_zero ext).mpr (nz _ ay.ne_zero)
 have qR:o=n*g^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;simpa only[o,n,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=> ai (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have aw:=congrArg (ord x) qR;rw[ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at aw;change ord x o=ord x n+2*ord x g at aw
 have aR:ext A.Q=ag*ae^2:=by
  have h:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian;simpa only[ag,ae,map_mul,map_pow] using congrArg ext h
 have ap:=congrArg (ord x) aR;rw[ord_mul x ar (pow_ne_zero _ aq),ord_pow x aq] at ap;change ord x (ext A.Q)=ord x ag+2*ord x ae at ap
 have aQ:n=ag^2*af:=by
  have h:=B.factor;simpa only[n,ag,af,map_mul,map_pow] using congrArg ext h
 have an:=congrArg (ord x) aQ;rw[ord_mul x (pow_ne_zero _ ar) aH,ord_pow x ar] at an;change ord x n=2*ord x ag+ord x af at an
 have ab:a*b=M*(n^2*t):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
   unfold udN;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.layer.factor] at aa;have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y):=aa;simpa only[a,b,M,n,t,map_mul,map_pow] using congrArg ext h
 have aj:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at aj
 change ord x a+ord x b=ord x M+(2*ord x n+ord x t) at aj
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M];rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have aV:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have ah:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only[H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have φlin:Φ=zd*R₀+ae*T₀:=by
  simp only[Φ,zd,R₀,ae,T₀,NativeAlphaData.secondPhi,map_add,map_mul]
 have φfour:Φ^4+γ^4*af*T₀^4=zd^4*W:=by
  have h:(A.secondPhi B)^4+(planeMap (C A.gamma))^4*planeMap (alphaY (C A.eta) B.num B.den)*T^4=
    (planeMap B.den)^4*(R^4+planeMap Ndom*T^4):=uAZa B.locator R T
  simpa only[Φ,γ,af,T₀,zd,W,R₀,M,map_add,map_mul,map_pow] using congrArg ext h
 have aS:ord x (γ^4)=0:=by rw[ord_pow x γN,γ0,mul_zero]
 have z0 (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (planeMap P))=0\/ord x (ext (planeMap P))=1:=by
  rw[ucj];have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x;clear*-h;omega
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  uAik s p0 bn p q r qn p2 q2 r2 cap aI x
 let V:=ext (planeValue s+planeMap (C y));let P:=ext (planeMap (p+q*C y));let cY:=ext (planeMap (D.f1.eval (C y)));let h:=ord x b-e;let piBound:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have ak:H=a*V^4+b*V^2+cY:=by
  simpa only[H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨Wn,Wl,To⟩:=uARi (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x aN bN MN ax Md aV ah ak e i m me vO cO
 have cb:=uAo7 (R:=R₀) (T:=T₀) (W:=W) (d:=zd) (num:=ae)
  (source:=af) (lam:=γ^4) (Φ:=Φ) x ac ax Wn aX aq aH (pow_ne_zero 4 γN) Φne
  φlin φfour aS piBound Wl
 obtain ⟨l₀,b₀,a₀⟩:=A.shifted_odd_plane_equations qn y
 have aE:o*V+P=M*a*(γ*R₀)^2:=by
  simpa only[o,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
 have al:P=0\/(m+1)/2+(e-i)<= ord x P:=by simpa only[add_sub_assoc] using pO
 have aB:=uAZc (a:=a) (p:=P) (q:=o) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
  x aN ai MN γN ac γ0 aE e i m me m0 (z0 q) vO al positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site;rcases site with h|h|h
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
 have ad:rationalOdd (a*V)=rationalOdd (a*P/o)+γ*a*R₀/(n*g)*ext A.Q:=by
  have e:=congrArg ext a₀;simp only[map_mul,map_add,map_div₀,<-uts] at e;rw[mul_div_assoc a P o];simpa only[a,V,P,o,γ,R₀,n,g,map_add,map_mul,map_div₀] using e
 have bd:rationalOdd (b*V)=rationalOdd (b*P/o)+γ*M*R₀/g*ext A.P:=by
  have e:=congrArg ext b₀;simp only[map_mul,map_add,map_div₀,<-uts] at e;rw[mul_div_assoc b P o];simpa only[b,V,P,o,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
 have pay:=uADk x aN ai gn γN fN ac Qn γ0 ad e i m sh al aD
 have aC:=uADk x aN ai gn γN fN ac Qn γ0 ad i i (m+2*(e-i))
   le_rfl (al.imp_right (by intro hp;clear*-hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear*-m e i;omega,
   show ord x o-((m+1)/2+(e-i))-ord x a=ord x o-(m+1)/2-ord x a-e+i by ring] at aC
 have aT (Pn:A.P≠0):=
  uARh x bN ai MN gn γN ac ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   al bD
 have factor:α+h=2*ord x n+ord x t:=by
  rw[me] at aj;unfold α h;linarith only[aj]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have am:0 < m->α+e-i < m->(α+e-i-m)%2=0:=by
  intro pos low;obtain ⟨vn,vo⟩:=positive pos;change V≠0 at vn;change ord x V=e-i-m at vo;change rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)) at aD;have eq:ord x (a*V)=α+e-i-m:=by rw[ord_mul x aN vn,vo];unfold α;ring
  by_contra bad
  have odd:(α+e-i-m)%2=1:=by clear*-bad;omega
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  .exact v.1 h
  .rw[v.2,eq] at h
   clear*-low h;omega
 have aP:e=1→i=0->α=1->∀ j:ℤ,h=4*j->2*j<m→m<=1:=by
  intro en iz ao j ho jm
  by_contra! large
  have hn:ord x b=1+4*j:=by unfold h at ho;clear*-en ho;omega
  obtain ⟨vn,vo⟩:=positive (by clear*-large;omega)
  change V≠0 at vn;change ord x V=e-i-m at vo
  have au:(2-m)%2=0:=by
   by_cases mx:m=2
   .rw[mx];decide
   have hh:=am (by clear*-large;omega) (by clear*-en iz ao mx large;omega)
   clear*-en iz ao hh;omega
  refine uAl2 x (m:=m) (j:=j) aN bN MN ac vn ah ak ao hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ jm au
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg;clear*-en iz cg;omega
 have aO:e=1→i=0->∀ j:ℤ,ord x n=2*j→m<=α\/2*m<=h:=by
  intro en iz j oj
  by_contra! bad
  have pos:0<m:=by change 0<=α at a0;clear*-bad a0;omega
  obtain ⟨vn,vo⟩:=positive pos;change V≠0 at vn;change ord x V=e-i-m at vo;have hn:ord x b=1+h:=by unfold h;clear*-en;omega
  have au:(α+1-m)%2=0:=by
   by_cases aF:α+1=m
   .rw[aF,sub_self];decide
   have pa:=am pos (by clear*-en iz bad aF;omega)
   clear*-en iz pa;omega
  have pair:α+h=4*j\/α+h=4*j+1:=by
   have aW:ord x t=0\/ord x t=1:=bo _ yp;clear*-factor oj aW;omega
  refine uAjV x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN ac vn ah ak rfl hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ bad.2 au pair
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg;clear*-en iz cg;omega
 have aJ:=uBEz x M R₀ T₀ MN ac ax e piBound me
  (by clear*-site;omega) Wn Wl To
 have aK:0< ord x g→m+i-e<=α+2*ord x (ext A.Q):=by
  intro gp;let d:=ext (planeMap A.layer.den);have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*t+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;simpa only[M,d,γ,t,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (planeMap w)) l
  have d0:=z0 A.layer.den;have av:=z0 Ndom;have unit:ord x d=0:=uBBx x M γ t d g MN γN yn dn gn loc av γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*n)= (ext A.Q)^2:=by
   dsimp only[M,n,NativeAlphaData.Q];rw[<-map_mul,uh8,<-map_pow]
   rfl
  have aG:0<= ord x M+ord x n:=by
   have hy:ord x t=0\/ord x t=1:=bo _ yp;have hb:0<= ord x b:=z0 _;have hm:0<= ord x M:=av;change 0<= ord x a at a0;clear*-aj hy hb hm a0;omega
  by_cases mp:0< m
  .obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn;change ord x V=e-i-m at vo
   have da:0<= ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    .change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[ak] at ah
   have h:=uBBy x a b cY M γ R₀ T₀ o P V g t d n (ext A.Q)
    aN MN fN dn Qn ab loc qR ah aE dq a0 av γ0.ge (z0 _) (z0 _) d0 aG da vn
   rw[unit,vo] at h;unfold α;clear*-h;omega
  .have hq:0<=2*ord x (ext A.Q):=by
    have h:0<= ord x (rationalDerivative (M*n)):=by
     by_cases h:rationalDerivative (M*n)=0
     .rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h;rw[ord_mul _ MN fN] at low;clear*-low aG;omega
    rw[dq,ord_pow _ Qn] at h;exact h
   clear*-mp sh a0 hq;omega
 refine ⟨e,m,piBound,⟨site,am,a0,bh,factor,aw,m0,mθ,?_,uC,bo _ yp,bo _ ay,z0 _,an,ap,
  aB.2,aB.1,pay,rfl,To,cb⟩,aC,aJ,aK,me,aT,?_,aP,aO,?_⟩
 .linarith only[kC]
 .intro en
  have aA:ord x M=1:=me.trans en;have aL:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;have aM:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  exact ⟨u41 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
   (fun z=> gn (by dsimp only[g];rw[z,map_zero,map_zero])) aL aA,
   u41 x A.gamma A.gamma_ne B.den _ _ ay az aM aA⟩
 .exact uAjD s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive
lemma uAij {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(j:D.gj 1≠0)(n:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(o:r^2=(D.gj 1*D.gj 0).derivative)(d:R≠0)(f:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(b: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)));let h:=ord x (ext (planeMap (D.gj 1)))-e;let g:=ord x (ext (planeMap A.G));let g₁:=ord x (ext (planeMap (A.secondG B)));let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)));let y:=ord x (ext (planeMap A.Y));let i:=ucY D x;let θ:=ord x (ext (planeMap q));let ρ:=ord x (ext R);let k:=ord x (ext (udG p q r))-4*udQ D x;let c:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) c piBound (ord x (ext (planeMap B.den))) i e /\
   ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q) /\
   (-piBound-1+e<=4*ρ) /\
   (0<g→m+i-e<= a+2*ord x (ext A.Q)) /\
   ord x (ext (planeMap Ndom))=e /\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0)) /\
   (uem D x=1->(a=0\/0< m)→m+1<=k+2*i):=by
 obtain ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,_,_,boost⟩:=
  uA9b A B p0 j n r p2 l o d f Φn norm width cap b x
 exact ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,boost⟩
lemma uCZc {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(l:D.gj 1≠0)(o:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(n:q^2=(D.gj 2*D.gj 1).derivative)(t:r^2=(D.gj 1*D.gj 0).derivative)(f:R≠0)(j:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(c: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)));let h:=ord x (ext (planeMap (D.gj 1)))-e;let g:=ord x (ext (planeMap A.G));let g₁:=ord x (ext (planeMap (A.secondG B)));let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)));let y:=ord x (ext (planeMap A.Y));let i:=ucY D x;let θ:=ord x (ext (planeMap q));let ρ:=ord x (ext R);let k:=ord x (ext (udG p q r))-4*udQ D x;let d:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) d piBound (ord x (ext (planeMap B.den))) i e /\
   ord x (ext (planeMap Ndom))=e /\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0)) /\
   (uem D x=1→a=0→m+1<=k+2*i):=by
 obtain ⟨e,m,piBound,rows,_,_,_,me,pay,node,boost⟩:=uAij A B p0 l o r
  p2 n t f j Φn norm width cap c x
 exact ⟨e,m,piBound,rows,me,pay,node,fun b z=> boost b (.inl z)⟩
lemma uAXp {D:ubN}(s:ubh D)(p0:s.P0≠0)(p q r:K[X])(t:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(b:q^2=(D.gj 2*D.gj 1).derivative)(c:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(n:R≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(g: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L)(a:ord x (ext (planeMap (D.gj 2)))=3)(y:2<=ord x (ext (planeMap q)))(uo:0<=ord x (ext (ud5 s q r)))(w:0<=3+2*ord x (ext R)):
  2<=ord x (ext (udG p q r))-4*udQ D x:=by
 have v:udQ D x=0:=by
  unfold udQ;apply if_neg;intro h;obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp h;have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm;have l:D.k j=3:=(Finset.mem_filter.mp hj).2;have m:=(ujA.u2c j l (g j)).2.2.2;rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective,m] at a;clear*-a;omega
 have o:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 b c);have un:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r b c);have e:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1));have an:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have d:=(_root_.map_ne_zero ext).mpr n;have f:=(_root_.map_ne_zero ext).mpr (nz _ t);have eq:=congrArg ext (utn s p q r p2 b c R T norm);simp only[map_add,map_mul,map_pow] at eq
 have h:=(u44 x o
  (mul_ne_zero (mul_ne_zero e (pow_ne_zero 2 an)) (pow_ne_zero 4 d))
  (mul_ne_zero f un) eq.symm).2.2
 rw[ord_mul x f un,ord_mul x (mul_ne_zero e (pow_ne_zero 2 an)) (pow_ne_zero 4 d),
  ord_mul x e (pow_ne_zero 2 an),ord_pow x an,ord_pow x d,uiZ] at h
 omega
lemma uCZf {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(n:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(g:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(o: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  let k:=ord x (ext (udG p q r));let u:=ord x (ext (ud5 s q r));let l:=max 0 (-ord x (ext (A.secondPhi B)));let i:=ucY D x;let c:=udQ D x
  (A.P≠0 -> -2*u+2*l<=4*k+ord x (ext A.P)+ord x (ext B.next)+14*i-16*c) /\
  (let a:=ord x (ext (planeMap (D.gj 2)));
   -u+2*l+ord x (ext A.layer.next)-2*ord x (ext B.next)<=3*k+10*i-12*c+a-a%2) /\
  (A.P=0 ->
   let a:=ord x (ext (planeMap (D.gj 2)));let b:=uem D x;
   -3*u+18*l+max (4*b) (b+3*(a%2))<=18*k+4*a+6*ord x (ext B.next)+60*i-72*c):=by
 obtain ⟨e,m,piBound,data,_,pay,node,boost⟩:=uCZc A B p0 bn n r p2 d g
  Rn Tn Φn norm width cap o x
 have j:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 d g norm);have ueq:=congrArg ext (A.shifted_eq r p2 d g norm);rw[map_mul,map_pow] at ueq;have uord:=congrArg (ord x) ueq;rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 j),ord_pow x j] at uord;refine ⟨?_,?_,?_⟩
 .intro Pn
  have cross:=A.cross_eq B
  have Wn:ext (planeMap (A.cross B))≠0:=by
   intro z;have w:=congrArg ext cross;simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at w
   exact (_root_.map_ne_zero ext).mpr Pn w
  have ac:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
   have h:=congrArg ext cross;simp only[map_mul,map_pow] at h;rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
   rfl
  have ad:0<=ord x (ext (planeMap (A.cross B))):=by rw[ucj];positivity
  have h:=data.uCbh _ _ ad ac (pay Pn)
  try dsimp only
  linarith only[h]
 .have v:=data.second_factor
  have af:=data.second_source;have h:=data.uA99 (by clear*-v af uord;omega)
  try dsimp only
  linarith only[v,h]
 .intro ab
  obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.u1t B ab;have uN:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un));have u0:ord x (ext (planeMap (C u)))=0:=uiZ x u
  have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z=> n ((IsFractionRing.injective K[X] E) (by
    have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic A.layer.coprime).ne_zero)
  have y:ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))):=by
   rw[Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
  have aa:ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
  have t:ord x (ext (A.secondPhi B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,ord_mul x uN j,u0,zero_add]
  have ae: -ord x (ext (ud5 s q r)) <=
    2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear*-uord t;omega
  have g0:0<=ord x (ext (planeMap A.G)):=by rw[ucj];positivity
  have h:=data.uD2F (uem D x) (u0v D x) g0 y aa node ae boost
   (by
    intro i0 m0 a3 h1 z1;have f:=data.factor;have so:=data.source;have wr:=data.wronskian;have pol:=data.polar_lower;apply uAXp s p0 p q r n p2 d g R T Rn norm o x a3<;>(clear*-f so wr pol i0 m0 a3 h1 z1 aa y g0 uord t;omega))
  try dsimp only
  linarith only[h]
