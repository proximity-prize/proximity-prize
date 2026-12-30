import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open Polynomial ubl ubY ubY.ubN
open ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uABu (A:NativeAlphaData s p q R T)(b:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  A.Q≠0/\spatialDegree A.Q=1048576+spatialDegree (rationalOdd A.layer.next):=by
 let M:=planeMap Ndom;let lam:=planeMap (C (Ndom.coeff 1));let f:=A.layer.next;let u:=rationalOdd f;have un:u≠0:=A.nextOdd_ne;have a:f≠0:=A.layer.next_ne;have e:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have d:A.Q^2=lam*f+M*u^2:=by
  change rationalDerivative (M*f)=_;rw[ugO];change rationalDerivative (planeMap Ndom)*f+M*u^2=_;rw[ufU,ue4.1]
 have l:spatialDegree (lam*f)=spatialDegree f:=by
  rw[uc8 e a];dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
 have ud:spatialDegree (M*u^2)=2097152+2*spatialDegree u:=by
  rw[uc8 Mn (pow_ne_zero _ un),udA un];rw[spatialDegree_algebraMap,udu]
  rfl
 have i:=uAGe b;have m:udN D=f^2*planeMap A.Y:=A.layer.factor;have yn:planeMap A.Y≠0:=nz _ (uic (c:=C A.eta) A.layer.coprime).ne_zero;rw[m,uc8 (pow_ne_zero _ a) yn,udA a,spatialDegree_algebraMap] at i;have j:=A.uCcF b;change -((D.n0+D.n1:ℕ):ℤ)<= spatialDegree u at j;have n:=D.hWF_lo;change 5242875<= D.W_F+1 at n;change D.W_F+1-5242875+2*(D.n0+D.n1)<531402 at width
 have k:spatialDegree (lam*f)< spatialDegree (M*u^2):=by
  rw[l,ud];omega
 have h:=usV (mul_ne_zero e a) (mul_ne_zero Mn (pow_ne_zero _ un)) k;have g:A.Q≠0:=fun z=> h.1 (by rw[<-d,z,zero_pow (by decide)])
 have dd:=h.2;rw[<-d,udA g,ud] at dd;refine ⟨g,?_⟩;change spatialDegree A.Q=1048576+spatialDegree u;omega
lemma uln (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(b:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  A.secondG B≠0/\(A.secondG B).natDegree=524288+B.den.natDegree:=by
 obtain ⟨qn,eq⟩:=A.uABu b width;have e:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian;have a:A.secondG B≠0:=fun z=> qn (by rw[e,z,map_zero,zero_pow (by decide),mul_zero])
 have d:=congrArg spatialDegree e
 rw[uc8 B.next_ne (pow_ne_zero _ (nz _ a)),
  udA (nz _ a),spatialDegree_algebraMap] at d
 have c:=congrArg spatialDegree B.odd_eq
 rw[uc8 B.next_ne (pow_ne_zero _ (nz _ B.den_ne)),
  udA (nz _ B.den_ne),spatialDegree_algebraMap] at c
 exact ⟨a,by omega⟩
lemma uBFg (A:NativeAlphaData s p q R T)(n:D.gj 1≠0)(c:q≠0)(j:R≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(y:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  let a:ℤ:=(D.gj 2).natDegree;let t:ℤ:=(D.W_F:ℤ)-5242874;let d1:=spatialDegree A.layer.next;let dy:ℤ:=A.layer.den.natDegree;let fo:=spatialDegree (rationalOdd A.layer.next);let ad:=spatialDegree (rationalOdd (udN D));let e:=max 0 (spatialDegree (planeValue s)-wY);let x:=a+spatialDegree R+fo-d1-dy
  2*x<= t-2\/4*x<=2*(a+t-ad)-e-7:=by
 let a:=planeMap (D.gj 2);let v:=planeValue s;let i:=planeMap p/planeMap q;let γ:=planeMap (C A.gamma);let G:=planeMap A.G;let left:=rationalOdd (a*v);let right:=rationalOdd (a*i);let b:=γ*a*R/(A.layer.next*G)*A.Q;have eq:left=right+b:=(A.uAHD c).2;have g:b=left+right:=by rw[eq,add_comm right b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have an:=nz _ D.ucc;have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have k:G≠0:=by
  have e:planeMap q=A.layer.next*G^2:=A.layer.wronskian;intro z;exact nz _ c (by rw[e,z,zero_pow (by decide),mul_zero])
 obtain ⟨Qn,Qd⟩:=A.uABu n width
 have tn:b≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) j)
  (mul_ne_zero A.layer.next_ne k)) Qn
 have dg:=A.G_degree n c y width
 have td:spatialDegree b=524288+((D.gj 2).natDegree:ℤ)+spatialDegree R+
   spatialDegree (rationalOdd A.layer.next)-spatialDegree A.layer.next-A.layer.den.natDegree:=by
  unfold b
  rw[uc8 (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) j)
   (mul_ne_zero A.layer.next_ne k)) Qn,
   ufz (mul_ne_zero (mul_ne_zero γn an) j) (mul_ne_zero A.layer.next_ne k),
   uc8 (mul_ne_zero γn an) j,uc8 γn an,
   uc8 A.layer.next_ne k,Qd]
  dsimp only[γ,a,G];rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,dg]
  push_cast
  ring
 have w:(wY:ℤ)=1048575:=by decide
 have On:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq];exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne))
 have ab (ln:left≠0):2*spatialDegree left<=(D.W_F:ℤ)-4*wY:=by
  have ld:left^2=planeMap ((D.Pj 2).comp (X^2)):=us8 s 2;have h:=congrArg spatialDegree ld;rw[udA ln,spatialDegree_algebraMap,ujX] at h;have f:=D.ulA 2;change 2*(D.Pj 2).natDegree<= D.W_F-4*wY at f;have wf:=D.hWF_lo;change 5242875<= D.W_F+1 at wf;omega
 have o (rn:right≠0):p≠0:=fun z=> rn (by
  unfold right i;rw[z,map_zero,zero_div,mul_zero];exact uwc umm)
 have aa (rn:right≠0):
   2*spatialDegree right<=((D.gj 2).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have r:=o rn;have d:=u5M (a*i) rn;unfold i at d
  rw[uc8 an (div_ne_zero (nz _ r) (nz _ c)),
   ufz (nz _ r) (nz _ c),spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*spatialDegree right+1<=((D.gj 2).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d;omega
 have ac:(left≠0/\spatialDegree b<= spatialDegree left) \/
   (right≠0/\spatialDegree b<= spatialDegree right):=by
  by_cases m:left=0
  .have rn:right≠0:=fun z=> tn (by rw[g,m,z,zero_add])
   exact Or.inr ⟨rn,by rw[g,m,zero_add]⟩
  by_cases rz:right=0
  .exact Or.inl ⟨m,by rw[g,rz,add_zero]⟩
  have h:=ukm (g ▸ tn);rw[<-g] at h;exact (le_max_iff.mp h).elim (fun h=> Or.inl ⟨m,h⟩) (fun h=> Or.inr ⟨rz,h⟩)
 rcases ac with ⟨ln,h⟩|⟨rn,h⟩
 .left
  have l:=ab ln;omega
 .right
  have pc:=u2V s 2 0 p (o rn) p2;change 2*(p.natDegree:ℤ)+max 0 (spatialDegree (planeValue s)-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc;have qd:=utm n q c y width On;have rb:=aa rn;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
noncomputable def terminalK (A:NativeAlphaData s p q R T):E:=
 A.layer.next*planeMap A.G*A.phi+(planeMap (C A.gamma))^2*planeMap (D.gj 2)*R^2
noncomputable def terminalCross (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 planeMap (C A.gamma)*planeMap (A.cross B)
noncomputable def terminalD (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 B.next*A.terminalCross B
noncomputable def terminalV (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 A.terminalK/(A.terminalD B)^2
noncomputable def terminalZ (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 planeMap (A.secondG B)/(A.terminalD B)^3
structure TerminalData (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r:K[X]) where
 direction:E
 direction_ne:direction≠0
 R_eq:R=planeMap (A.secondG B)*direction
 T_eq:T=planeMap B.den*direction
 phi_eq:A.phi=A.terminalCross B*direction
 root_ne:A.terminalK≠0
 den_ne:A.terminalD B≠0
 secondG_ne:A.secondG B≠0
 cross_ne:A.cross B≠0
 det:udG p q r=A.terminalK^2
 E_eq:planeMap q*ud5 s q r=(A.layer.next*planeMap A.G*A.phi)^2
 cross_eq:A.terminalCross B=planeMap A.G*planeMap B.den+planeMap (A.secondG B)*planeMap A.layer.den
 K_eq:A.terminalK=(planeMap (C A.gamma))^2*planeMap (D.gj 2)*(planeMap (A.secondG B))^2*direction^2+
  A.layer.next*planeMap A.G*A.terminalCross B*direction
 slope_eq:(D.f1.map planeMap).eval (planeValue s)=
  (planeMap (C A.gamma))^4*planeMap (D.gj 2)*(planeMap Ndom)^3*
   planeMap (alphaY (C A.eta) B.num B.den)*direction^4
noncomputable def TerminalData.S {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}(data:TerminalData A B r):E:=udG p q r*data.direction
lemma u4y (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(d:r^2=(D.gj 1*D.gj 0).derivative)(Tn:T≠0)(f:A.secondPhi B=0)(a:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):
  Nonempty (TerminalData A B r):=by
 obtain ⟨U,rr,tt,ph⟩:=A.uAsA B f
 have Un:U≠0:=fun e=> Tn (by rw[tt,e,mul_zero])
 have l:=A.phi_ne r p0 p2 c d a
 have Pn:=A.uBjU B f l
 have k:A.cross B≠0:=fun e=> Pn (by rw[A.cross_eq B,e,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have v:A.terminalD B≠0:=mul_ne_zero B.next_ne
  (mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ k))
 have Gn:=(A.uln B bn width).1
 have t:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have j:planeMap q*ud5 s q r=(A.layer.next*planeMap A.G*A.phi)^2:=by
  rw[A.shifted_eq r p2 c d a]
  calc
   _=(A.layer.next*(planeMap A.G)^2)*(A.layer.next*A.phi^2):=
    congrArg (fun q0:E=> q0*(A.layer.next*A.phi^2)) t
   _=_:=by ring
 have gamma:(planeMap (C A.gamma))^4=planeMap (C (Ndom.coeff 1)):=by
  rw[<-map_pow,<-C_pow,A.gamma_eq]
 have o:=utn s p q r p2 c d R T a
 have i:udG p q r=A.terminalK^2:=by
  unfold terminalK
  rw[add_pow_char _ _ 2,<-j,mul_pow,mul_pow,<-pow_mul,<-pow_mul,gamma,o]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have Kn:A.terminalK≠0:=fun z=>
  ukF s p q r p2 c d (by rw[i,z,zero_pow (by decide:(2:ℕ)≠0)])
 have cross:A.terminalCross B=planeMap A.G*planeMap B.den+planeMap (A.secondG B)*planeMap A.layer.den:=by
  unfold terminalCross
  simpa only[map_mul,map_add] using congrArg planeMap (A.uAEZ B)
 have m:A.terminalK=(planeMap (C A.gamma))^2*planeMap (D.gj 2)*(planeMap (A.secondG B))^2*U^2+
   A.layer.next*planeMap A.G*A.terminalCross B*U:=by
  unfold terminalK
  calc
   _=A.layer.next*planeMap A.G*(A.terminalCross B*U)+
     planeMap (C A.gamma)^2*planeMap (D.gj 2)*(planeMap (A.secondG B)*U)^2:=
    congrArg₂ (fun x y:E=> A.layer.next*planeMap A.G*x+
     planeMap (C A.gamma)^2*planeMap (D.gj 2)*y^2) ph rr
   _=_:=by ring
 let M:=planeMap Ndom
 let b:=planeMap (alphaY (C A.eta) B.num B.den)
 let g:=planeMap (C A.gamma)
 have n:M*(planeMap B.den)^4=g^4*b+(planeMap (A.secondG B))^4:=by
  have h:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  simpa only[M,b,g,map_mul,map_add,map_pow] using congrArg planeMap h
 have w:R^4+M*T^4=g^4*b*U^4:=by
  calc
   _=(planeMap (A.secondG B)*U)^4+M*(planeMap B.den*U)^4:=
    congrArg₂ (fun x y:E=> x^4+M*y^4) rr tt
   _=_:=by
    linear_combination U^4*n+((planeMap (A.secondG B))^4*U^4)*CharTwo.two_eq_zero (R:=E)
 have aN:planeMap (D.gj 2)≠0:=nz _ D.ucc
 have h:=(div_eq_iff aN).mp a
 have eq:(D.f1.map planeMap).eval (planeValue s)=
   g^4*planeMap (D.gj 2)*M^3*b*U^4:=by
  calc
   _=(M^3*(R^4+M*T^4))*planeMap (D.gj 2):=by
    change _=(M^3*(R^4+M*T^4))*_
    rw[h]
    dsimp only[M]
    ring
   _=_:=by rw[w];ring
 exact ⟨⟨U,Un,rr,tt,ph,Kn,v,Gn,k,i,j,cross,m,eq⟩⟩
lemma TerminalData.resultant {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}(data:TerminalData A B r)(p2:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative):
  planeMap D.ResY=(planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*
   planeMap (alphaY (C A.eta) B.num B.den)*data.S^4:=by
 have d:(planeMap p)^2+planeMap q*planeMap r=
   (planeMap Ndom)^2*udG p q r:=by
  unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 exact uCWm s (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom)
  (udG p q r) ((planeMap (C A.gamma))^4) (planeMap (alphaY (C A.eta) B.num B.den))
  data.direction (by rw[<-map_pow,p2]) (by rw[<-map_pow,a]) (by rw[<-map_pow,b]) d data.slope_eq
lemma TerminalData.companion {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}(data:TerminalData A B r):
  let V:=A.terminalV B;let S:=data.S;let c:=A.terminalD B;let d:=A.terminalZ B;let a:=(planeMap (C A.gamma))^2*planeMap (D.gj 2);let b:=planeMap (alphaY (C A.eta) B.num B.den)
  V*S*b+planeMap B.den*(c*V)^4=
   planeMap B.den*a*d^2*S^2/V+
    (planeMap (A.secondG B)/c)*S*b*planeMap A.layer.den*B.next*V:=by
 exact uACv.identity A.terminalK (udG p q r) data.S
  (A.terminalD B) (A.terminalV B) (A.terminalZ B) (planeMap A.G) (planeMap (A.secondG B))
  (planeMap (alphaY (C A.eta) B.num B.den)) data.direction A.layer.next B.next
  (A.terminalCross B) ((planeMap (C A.gamma))^2*planeMap (D.gj 2))
  (planeMap A.layer.den) (planeMap B.den) data.root_ne data.den_ne data.det rfl rfl rfl rfl
  B.factor data.cross_eq data.K_eq
