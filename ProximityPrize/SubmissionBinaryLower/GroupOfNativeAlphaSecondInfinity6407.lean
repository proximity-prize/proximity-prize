import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uA9p {D:ubN}(S:ubh D)(f:(D.f1.map planeMap).eval (planeValue S)≠0):
  spatialDegree ((D.f1.map planeMap).eval (planeValue S))<=
   ((D.W_F:ℤ)-5242874)+4*wY+4*max 0 (spatialDegree (planeValue S)-wY):=by
 let v:=planeValue S;let ε:=max 0 (spatialDegree v-wY);let t:ℤ:=(D.W_F:ℤ)-5242874;let a:=planeMap (D.gj 2);let b:=planeMap (D.gj 1);let c:=planeMap (D.gj 0);have k:=D.hWF_lo;change 5242875<= D.W_F+1 at k;have w:(wY:ℤ)=1048575:=by decide
 have A:=D.uh3 2;have B:=D.uh3 1;have C:=D.uh3 0;change (D.gj 2).natDegree<= D.W_F+1-5242875 at A;change (D.gj 1).natDegree<= D.W_F+1-3145725 at B;change (D.gj 0).natDegree<= D.W_F+1-1048575 at C
 have va:spatialDegree v<=(wY:ℤ)+ε:=by
  have e:=le_max_right (0:ℤ) (spatialDegree v-wY);unfold ε;omega
 have l:0<=ε:=le_max_left _ _
 have h:a*v^4=0\/spatialDegree (a*v^4)<= t+4*wY+4*ε:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  right
  rw[uc8 (nz _ D.ucc) (pow_ne_zero _ z),udA z];rw[spatialDegree_algebraMap];unfold t;omega
 have i:b*v^2=0\/spatialDegree (b*v^2)<= t+4*wY+4*ε:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  by_cases d:D.gj 1=0
  .exact Or.inl (by dsimp only[b];rw[d,map_zero,zero_mul])
  right
  rw[uc8 (nz _ d) (pow_ne_zero _ z),udA z];rw[spatialDegree_algebraMap];unfold t;omega
 have j:c=0\/spatialDegree c<= t+4*wY+4*ε:=by
  right
  dsimp only[c];rw[spatialDegree_algebraMap];unfold t;omega
 have g:(D.f1.map planeMap).eval (planeValue S)=a*v^4+b*v^2+c:=by
  rw[(unF S).1];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
 rw[g] at f ⊢;exact (uBPI h i j f).trans (by rw[max_self,max_self])
lemma uAii {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(g:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(c:T≠0)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap: ∀ i,D.k i<=3)(x:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)):
  R≠0 /\
  524288+4*(D.n3:ℤ)<= spatialDegree R+spatialDegree (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=planeMap (D.gj 2);let M:=planeMap Ndom;let H:=(D.f1.map planeMap).eval (planeValue S);let k:=udG p q r;let U:=M*T^4;let w:=R^4+U;let t:ℤ:=(D.W_F:ℤ)-5242874;let l:ℤ:=(D.n0+D.n1:ℕ);let ε:=max 0 (spatialDegree (planeValue S)-wY);have o:=nz _ D.ucc;have e:M≠0:=Mn;have Md:=ue4.2.1
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M];rw[ufU,ue4.1]
 have ad:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md);have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have n:H≠0:=(u4a (0:K) o e c ad mU norm).1;have UN:U≠0:=mul_ne_zero e (pow_ne_zero _ c)
 have v:H/a=M^3*w:=by
  unfold w U;rw[norm];ring
 have wn:w≠0:=fun z=> div_ne_zero n o (by rw[v,z,mul_zero])
 have h:=uA9p S n;change spatialDegree H<= t+4194300+4*ε at h;have hT:=uA9Z S p0 bn p q r qn p2 g j R T c norm cap;have y:=uA9a S p0 bn p q r qn p2 g j R T c norm cap;change -spatialDegree T+4*(D.n3:ℤ)<= spatialDegree k+3*l at y;have kN:k≠0:=ukF S p q r p2 g j;have ab:=u4z S kN p2 g j;change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at ab;have kcap:spatialDegree k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2;have wf:=D.hWF_lo;change (D.gj 2).natDegree<= D.W_F+1-5242875 at A;change 5242875<= D.W_F+1 at wf;have ac:((D.gj 2).natDegree:ℤ)<= t:=by unfold t;omega
 have s:=congrArg spatialDegree v;rw[ufz n o,uc8 (pow_ne_zero _ e) wn,udA e] at s;dsimp only[a,M] at s;rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at s
 have dU:spatialDegree U=2097152+4*spatialDegree T:=by
  unfold U;rw[uc8 e (pow_ne_zero _ c),udA c];dsimp only[M];rw[spatialDegree_algebraMap,udu]
  rfl
 have m (b:spatialDegree U<= spatialDegree w):False:=by
  have aa:((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T<= spatialDegree H:=by omega
  change 1000*t+1360*l<334947001+1053*(D.n3:ℤ) at x;have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<= l:=by unfold l;positivity
  clear*-y kcap h aa ac x v0 l0;omega
 have f:R≠0:=by
  intro z;apply m;unfold w;rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have ae:4*spatialDegree R=2097152+4*spatialDegree T:=by
  by_contra h
  have p:spatialDegree (R^4)≠spatialDegree U:=by
   rw[udA f,dU];exact h
  rcases lt_or_gt_of_ne p with left|right
  .have d:=(usV (pow_ne_zero _ f) UN left).2
   apply m;change spatialDegree U<= spatialDegree (R^4+U);rw[d]
  .have d:=(usV UN (pow_ne_zero _ f) right).2
   apply m;change spatialDegree U<= spatialDegree (R^4+U);rw[add_comm,d];exact right.le
 refine ⟨f,?_⟩;change 524288+4*(D.n3:ℤ)<= spatialDegree R+spatialDegree k+3*l;omega
lemma uCaS {D:ubN}(S:ubh D)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(g:q^2=(D.gj 2*D.gj 1).derivative)(i:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(c:R≠0)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R<=
   max (spatialDegree (udG p q r))
    (spatialDegree (planeMap q*ud5 S q r)):=by
 let k:=udG p q r;let u:=planeMap q*ud5 S q r;let a:=planeMap (D.gj 2);let lam:=planeMap (C (Ndom.coeff 1));let b:=lam*a^2*R^4;have h:u=k+b:=utn S p q r p2 g i R T norm;have z:k+u=b:=by rw[h,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have e:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1);have an:a≠0:=nz _ D.ucc;have f:b≠0:=mul_ne_zero (mul_ne_zero e (pow_ne_zero _ an)) (pow_ne_zero _ c);have d:=ukm (z.symm ▸ f)
 rw[z,uc8 (mul_ne_zero e (pow_ne_zero _ an)) (pow_ne_zero _ c),
  uc8 e (pow_ne_zero _ an),udA an,udA c] at d
 dsimp only[a,lam] at d;rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at d;simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add,k,u] using d
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
local notation (priority := high) "X" => Polynomial.X
universe u
variable {F:Type u} [Field F] [CharP F 2]
local notation "EF" => FractionRing F[X]
local notation "ι" => algebraMap F[X] EF
private lemma uy1 (a:F[X])(h:a≠0):ι a≠0:=
 fun z=> h ((IsFractionRing.injective F[X] EF) (by simpa using z))
private lemma low_degree (c:F[X])(a:c.natDegree=0):
  (X+c^2*X^2:F[X]).natDegree=1\/(X+c^2*X^2:F[X]).natDegree=2:=by
 by_cases z:c=0
 .left
  simp[z,natDegree_X]
 .right
  have d:(c^2*(X:F[X])^2).natDegree=2:=by
   rw[natDegree_mul (pow_ne_zero _ z) (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_pow,a,natDegree_X]
  rw[natDegree_add_eq_right_of_natDegree_lt (by rw[d,natDegree_X];decide),d]
private lemma uA8W (c:F[X])(a:c.natDegree=0):(X+c^2*X^2:F[X])≠0:=by
 intro z;have h:=low_degree c a;rw[z,natDegree_zero] at h;omega
private lemma uAvs (u v L:EF)(b:v≠0)(f:L≠0)(c:spatialDegree L=1\/spatialDegree L=2):
  u^4+L*v^4≠0 /\
   4*spatialDegree v<= spatialDegree (u^4+L*v^4) /\
   (u=0\/4*spatialDegree u<= spatialDegree (u^4+L*v^4)):=by
 have a:=mul_ne_zero f (pow_ne_zero 4 b)
 have d:spatialDegree (L*v^4)=spatialDegree L+4*spatialDegree v:=by
  rw[uc8 f (pow_ne_zero 4 b),udA b];omega
 by_cases h:u=0
 .rw[h,zero_pow (by decide),zero_add]
  rcases c with h|h<;>exact ⟨a,by omega,Or.inl rfl⟩
 have uu:=pow_ne_zero 4 h;have e:spatialDegree (u^4)=4*spatialDegree u:=by rw[udA h];omega
 have unequal:spatialDegree (u^4)≠spatialDegree (L*v^4):=by
  rw[d,e];rcases c with z|z<;>omega
 rcases lt_or_gt_of_ne unequal with small|large
 .obtain ⟨n,eq⟩:=usV uu a small
  exact ⟨n,by omega,Or.inr (by omega)⟩
 .obtain ⟨n,eq⟩:=usV a uu large
  rw[add_comm] at n eq;exact ⟨n,by omega,Or.inr (by omega)⟩
lemma uAZZ (c n d:F[X])(g:c.natDegree=0)(j:d≠0):
  4*max n.natDegree d.natDegree<=(alphaY c n d).natDegree:=by
 have e:=uAvs (ι n) (ι d) (ι (X+c^2*X^2))
  (uy1 d j) (uy1 _ (uA8W c g)) (by
   rw[spatialDegree_algebraMap];rcases low_degree c g with h|h<;>simp[h])
 have f:ι (alphaY c n d)=(ι n)^4+ι (X+c^2*X^2)*(ι d)^4:=by
  simp only[alphaY,map_add,map_mul,map_pow];ring
 have a:=e.2.1;have b:=e.2.2;rw[<-f,spatialDegree_algebraMap,spatialDegree_algebraMap] at a
 have i:(4*n.natDegree:ℤ)<=(alphaY c n d).natDegree:=by
  rcases b with z|z
  .have k:n=0:=(IsFractionRing.injective F[X] EF) (by simpa using z)
   rw[k,natDegree_zero];positivity
  .rw[<-f,spatialDegree_algebraMap,spatialDegree_algebraMap] at z
   exact z
 obtain h|h:=le_total n.natDegree d.natDegree
 .rw[max_eq_right h]
  exact_mod_cast a
 .rw[max_eq_left h]
  exact_mod_cast i
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uAlc (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
  spatialDegree A.layer.next=2*spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree:=by
 have b:=uy1 _ (uic (c:=C A.eta) B.coprime).ne_zero;have a:=congrArg spatialDegree B.factor
 rw[uc8 (pow_ne_zero 2 B.next_ne) b,udA B.next_ne,
  spatialDegree_algebraMap] at a
 omega
lemma uDKe (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
  4*(max B.num.natDegree B.den.natDegree:ℤ)+2*spatialDegree B.next<=
   spatialDegree A.layer.next:=by
 have b:=uAZZ (C A.eta) B.num B.den (natDegree_C _) B.den_ne
 have a:4*(max B.num.natDegree B.den.natDegree:ℤ)<=(alphaY (C A.eta) B.num B.den).natDegree:=by
  exact_mod_cast b
 have c:=A.uAlc B;omega
noncomputable def bound4 (D:ubN)(s:ubh D):ℤ:=
 let t:=(D.W_F:ℤ)-5242874;let a:=((D.gj 2).natDegree:ℤ);let h:=((D.gj 1).natDegree:ℤ)-2097152;let e:=max 0 (spatialDegree (planeValue s)-wY)
 max (t-a-4) (max (4*e-4) (h-a+2*e-2))
private lemma uDBE (A:NativeAlphaData s p q R T)(g:T≠0):
  let V:=R^4+planeMap Ndom*T^4
  V≠0/\4*spatialDegree T<= spatialDegree V /\
   (R+planeMap A.nu*T=0\/4*spatialDegree (R+planeMap A.nu*T)<= spatialDegree V):=by
 let m:=planeMap Ndom;let u:=R+planeMap A.nu*T;let L:=(X+(C A.eta)^2*X^2:K[X]);let γ:=planeMap (C A.gamma);let V:=R^4+m*T^4;have a:γ≠0:=uy1 _ (C_ne_zero.mpr A.gamma_ne);have c:planeMap L≠0:=uy1 _ (uA8W (C A.eta) (natDegree_C _))
 have j:spatialDegree (γ^4*planeMap L)=1\/spatialDegree (γ^4*planeMap L)=2:=by
  rw[uc8 (pow_ne_zero _ a) c,udA a];dsimp only[γ];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,zero_add,spatialDegree_algebraMap];rcases low_degree (C A.eta) (natDegree_C _) with h|h
  .left;change (L.natDegree:ℤ)=1;exact_mod_cast h
  .right;change (L.natDegree:ℤ)=2;exact_mod_cast h
 have d:V=u^4+(γ^4*planeMap L)*T^4:=by
  have f:Ndom=A.nu^4+(C A.gamma)^4*L:=A.loc
  have i:m=(planeMap A.nu)^4+γ^4*planeMap L:=by
   change planeMap Ndom=_;exact (congrArg planeMap f).trans (by simp only[map_add,map_pow,map_mul,γ])
  unfold V u
  have e (x y:E):(x+y)^4=x^4+y^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  rw[e,mul_pow,i];ring
 have b:=uAvs u T (γ^4*planeMap L) g (mul_ne_zero (pow_ne_zero _ a) c) j;rw[<-d] at b;exact b
private lemma uDBD (V:E)(g:V≠0)(i:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*V):
  spatialDegree V<= bound4 D s-2097152:=by
 let a:=planeMap (D.gj 2);let b:=planeMap (D.gj 1);let c:=planeMap (D.gj 0);let v:=planeValue s;let m:=planeMap Ndom;have d:a≠0:=uy1 _ D.ucc;have f:m≠0:=uy1 _ (fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega)
 have j:a*v^4+b*v^2+c=a*(m^3*V):=by
  have e:(D.f1.map planeMap).eval (planeValue s)=a*v^4+b*v^2+c:=by
   rw[(unF s).1];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
  rw[e] at i;exact ((div_eq_iff d).1 i).trans (mul_comm _ _)
 have l:a*(m^3*V)≠0:=mul_ne_zero d (mul_ne_zero (pow_ne_zero 3 f) g);have n:a*v^4+b*v^2+c≠0:=fun zero=> l (j.symm.trans zero)
 let t:ℤ:=(D.W_F:ℤ)-5242874;let ad:ℤ:=(D.gj 2).natDegree;let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152;let e:=max 0 (spatialDegree v-wY)
 have y:spatialDegree v<=1048575+e:=by
  have w:=le_max_right 0 (spatialDegree v-wY);change spatialDegree v-1048575<= e at w;omega
 have pa:a*v^4=0\/spatialDegree (a*v^4)<= ad+4194300+4*e:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide),mul_zero])
  right
  rw[uc8 d (pow_ne_zero _ z),udA z];change spatialDegree (planeMap (D.gj 2))+_<=_;rw[spatialDegree_algebraMap];omega
 have p:b*v^2=0\/spatialDegree (b*v^2)<=4194302+h+2*e:=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide),mul_zero])
  by_cases k:b=0
  .exact Or.inl (by rw[k,zero_mul])
  right
  rw[uc8 k (pow_ne_zero _ z),udA z];change spatialDegree (planeMap (D.gj 1))+_<=_;rw[spatialDegree_algebraMap];unfold h;omega
 have r:c=0\/spatialDegree c<=4194300+t:=by
  right
  change spatialDegree (planeMap (D.gj 0))<=_;rw[spatialDegree_algebraMap];have cap:=D.uh3 0;have o:=D.hWF_lo;change (D.gj 0).natDegree<= D.W_F+1-1048575 at cap;change 5242875<= D.W_F+1 at o;unfold t;omega
 have upper:=uBPI pa p r n
 rw[j,uc8 d (mul_ne_zero (pow_ne_zero _ f) g),
  uc8 (pow_ne_zero _ f) g,udA f] at upper
 change spatialDegree (planeMap (D.gj 2))+(3*spatialDegree (planeMap Ndom)+spatialDegree V)<=_ at upper;rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at upper;change ad+(3*2097152+spatialDegree V)<=_ at upper;unfold bound4;change spatialDegree V<= max (t-ad-4) (max (4*e-4) (h-ad+2*e-2))-2097152;rcases le_max_iff.mp upper with ab|c
 .rcases le_max_iff.mp ab with a|b
  .have q:=le_max_left (4*e-4) (h-ad+2*e-2)
   have x:=le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2));omega
  .have q:=le_max_right (4*e-4) (h-ad+2*e-2)
   have x:=le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2));omega
 .have q:=le_max_left (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
  omega
lemma u2l (A:NativeAlphaData s p q R T)(e:T≠0)(d:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  4*spatialDegree T<= bound4 D s-2097152 /\
   (R+planeMap A.nu*T=0\/4*spatialDegree (R+planeMap A.nu*T)<= bound4 D s-2097152):=by
 let V:=R^4+planeMap Ndom*T^4;obtain ⟨vn,tc,uc⟩:=A.uDBE e
 have c:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=(planeMap Ndom)^3*V:=by
  rw[d];unfold V;ring
 have a:=uDBD V vn c;exact ⟨tc.trans a,uc.imp_right (fun b=> b.trans a)⟩
lemma uDKh (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(h:T≠0)(o:A.secondPhi B≠0)(k:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  2097152-bound4 D s-4*(max B.num.natDegree B.den.natDegree:ℤ)<=
   -4*spatialDegree (A.secondPhi B):=by
 let u:=R+planeMap A.nu*T;let d:=planeMap B.den;let n:=planeMap B.num;let g:=planeMap (C A.gamma);let a:ℤ:=max B.num.natDegree B.den.natDegree;have f:=A.u2l h k
 have i:A.secondPhi B=d*u+g*n*T:=by
  unfold secondPhi secondG alphaG;rw[map_add,map_mul,map_mul];unfold d u g n;ring
 have e (hn:d*u≠0):4*spatialDegree (d*u)<= bound4 D s-2097152+4*a:=by
  have un:=right_ne_zero_of_mul hn;rw[uc8 (left_ne_zero_of_mul hn) un];change 4*(spatialDegree (planeMap B.den)+spatialDegree u)<=_;rw[spatialDegree_algebraMap];have b:=f.2.resolve_left un;change 4*spatialDegree u<= bound4 D s-2097152 at b;have m:(B.den.natDegree:ℤ)<= a:=le_max_right _ _;omega
 have second (hn:g*n*T≠0):4*spatialDegree (g*n*T)<= bound4 D s-2097152+4*a:=by
  have c:=left_ne_zero_of_mul hn;rw[uc8 c h,uc8 (left_ne_zero_of_mul c) (right_ne_zero_of_mul c)];change 4*(spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T)<=_;rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C];have m:(B.num.natDegree:ℤ)<= a:=le_max_left _ _;have b:=f.1;omega
 have j:d*u+g*n*T≠0:=i ▸ o
 have b:4*spatialDegree (d*u+g*n*T)<= bound4 D s-2097152+4*a:=by
  by_cases l:d*u=0
  .rw[l,zero_add]
   exact second (fun r=> j (by rw[l,r,zero_add]))
  by_cases r:g*n*T=0
  .rw[r,add_zero]
   exact e l
  rcases le_max_iff.mp (ukm j) with z|z
  .have t:=e l
   omega
  .have t:=second r
   omega
 rw[<-i] at b;omega
