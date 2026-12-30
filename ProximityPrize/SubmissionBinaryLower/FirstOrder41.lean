import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma u5M (v:E)(on:rationalOdd v≠0):
  2*spatialDegree (rationalOdd v)+1<= spatialDegree v:=by have c:=ujh v (pow_ne_zero 2 on);change spatialDegree ((rationalOdd v)^2)<=_ at c;rw[udA on] at c;omega
private lemma uCBK (v:E)(on:rationalOdd v≠0)(b:rationalEven v≠0)(g:v≠0):2*spatialDegree (rationalEven v)<= spatialDegree v:=by
 let a:=planeMap (X:K[X]);have c:a≠0:=nz _ X_ne_zero;have d:spatialDegree a=1:=by dsimp only[a];rw[spatialDegree_algebraMap,natDegree_X];rfl
 have e:(rationalEven v)^2=v+a*(rationalOdd v)^2:=by
  have h:v=(rationalEven v)^2+a*(rationalOdd v)^2:=utC v;linear_combination -h-(a*(rationalOdd v)^2)*CharTwo.two_eq_zero (R:=E)
 have cap:=u5M v on;have f:=ukm (e ▸ pow_ne_zero 2 b);rw[<-e,udA b,uc8 c (pow_ne_zero _ on),d,udA on] at f;change 2*spatialDegree (rationalEven v)<= max (spatialDegree v) (1+2*spatialDegree (rationalOdd v)) at f;have q:1+2*spatialDegree (rationalOdd v)<= spatialDegree v:=by omega
 rw[max_eq_left q] at f;exact f
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uAeb (A:NativeAlphaData s p q R T)(a:D.gj 1≠0)(b:A.P≠0):
  2*spatialDegree A.P<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-
   spatialDegree A.layer.next-1:=by
 have g:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc a)) Mn
 have e:A.layer.next*planeMap A.Y=udN D/A.layer.next:=by
  have h:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
  apply (eq_div_iff A.layer.next_ne).mpr
  calc
   _=A.layer.next^2*planeMap A.Y:=by ring
   _=_:=h.symm
 change rationalOdd (A.layer.next*planeMap A.Y)≠0 at b
 have d:=u5M _ b
 have f:spatialDegree (A.layer.next*planeMap A.Y)=
   spatialDegree (udN D)-spatialDegree A.layer.next:=by
  rw[e,ufz g A.layer.next_ne]
 rw[f] at d
 have c:spatialDegree (udN D)=
   ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
  unfold udN
  rw[ufz (nz _ (mul_ne_zero D.ucc a)) Mn,spatialDegree_algebraMap,
   spatialDegree_algebraMap,natDegree_mul D.ucc a,udu]
  push_cast
  ring
 rw[c] at d
 change 2*spatialDegree (rationalOdd (A.layer.next*planeMap A.Y))<=_
 omega
lemma uBlw (A:NativeAlphaData s p q R T)(l:A.discriminant≠0):
  4*spatialDegree A.discriminant<= spatialDegree A.layer.next+
   2*spatialDegree (rationalOdd A.layer.next):=by
 let f:=A.layer.next;let U:=rationalOdd f;let H:=rationalEven f;let η:=planeMap (C A.eta);let v:=H+η*planeMap (X:K[X])*U;have di:A.discriminant=rationalOdd (v*U):=rfl;have a:U≠0:=A.nextOdd_ne;let d:=rationalDerivative (H*U);let h:=η*U^2
 have k:A.discriminant^2=d+h:=by
  rw[di];change rationalDerivative (v*U)=_;have e:v*U=H*U+(η*planeMap (X:K[X]))*U^2:=by unfold v;ring
  have ηd:rationalDerivative η=0:=by dsimp only[η];rw[ufU,derivative_C,map_zero]
  have ηX:rationalDerivative (η*planeMap (X:K[X]))=η:=by
   rw[ugO,ηd,ufU,derivative_X,map_one,zero_mul,mul_one,zero_add]
  rw[e,ufR,ugO _ (U^2),uhJ,ηX,mul_zero,add_zero]
 have g:d+h≠0:=k ▸ pow_ne_zero 2 l;have o:2*spatialDegree U+1<= spatialDegree f:=u5M _ a
 have i (dn:d≠0):2*spatialDegree d<= spatialDegree f+2*spatialDegree U:=by
  have m:H≠0:=fun z=> dn (by unfold d;rw[z,zero_mul,umm])
  have c:=ujh (H*U) dn;rw[uc8 m a] at c;have e:=uCBK f a m A.layer.next_ne;change spatialDegree d<= spatialDegree H+spatialDegree U-1 at c;change 2*spatialDegree H<= spatialDegree f at e;linarith only[c,e]
 have j (hn:h≠0):2*spatialDegree h<= spatialDegree f+2*spatialDegree U:=by
  have en:=left_ne_zero_of_mul hn;unfold h;rw[uc8 en (pow_ne_zero _ a),udA a];dsimp only[η];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add];omega
 have n:2*spatialDegree (d+h)<= spatialDegree f+2*spatialDegree U:=by
  by_cases b:d=0
  .rw[b,zero_add]
   exact j (fun z=> g (by rw[b,z,zero_add]))
  by_cases h0:h=0
  .rw[h0,add_zero]
   exact i b
  have c:=le_max_iff.mp (ukm g);rcases c with c|c
  .have e:=i b
   omega
  .have e:=j h0
   omega
 rw[<-k,udA l] at n;change 4*spatialDegree A.discriminant<= spatialDegree f+2*spatialDegree U;omega
lemma uAec (A:NativeAlphaData s p q R T)(o:D.gj 1≠0)(c:q≠0)(x:A.P≠0)(j:R≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(On:rationalOdd (udN D)≠0):
  let y:=spatialDegree A.P;let dy:ℤ:=A.layer.den.natDegree;let t:ℤ:=(D.W_F:ℤ)-5242874;let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152;let φ:=spatialDegree (rationalOdd (udN D));let ε:=max 0 (spatialDegree (planeValue s)-wY)
  2*(y+spatialDegree R)<=2*dy+t-4 \/
   4*(y+spatialDegree R)<=4*dy+2*(h+t-φ)-ε-7:=by
 let b:=planeMap (D.gj 1);let v:=planeValue s;let i:=planeMap p/planeMap q;let P:=A.P;let G:=planeMap A.G;let γ:=planeMap (C A.gamma);let left:=rationalOdd (b*v);let right:=rationalOdd (b*i);let a:=γ*planeMap Ndom*R/G*P;have eq:left=right+a:=(A.uAHD c).1
 have g:a=left+right:=by
  rw[eq,add_comm right a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have w:(wY:ℤ)=1048575:=by decide
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have n:G≠0:=by
  have e:planeMap q=A.layer.next*G^2:=A.layer.wronskian;intro z;exact nz _ c (by rw[e,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have r:a≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) j) n) x;have gd:=A.G_degree o c q2 width
 have td:spatialDegree a=(1572864:ℤ)-(A.layer.den.natDegree:ℤ)+spatialDegree R+spatialDegree P:=by
  unfold a
  rw[uc8 (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) j) n) x,
   ufz (mul_ne_zero (mul_ne_zero γn Mn) j) n,
   uc8 (mul_ne_zero γn Mn) j,uc8 γn Mn]
  dsimp only[γ,G];rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,udu,gd]
  push_cast
  ring
 have ab (ln:left≠0):
   2*spatialDegree left<=(D.W_F:ℤ)-2*wY:=by
  have ld:left^2=planeMap ((D.Pj 1).comp (X^2)):=us8 s 1;have h:=congrArg spatialDegree ld;rw[udA ln,spatialDegree_algebraMap,ujX] at h;have f:=D.ulA 1;change 2*(D.Pj 1).natDegree<= D.W_F-2*wY at f;have wf:5*wY<= D.W_F+1:=D.hWF_lo;omega
 have aa (rn:right≠0):
   2*spatialDegree right<=((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have m:p≠0:=fun z=> rn (by
   unfold right i;rw[z,map_zero,zero_div,mul_zero];exact uwc umm)
  have d:=u5M (b*i) rn;unfold i at d
  rw[uc8 (nz _ o) (div_ne_zero (nz _ m) (nz _ c)),
   ufz (nz _ m) (nz _ c),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*spatialDegree right+1<=((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d;omega
 have plane:(left≠0/\spatialDegree a<= spatialDegree left) \/
   (right≠0/\spatialDegree a<= spatialDegree right):=by
  by_cases l:left=0
  .have rn:right≠0:=fun z=> r (by rw[g,l,z,zero_add])
   right
   refine ⟨rn,?_⟩;rw[g,l,zero_add]
  by_cases rz:right=0
  .left
   refine ⟨l,?_⟩;rw[g,rz,add_zero]
  have h:=ukm (g ▸ r);rw[<-g] at h;exact (le_max_iff.mp h).elim (fun h=> Or.inl ⟨l,h⟩) (fun h=> Or.inr ⟨rz,h⟩)
 rcases plane with ⟨ln,h⟩|⟨rn,h⟩
 .left
  have k:=ab ln;change 2*(spatialDegree P+spatialDegree R)<=2*(A.layer.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4;omega
 .right
  have m:p≠0:=fun z=> rn (by
   unfold right i;rw[z,map_zero,zero_div,mul_zero];exact uwc umm)
  have pc:=u2V s 2 0 p m p2;change 2*(p.natDegree:ℤ)+max 0 (spatialDegree v-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc;have qd:=utm o q c q2 width On;have rb:=aa rn
  change 4*(spatialDegree P+spatialDegree R)<=4*(A.layer.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
     spatialDegree (rationalOdd (udN D)))-max 0 (spatialDegree v-wY)-7
  omega
end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open ucP Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uAu6 (A:NativeAlphaData s p q R T):
  planeMap Ndom*A.P^2+planeMap A.Y*A.Q^2=A.layer.next*(planeMap A.G)^4:=by
 have b (p:K[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have a (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p];exact CharTwo.add_self_eq_zero _
 have der:A.Y.derivative=A.layer.den^4:=by
  change (alphaY (C A.eta) A.layer.num A.layer.den).derivative=_;simp only[alphaY,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have c:planeMap Ndom*(planeMap A.layer.den)^4=
   (planeMap (C A.gamma))^4*planeMap A.Y+(planeMap A.G)^4:=by
  have h:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;simpa only[map_mul,map_add,map_pow] using congrArg planeMap h
 change planeMap Ndom*rationalDerivative (A.layer.next*planeMap A.Y)+
  planeMap A.Y*rationalDerivative (planeMap Ndom*A.layer.next)=_
 rw[ugO,ugO,ufU,
   ufU,der,ue4.1,<-A.gamma_eq,C_pow,map_pow,map_pow]
 linear_combination A.layer.next*c+(planeMap Ndom*planeMap A.Y*rationalDerivative A.layer.next+
  A.layer.next*planeMap A.Y*(planeMap (C A.gamma))^4)*CharTwo.two_eq_zero (R:=E)
lemma uCDl (A:NativeAlphaData s p q R T)(x:L)(e:ext A.layer.next≠0)(a:ext (planeMap A.G)≠0)(f:ext (planeMap Ndom)≠0)(yn:ext (planeMap A.Y)≠0)(c:ext A.P≠0)(d:ext A.Q≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q)) <=
   ord x (ext A.layer.next)/2+2*ord x (ext (planeMap A.G)):=by
 have b:=congrArg ext A.uAu6;simp only[map_add,map_mul,map_pow] at b
 have g:=ulG x (mul_ne_zero f (pow_ne_zero 2 c)) (mul_ne_zero yn (pow_ne_zero 2 d))
  (b.symm ▸ mul_ne_zero e (pow_ne_zero _ a))
 rw[b,ord_mul _ e (pow_ne_zero _ a),ord_mul _ f (pow_ne_zero _ c),ord_mul _ yn (pow_ne_zero _ d),
   ord_pow _ a,ord_pow _ c,ord_pow _ d] at g
 have m:0<=ord x (ext (planeMap Ndom)):=by rw[ucj];positivity
 have y:0<=ord x (ext (planeMap A.Y)):=by rw[ucj];positivity
 omega
