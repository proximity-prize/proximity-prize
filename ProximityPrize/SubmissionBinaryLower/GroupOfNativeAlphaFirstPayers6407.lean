import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 600000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X : F[X]))
private lemma sq_inj {u v:E}(h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
lemma odd_add (u v:E):rationalOdd (u+v)=rationalOdd u+rationalOdd v:=by
 apply sq_inj;rw[add_pow_char _ _ 2];exact ufR u v
lemma uABR (l f:E):rationalOdd (l^2*f)=l*rationalOdd f:=by
 apply sq_inj;rw[mul_pow];change rationalDerivative (l^2*f)=l^2*rationalDerivative f;rw[ugO,(uh9 _).2 ⟨l,rfl⟩,zero_mul,zero_add]
lemma uBAK (u v:E):
  rationalOdd (u*v)=rationalEven u*rationalOdd v+rationalOdd u*rationalEven v:=by
 refine (u2o (a:=rationalEven u*rationalEven v+Xf*rationalOdd u*rationalOdd v) ?_).2
 conv_lhs=> rw[utC u,utC v]
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2];ring
noncomputable def alphaY (c yn yd:F[X]):F[X]:=
 yn^4+yd^4*(X+c^2*X^2)
noncomputable def alphaG (l ν yn yd:F[X]):F[X]:=ν*yd+l*yn
structure AlphaLayer (c l ν M:F[X])(f q:E) where
 num:F[X]
 den:F[X]
 den_ne:den≠0
 coprime:IsCoprime num den
 next:E
 next_ne:next≠0
 odd_eq:rationalOdd f=next*(ι den)^2
 even_eq:rationalEven f+ι c*Xf*rationalOdd f=next*(ι num)^2
 factor:f=next^2*ι (alphaY c num den)
 wronskian:q=next*(ι (alphaG l ν num den))^2
 locator:M*den^4=l^4*alphaY c num den+(alphaG l ν num den)^4
lemma uAo5 {c l ν M:F[X]}(f q:E)(o:l≠0)(m:M=ν^4+l^4*(X+c^2*X^2))(on:rationalOdd f≠0)(a:q=(ι l)^2*(rationalEven f+ι c*Xf*rationalOdd f)+(ι ν)^2*rationalOdd f)(i:rationalDerivative (q*rationalOdd f)=0):
  Nonempty (AlphaLayer c l ν M f q):=by
 let O:=rationalOdd f
 let V:=rationalEven f+ι c*Xf*O
 have r:O≠0:=on
 have p:ι l≠0:=fun h=> o ((IsFractionRing.injective F[X] E) (by simpa using h))
 obtain ⟨J,j⟩:=uAk4 q O on i
 change q=(ι l)^2*V+(ι ν)^2*O at a
 have g:((J+ι ν)/ι l)^2=V/O:=by
  rw[div_pow,add_pow_char _ _ 2,j,a]
  field_simp[r,p]
  linear_combination (ι ν)^2*O*CharTwo.two_eq_zero (R:=E)
 obtain ⟨yn,yd,ydn,cop,frac⟩:=uASm ((J+ι ν)/ι l)
 have d:ι yd≠0:=fun h=> ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 let b:=O/(ι yd)^2
 have e:O=b*(ι yd)^2:=(div_mul_cancel₀ _ (pow_ne_zero 2 d)).symm
 rw[frac,div_pow] at g
 have ve:V=b*(ι yn)^2:=by
  have v:=(div_eq_div_iff (pow_ne_zero 2 d) on).mp g
  unfold b
  field_simp[d]
  linear_combination -v
 have n:rationalEven f=V+ι c*Xf*O:=by
  dsimp[V]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 refine ⟨⟨yn,yd,ydn,cop,b,div_ne_zero on (pow_ne_zero 2 d),e,ve,?_,?_,?_⟩⟩
 .calc
   f=(rationalEven f)^2+Xf*O^2:=utC f
   _=_:=by
    rw[n,ve,e]
    simp only[alphaY,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
 .change q=(ι l)^2*V+(ι ν)^2*O at a
  rw[a,ve,e]
  simp only[alphaG,map_add,map_mul,add_pow_char _ _ 2]
  ring
 .rw[m]
  have k (u v:F[X]):(u+v)^4=u^4+v^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  simp only[alphaG,alphaY,k]
  linear_combination -(l^4*yn^4)*CharTwo.two_eq_zero (R:=F[X])
lemma uADl {c l ν M:F[X]}(a:M=ν^4+l^4*(X+c^2*X^2))(f:E):
  rationalOdd (ι M*f)=(ι l)^2*(rationalEven f+ι c*Xf*rationalOdd f)+(ι ν)^2*rationalOdd f:=by
 have m:ι M=((ι ν)^2+(ι l)^2*ι c*Xf)^2+Xf*((ι l)^2)^2:=by
  rw[a];simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2];ring
 obtain ⟨ev,od⟩:=u2o m;rw[uBAK,ev,od];ring
lemma uBTj {c l ν M:F[X]} {f q:E}(A:AlphaLayer c l ν M f q)(e:l≠0)(a:M=ν^4+l^4*(X+c^2*X^2))(un:rationalOdd A.next≠0)(d:rationalOdd ((rationalEven A.next+ι c*Xf*rationalOdd A.next)*rationalOdd A.next)=0):
  Nonempty (AlphaLayer c l ν M A.next (rationalOdd (ι M*A.next))):=by
 apply uAo5 _ _ e a un (uADl a A.next);let U:=rationalOdd A.next;let V:=rationalEven A.next+ι c*Xf*U;have z:rationalDerivative (V*U)=0:=by rw[rationalDerivative,d,zero_pow (by decide)]
 rw[uADl a];change rationalDerivative (((ι l)^2*V+(ι ν)^2*U)*U)=0;have b:(((ι l)^2*V+(ι ν)^2*U)*U)=(ι l)^2*(V*U)+(ι ν*U)^2:=by ring
 rw[b,ufR,
  (uh9 _).2 ⟨ι ν*U,rfl⟩,
  ugO,(uh9 _).2 ⟨ι l,rfl⟩,
  z,zero_mul,mul_zero,add_zero,add_zero]
lemma uAVt (c yn yd:F[X])(f:E):
  rationalOdd (f*ι (alphaY c yn yd)) =
   rationalOdd f*(ι yn)^2+(rationalEven f+ι c*Xf*rationalOdd f)*(ι yd)^2:=by
 have m:ι (alphaY c yn yd)=((ι yn)^2+(ι yd)^2*ι c*Xf)^2+Xf*((ι yd)^2)^2:=by
  simp only[alphaY,map_add,map_mul,map_pow,add_pow_char _ _ 2];ring
 obtain ⟨ev,od⟩:=u2o m;rw[uBAK,ev,od];ring
lemma uAo8 {c l ν M:F[X]} {f q:E}(A:AlphaLayer c l ν M f q)(B:AlphaLayer c l ν M A.next (rationalOdd (ι M*A.next))):
  rationalOdd (A.next*ι (alphaY c A.num A.den))=
   B.next*(ι (A.num*B.den+B.num*A.den))^2:=by
 rw[uAVt,B.even_eq,B.odd_eq,map_add,map_mul,map_mul,add_pow_char _ _ 2];ring
lemma uBTd {c l ν M:F[X]} {f q:E}(A:AlphaLayer c l ν M f q)(a:rationalDerivative q≠0):
  rationalOdd A.next≠0:=by
 intro h;apply a;change (rationalOdd q)^2=0;rw[A.wronskian,mul_comm A.next,uABR,h,mul_zero,zero_pow (by decide)]
lemma uBTh {c l ν M:F[X]} {f q:E}(A:AlphaLayer c l ν M f q)(a b v d R:E)(k:a*b=ι M*f)(m:q≠0)(g:v=d+(ι l)^2*ι M*a*R^2/q):
  let G:=ι (alphaG l ν A.num A.den)
  rationalOdd (b*v)=rationalOdd (b*d)+ι l*ι M*R/G*rationalOdd (A.next*ι (alphaY c A.num A.den)) /\
  rationalOdd (a*v)=rationalOdd (a*d)+ι l*a*R/(A.next*G)*rationalOdd (ι M*A.next):=by
 let G:=ι (alphaG l ν A.num A.den)
 have e:q=A.next*G^2:=A.wronskian
 have i:G≠0:=fun h=> m (by rw[e,h,zero_pow (by decide),mul_zero])
 have n:b*((ι l)^2*ι M*a*R^2/q)=(ι l*ι M*R/G)^2*(A.next*ι (alphaY c A.num A.den)):=by
  conv_lhs=> rw[e]
  field_simp[A.next_ne,i]
  have j:a*b=ι M*(A.next^2*ι (alphaY c A.num A.den)):=k.trans (congrArg (ι M*·) A.factor)
  linear_combination ((ι l)^2*ι M*R^2)*j
 have wa:a*((ι l)^2*ι M*a*R^2/q)=(ι l*a*R/(A.next*G))^2*(ι M*A.next):=by
  conv_lhs=> rw[e]
  field_simp[A.next_ne,i]
 constructor
 .rw[g,mul_add,odd_add,n,uABR]
 .rw[g,mul_add,odd_add,wa,uABR]
omit [PerfectRing F 2] in
lemma uic {c yn yd:F[X]}(e:IsCoprime yn yd):
  Separable (alphaY c yn yd):=by
 have b (p:F[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have a (p:F[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p];exact CharTwo.add_self_eq_zero _
 have der:(alphaY c yn yd).derivative=yd^4:=by
  simp only[alphaY,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have d:IsCoprime (alphaY c yn yd) (yd^4):=by
  obtain ⟨u,v,h⟩:IsCoprime (yn^4) (yd^4):=e.pow_left.pow_right;refine ⟨u,v-u*(X+c^2*X^2),?_⟩;unfold alphaY;linear_combination h
 rw[separable_def,der];exact d
omit [PerfectRing F 2] in
lemma uAo4 {c yn yd:F[X]}(a:IsCoprime yn yd):
  Squarefree (alphaY c yn yd):=
 (uic a).squarefree
lemma uBlx (c yn yd:F[X])(f:yd≠0)(d:E)(e:rationalOdd (d*ι (alphaY c yn yd))=0):
  rationalOdd ((rationalEven d+ι c*Xf*rationalOdd d)*rationalOdd d)=0:=by
 let U:=rationalOdd d;let V:=rationalEven d+ι c*Xf*U;have g:ι yd≠0:=fun h=> f ((IsFractionRing.injective F[X] E) (by simpa using h))
 rw[uAVt] at e;change U*(ι yn)^2+V*(ι yd)^2=0 at e
 have h:V*(ι yd)^2=U*(ι yn)^2:=
  ((eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)).symm
 have s:V*U=(U*ι yn/ι yd)^2:=by
  rw[div_pow];apply (eq_div_iff (pow_ne_zero 2 g)).mpr;linear_combination U*h
 exact (u2o (u:=V*U) (a:=U*ι yn/ι yd) (b:=0) (by simpa using s)).2
omit [PerfectRing F 2] in
lemma uAZa {c l ν M yn yd:F[X]}(b:M*yd^4=l^4*alphaY c yn yd+(alphaG l ν yn yd)^4)(R T:E):
  (ι yd*R+ι (alphaG l ν yn yd)*T)^4+(ι l)^4*ι (alphaY c yn yd)*T^4 =
   (ι yd)^4*(R^4+ι M*T^4):=by
 have a (u v:E):(u+v)^4=u^4+v^4:=by
  simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
 have h:=congrArg ι b;simp only[map_add,map_mul,map_pow] at h;rw[a,mul_pow,mul_pow];linear_combination -T^4*h
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY uu7 ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private lemma nsq_inj {u v:E}(h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
private lemma nz (a:K[X])(b:a≠0):planeMap a≠0:=
 fun h=> b ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))
private lemma uBeH {F:Type*} [Field F](M:F[X])(c:F)(h:M.derivative=C c):M.coeff 1=c:=by
 have e:=congrArg (fun P:F[X]=> P.coeff 0) h
 simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_zero] using e
attribute [local irreducible] Ndom
structure NativeAlphaData {D:ubN}(s:ubh D)(p q:K[X])(R T:E) where
 gamma:K
 eta:K
 nu:K[X]
 gamma_ne:gamma≠0
 gamma_eq:gamma^4=Ndom.coeff 1
 loc:Ndom=nu^4+(C gamma)^4*(X+(C eta)^2*X^2)
 layer:AlphaLayer (C eta) (C gamma) nu Ndom (udN D) (planeMap q)
 line:planeValue s=planeMap p/planeMap q+
  (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q
 nextOdd_ne:rationalOdd layer.next≠0
lemma uCZ7 {D:ubN}(s:ubh D)(p q:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(on:rationalOdd (udN D)≠0)(k:umN D q=0)(e:q.derivative≠0)(R T:E)(f:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  Nonempty (NativeAlphaData s p q R T):=by
 obtain ⟨gamma,gamma4,polar⟩:=u0r s p q p2 d R T f;obtain ⟨c0,c1,ν,c0n,mform,_,_,mn,md,_,_,_⟩:=Ndom_decomp;have j:Ndom.coeff 1=c0:=uBeH Ndom c0 md;have b:=gamma4.trans j;have c:gamma≠0:=fun h=> c0n (by rw[<-b,h,zero_pow (by decide)])
 let η:=(frobeniusEquiv K 2).symm (c1/c0);have η2:η^2=c1/c0:=frobeniusEquiv_symm_pow_p _ _ _;have o:gamma^4*η^2=c1:=by rw[b,η2,mul_comm,div_mul_cancel₀ _ c0n]
 have a:Ndom=ν^4+(C gamma)^4*(X+(C η)^2*X^2):=by
  have g:C (gamma^4)*(C (η^2)*(X:K[X])^2)=C c1*X^2:=by
   rw[<-mul_assoc,<-C_mul,o]
  rw[mform,<-C_pow,<-C_pow,mul_add,g,b];ring
 have n:planeMap Ndom*udN D=planeMap (D.gj 2*D.gj 1):=by
  unfold udN;rw[mul_comm,div_mul_cancel₀ _ (nz _ mn)]
 have wr:planeMap q=rationalOdd (planeMap Ndom*udN D):=by
  apply nsq_inj;change (planeMap q)^2=rationalDerivative (planeMap Ndom*udN D);rw[n,ufU,<-d,map_pow]
 have i:=wr.trans (uADl a (udN D));obtain ⟨L⟩:=uAo5 (udN D) (planeMap q) (C_ne_zero.mpr c) a on i k;have r:planeMap q≠0:=nz _ (fun h=> e (by rw[h,derivative_zero]))
 have m:rationalDerivative (planeMap q)≠0:=by
  rw[ufU];exact nz _ e
 have l:planeValue s=planeMap p/planeMap q+
   (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q:=by
  rw[<-add_div];apply (eq_div_iff r).mpr;linear_combination polar-(planeMap p)*CharTwo.two_eq_zero (R:=E)
 exact ⟨⟨gamma,η,ν,c,gamma4,a,L,l,uBTd L m⟩⟩
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
noncomputable def G (A:NativeAlphaData s p q R T):K[X]:=
 alphaG (C A.gamma) A.nu A.layer.num A.layer.den
noncomputable def «Y» (A:NativeAlphaData s p q R T):K[X]:=
 alphaY (C A.eta) A.layer.num A.layer.den
noncomputable def P (A:NativeAlphaData s p q R T):E:=
 rationalOdd (A.layer.next*planeMap A.Y)
noncomputable def Q (A:NativeAlphaData s p q R T):E:=
 rationalOdd (planeMap Ndom*A.layer.next)
noncomputable def discriminant (A:NativeAlphaData s p q R T):E:=
 let U:=rationalOdd A.layer.next
 rationalOdd ((rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*U)*U)
noncomputable def phi (A:NativeAlphaData s p q R T):E:=
 planeMap A.layer.den*R+planeMap A.G*T
lemma P_ne_of_discriminant_ne (A:NativeAlphaData s p q R T)(h:A.discriminant≠0):
  A.P≠0:=fun z=> h (uBlx _ _ _ A.layer.den_ne _ z)
lemma uAHD (A:NativeAlphaData s p q R T)(f:q≠0):
  let a:=planeMap (D.gj 2);let b:=planeMap (D.gj 1);let v:=planeValue s;let c:=planeMap p/planeMap q
  rationalOdd (b*v)=rationalOdd (b*c)+planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P /\
  rationalOdd (a*v)=rationalOdd (a*c)+planeMap (C A.gamma)*a*R/(A.layer.next*planeMap A.G)*A.Q:=by
 have d:Ndom≠0:=by
  obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=Ndom_decomp;exact hn
 have e:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
  unfold udN;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ d),map_mul]
 exact uBTh A.layer _ _ _ _ R e (nz _ f) A.line
lemma shifted_eq (A:NativeAlphaData s p q R T)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(d:r^2=(D.gj 1*D.gj 0).derivative)(a:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ud5 s q r=A.layer.next*A.phi^2:=by
 obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=Ndom_decomp;have comp:=(u4w s p q r p2 c d R T a).1;unfold ud5;rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ hn))];rw[phi,add_pow_char _ _ 2];have b:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;linear_combination R^2*A.layer.odd_eq+T^2*b
lemma uDKd (A:NativeAlphaData s p q R T)(a:A.discriminant=0):
  ∃ B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
   A.P=B.next*(planeMap (A.layer.num*B.den+B.num*A.layer.den))^2 /\
   Squarefree (alphaY (C A.eta) B.num B.den):=by
 obtain ⟨B⟩:=uBTj A.layer (C_ne_zero.mpr A.gamma_ne) A.loc A.nextOdd_ne a;exact ⟨B,uAo8 A.layer B,uAo4 B.coprime⟩
end NativeAlphaData
lemma uCZe {D:ubN}(s:ubh D)(p q:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(f:q^2=(D.gj 2*D.gj 1).derivative)(on:rationalOdd (udN D)≠0)(d:umN D q=0)(g:q.derivative≠0)(R T:E)(c:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ A:NativeAlphaData s p q R T,
   Squarefree A.Y /\
   ((A.discriminant≠0/\A.P≠0) \/
    ∃ B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
     A.discriminant=0 /\
     (let W:=A.layer.num*B.den+B.num*A.layer.den
      let e:=alphaG (C A.gamma) A.nu B.num B.den;let b:=alphaY (C A.eta) B.num B.den;let Φz:=planeMap B.den*R+planeMap e*T
      A.P=B.next*(planeMap W)^2/\Squarefree b /\
       Φz^4+(planeMap (C A.gamma))^4*planeMap b*T^4=
        (planeMap B.den)^4*(R^4+planeMap Ndom*T^4))):=by
 obtain ⟨A⟩:=uCZ7 s p q p2 f on d g R T c;refine ⟨A,uAo4 A.layer.coprime,?_⟩
 by_cases a:A.discriminant=0
 .obtain ⟨B,Peq,Ysf⟩:=A.uDKd a
  exact Or.inr ⟨B,a,Peq,Ysf,uAZa B.locator R T⟩
 .exact Or.inl ⟨a,A.P_ne_of_discriminant_ne a⟩
end
section
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
section Generic
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
lemma uwc {u:E}(h:rationalDerivative u=0):rationalOdd u=0:=by
 by_contra z
 exact pow_ne_zero 2 z h
lemma uADm (x:F)(u:E)(n:ℤ)(h:n<= ord x u)(b:rationalOdd u≠0):n/2<= ord x (rationalOdd u):=by
 have a:rationalDerivative u≠0:=pow_ne_zero _ b;have un:u≠0:=fun z=> a (by rw[z,umm])
 have e:=usS x un a n h;change n-n%2<= ord x ((rationalOdd u)^2) at e;rw[ord_pow x b] at e;change n-n%2<=2*ord x (rationalOdd u) at e;omega
lemma uAo6 (x:F)(u:E)(n:ℤ)(h:u=0\/n<= ord x u):
  rationalOdd u=0\/n/2<= ord x (rationalOdd u):=by
 by_cases a:rationalOdd u=0
 .exact Or.inl a
 have un:u≠0:=fun z=> a (uwc (by rw[z,umm]))
 exact Or.inr (uADm x u n (h.resolve_left un) a)
private lemma uARg (x:F)(u v:E)(n:ℤ)(h:n<= ord x u)(b:0<= ord x v):
  u*v^2=0\/n<= ord x (u*v^2):=by
 by_cases un:u=0
 .exact Or.inl (by rw[un,zero_mul])
 by_cases a:v=0
 .exact Or.inl (by rw[a,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 rw[ord_mul x un (pow_ne_zero _ a),ord_pow x a];exact Or.inr (by omega)
lemma uBTg (x:F) {f V P Q C yn yd nu gamma eta:E}(fN:f≠0)(b:C≠0)(gn:gamma≠0)(g0:ord x gamma=0)(ah:0<= ord x eta)(ny:0<= ord x yn)(dy:0<= ord x yd)(ag:0<= ord x nu)(aa:(yd≠0/\ord x yd=0)\/(yn≠0/\ord x yn=0))(w:V=rationalEven f+eta*ι (Polynomial.X:F[X])*rationalOdd f)(j:P=rationalOdd f*yn^2+V*yd^2)(ab:Q=gamma^2*V+nu^2*rationalOdd f)(i:C=rationalOdd (V*rationalOdd f)):
  P≠0/\Q≠0 /\
  let d:=ord x f/2
  d<= ord x P/\d<= ord x Q /\
  d+(ord x P-d)/2<= ord x C/\d+(ord x Q-d)/2<= ord x C:=by
 let U:=rationalOdd f;let g:=rationalEven f;let d:=ord x f/2
 have un:U≠0:=fun z=> b (by
  rw[i,show rationalOdd f=0 from z,mul_zero];exact uwc umm)
 have vn:V≠0:=fun z=> b (by rw[i,z,zero_mul];exact uwc umm)
 have hu:d<= ord x U:=uADm x f (ord x f) le_rfl un;have xx:0<= ord x (ι (Polynomial.X:F[X])):=by rw[ord_algebraMap];positivity
 have y:ι (Polynomial.X:F[X])≠0:=fun e=> X_ne_zero
  ((IsFractionRing.injective F[X] E) (by simpa using e))
 have af:g=0\/d<= ord x g:=by
  by_cases en:g=0
  .exact Or.inl en
  have ac:f=g^2+ι (Polynomial.X:F[X])*U^2:=utC f
  have t:g^2=f+ι (Polynomial.X:F[X])*U^2:=by
   rw[ac,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have k:2*d<= ord x f:=by unfold d;omega
  have n:2*d<= ord x (ι (Polynomial.X:F[X])*U^2):=by
   rw[ord_mul x y (pow_ne_zero _ un),ord_pow x un];omega
  have l:=uhn x (t ▸ pow_ne_zero 2 en) (Or.inr k) (Or.inr n);rw[min_self,<-t,ord_pow x en] at l;exact Or.inr (by omega)
 have hv:d<= ord x V:=by
  have h:eta*ι (Polynomial.X:F[X])*U=0\/d<= ord x (eta*ι (Polynomial.X:F[X])*U):=by
   by_cases s:eta=0
   .exact Or.inl (by rw[s,zero_mul,zero_mul])
   rw[ord_mul x (mul_ne_zero s y) un,ord_mul x s y];exact Or.inr (by omega)
  change V=g+eta*ι (Polynomial.X:F[X])*U at w;have l:=uhn x (w ▸ vn) af h;rwa [min_self,<-w] at l
 have o:rationalOdd (U*P)=yd*C:=by
  rw[j,show U*(rationalOdd f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only[U];ring,
   odd_add,uABR,uwc (uhJ _),zero_add,<-i]
 have p:rationalOdd (V*P)=yn*C:=by
  rw[j,show V*(rationalOdd f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only[U];ring,
   odd_add,uABR,uwc (uhJ _),add_zero,<-i]
 have r:rationalOdd (U*Q)=gamma*C:=by
  rw[ab,show U*(gamma^2*V+nu^2*rationalOdd f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only[U];ring,
   odd_add,uABR,uwc (uhJ _),add_zero,<-i]
 have v:rationalOdd (0:E)=0:=uwc umm
 have q:P≠0:=by
  intro z;rcases aa with ⟨yn,yo⟩|⟨yn,yo⟩
  .rw[z,mul_zero,v] at o
   exact mul_ne_zero yn b o.symm
  .rw[z,mul_zero,v] at p
   exact mul_ne_zero yn b p.symm
 have qn:Q≠0:=by
  intro z;rw[z,mul_zero,v] at r;exact mul_ne_zero gn b r.symm
 have ad:d<= ord x P:=by
  change P=U*yn^2+V*yd^2 at j
  have a:=uhn x (j ▸ q)
   (uARg x U yn d hu ny) (uARg x V yd d hv dy)
  rwa [min_self,<-j] at a
 have ae:d<= ord x Q:=by
  have eq:Q=V*gamma^2+U*nu^2:=by rw[ab];dsimp only[U];ring
  have a:=uhn x (eq ▸ qn)
   (uARg x V gamma d hv (by omega))
   (uARg x U nu d hu ag)
  rwa [min_self,<-eq] at a
 have cP:d+(ord x P-d)/2<= ord x C:=by
  rcases aa with ⟨yn,yo⟩|⟨yn,yo⟩
  .have m:rationalOdd (U*P)≠0:=o.symm ▸ mul_ne_zero yn b
   have c:=uADm x (U*P) (d+ord x P) (by rw[ord_mul x un q];omega) m
   rw[o,ord_mul x yn b,yo,zero_add] at c;omega
  .have m:rationalOdd (V*P)≠0:=p.symm ▸ mul_ne_zero yn b
   have c:=uADm x (V*P) (d+ord x P) (by rw[ord_mul x vn q];omega) m
   rw[p,ord_mul x yn b,yo,zero_add] at c;omega
 have cQ:d+(ord x Q-d)/2<= ord x C:=by
  have m:rationalOdd (U*Q)≠0:=r.symm ▸ mul_ne_zero gn b;have c:=uADm x (U*Q) (d+ord x Q) (by rw[ord_mul x un qn];omega) m
  rw[r,ord_mul x gn b,g0,zero_add] at c;omega
 exact ⟨q,qn,ad,ae,cP,cQ⟩
