import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 600000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X:F[X]))
private theorem sq_inj {u v:E} (h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
theorem odd_add (u v:E):xvp (u+v)=xvp u+xvp v:=by
 apply sq_inj
 rw[add_pow_char _ _ 2]
 exact ufR u v
theorem zv5 (l f:E):xvp (l^2*f)=l*xvp f:=by
 apply sq_inj
 rw[mul_pow]
 change xmE (l^2*f)=l^2*xmE f
 rw[ugO,(uh9 _).2 ⟨l,rfl⟩,zero_mul,zero_add]
theorem zv7 (u v:E):
  xvp (u*v)=xvu u*xvp v+xvp u*xvu v:=by
 refine (u2o (a:=xvu u*xvu v+Xf*xvp u*xvp v) ?_).2
 conv_lhs=> rw[utC u,utC v]
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
noncomputable def k3t (c yn yd:F[X]):F[X]:=
 yn^4+yd^4*(X+c^2*X^2)
noncomputable def k3u (l ν yn yd:F[X]):F[X]:=ν*yd+l*yn
structure AlphaLayer (c l ν M:F[X]) (f q:E) where
 num:F[X]
 den:F[X]
 den_ne:den≠0
 coprime:IsCoprime num den
 next:E
 next_ne:next≠0
 odd_eq:xvp f=next*(ι den)^2
 even_eq:xvu f+ι c*Xf*xvp f=next*(ι num)^2
 factor:f=next^2*ι (k3t c num den)
 wronskian:q=next*(ι (k3u l ν num den))^2
 locator:M*den^4=l^4*k3t c num den+(k3u l ν num den)^4
theorem zv8 {c l ν M:F[X]} (f q:E) (ln:l≠0)
  (loc:M=ν^4+l^4*(X+c^2*X^2)) (on:xvp f≠0)
  (qform:q=(ι l)^2*(xvu f+ι c*Xf*xvp f)+(ι ν)^2*xvp f)
  (flat:xmE (q*xvp f)=0):
  Nonempty (AlphaLayer c l ν M f q):=by
 let O:=xvp f
 let V:=xvu f+ι c*Xf*O
 have oN:O≠0:=on
 have nl:ι l≠0:=fun h=> ln ((IsFractionRing.injective F[X] E) (by simpa using h))
 obtain ⟨J,j⟩:=Jnj q O on flat
 change q=(ι l)^2*V+(ι ν)^2*O at qform
 have vr:((J+ι ν)/ι l)^2=V/O:=by
  rw[div_pow,add_pow_char _ _ 2,j,qform]
  field_simp[oN,nl]
  linear_combination (ι ν)^2*O*CharTwo.two_eq_zero (R:=E)
 obtain ⟨yn,yd,ydn,cop,frac⟩:=Jkd ((J+ι ν)/ι l)
 have nd:ι yd≠0:=fun h=> ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 let f₁:=O/(ι yd)^2
 have odd:O=f₁*(ι yd)^2:=(div_mul_cancel₀ _ (pow_ne_zero 2 nd)).symm
 rw[frac,div_pow] at vr
 have ve:V=f₁*(ι yn)^2:=by
  have v:=(div_eq_div_iff (pow_ne_zero 2 nd) on).mp vr
  unfold f₁
  field_simp[nd]
  linear_combination -v
 have ev:xvu f=V+ι c*Xf*O:=by
  dsimp[V]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 refine ⟨⟨yn,yd,ydn,cop,f₁,div_ne_zero on (pow_ne_zero 2 nd),odd,ve,?_,?_,?_⟩⟩
 ·calc
   f=(xvu f)^2+Xf*O^2:=utC f
   _=_:=by
    rw[ev,ve,odd]
    simp only[k3t,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
 ·change q=(ι l)^2*V+(ι ν)^2*O at qform
  rw[qform,ve,odd]
  simp only[k3u,map_add,map_mul,add_pow_char _ _ 2]
  ring
 ·rw[loc]
  have four (u v:F[X]):(u+v)^4=u^4+v^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  simp only[k3u,k3t,four]
  linear_combination -(l^4*yn^4)*CharTwo.two_eq_zero (R:=F[X])
theorem k3v {c l ν M:F[X]}
  (loc:M=ν^4+l^4*(X+c^2*X^2)) (f:E):
  xvp (ι M*f)=(ι l)^2*(xvu f+ι c*Xf*xvp f)+(ι ν)^2*xvp f:=by
 have m:ι M=((ι ν)^2+(ι l)^2*ι c*Xf)^2+Xf*((ι l)^2)^2:=by
  rw[loc]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain ⟨ev,od⟩:=u2o m
 rw[zv7,ev,od]
 ring
theorem zva {c l ν M:F[X]} {f q:E} (A:AlphaLayer c l ν M f q)
  (ln:l≠0) (loc:M=ν^4+l^4*(X+c^2*X^2))
  (un:xvp A.next≠0)
  (flat:xvp ((xvu A.next+ι c*Xf*xvp A.next)*xvp A.next)=0):
  Nonempty (AlphaLayer c l ν M A.next (xvp (ι M*A.next))):=by
 apply zv8 _ _ ln loc un (k3v loc A.next)
 let U:=xvp A.next
 let V:=xvu A.next+ι c*Xf*U
 have z:xmE (V*U)=0:=by rw[xmE,flat,zero_pow (by decide)]
 rw[k3v loc]
 change xmE (((ι l)^2*V+(ι ν)^2*U)*U)=0
 have split:(((ι l)^2*V+(ι ν)^2*U)*U)=(ι l)^2*(V*U)+(ι ν*U)^2:=by ring
 rw[split,ufR,
  (uh9 _).2 ⟨ι ν*U,rfl⟩,
  ugO,(uh9 _).2 ⟨ι l,rfl⟩,
  z,zero_mul,mul_zero,add_zero,add_zero]
theorem k3w (c yn yd:F[X]) (f:E):
  xvp (f*ι (k3t c yn yd)) =
   xvp f*(ι yn)^2+(xvu f+ι c*Xf*xvp f)*(ι yd)^2:=by
 have m:ι (k3t c yn yd)=((ι yn)^2+(ι yd)^2*ι c*Xf)^2+Xf*((ι yd)^2)^2:=by
  simp only[k3t,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain ⟨ev,od⟩:=u2o m
 rw[zv7,ev,od]
 ring
theorem k3y {c l ν M:F[X]} {f q:E}
  (A:AlphaLayer c l ν M f q)
  (B:AlphaLayer c l ν M A.next (xvp (ι M*A.next))):
  xvp (A.next*ι (k3t c A.num A.den))=
   B.next*(ι (A.num*B.den+B.num*A.den))^2:=by
 rw[k3w,B.even_eq,B.odd_eq,map_add,map_mul,map_mul,add_pow_char _ _ 2]
 ring
theorem zvb {c l ν M:F[X]} {f q:E}
  (A:AlphaLayer c l ν M f q) (dn:xmE q≠0):
  xvp A.next≠0:=by
 intro h
 apply dn
 change (xvp q)^2=0
 rw[A.wronskian,mul_comm A.next,zv5,h,mul_zero,zero_pow (by decide)]
theorem zvc {c l ν M:F[X]} {f q:E}
  (A:AlphaLayer c l ν M f q) (a b v v₀ R:E)
  (ab:a*b=ι M*f) (qn:q≠0)
  (line:v=v₀+(ι l)^2*ι M*a*R^2/q):
  let G:=ι (k3u l ν A.num A.den)
  xvp (b*v)=xvp (b*v₀)+ι l*ι M*R/G*xvp (A.next*ι (k3t c A.num A.den))/\
  xvp (a*v)=xvp (a*v₀)+ι l*a*R/(A.next*G)*xvp (ι M*A.next):=by
 let G:=ι (k3u l ν A.num A.den)
 have qeq:q=A.next*G^2:=A.wronskian
 have gn:G≠0:=fun h=> qn (by rw[qeq,h,zero_pow (by decide),mul_zero])
 have wb:b*((ι l)^2*ι M*a*R^2/q)=(ι l*ι M*R/G)^2*(A.next*ι (k3t c A.num A.den)):=by
  conv_lhs=> rw[qeq]
  field_simp[A.next_ne,gn]
  have fEq:a*b=ι M*(A.next^2*ι (k3t c A.num A.den)):=ab.trans (congrArg (ι M*·) A.factor)
  linear_combination ((ι l)^2*ι M*R^2)*fEq
 have wa:a*((ι l)^2*ι M*a*R^2/q)=(ι l*a*R/(A.next*G))^2*(ι M*A.next):=by
  conv_lhs=> rw[qeq]
  field_simp[A.next_ne,gn]
 constructor
 ·rw[line,mul_add,odd_add,wb,zv5]
 ·rw[line,mul_add,odd_add,wa,zv5]
omit [PerfectRing F 2] in
theorem uic {c yn yd:F[X]} (cop:IsCoprime yn yd):
  Separable (k3t c yn yd):=by
 have der₄ (p:F[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have der₂ (p:F[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der:(k3t c yn yd).derivative=yd^4:=by
  simp only[k3t,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have cop':IsCoprime (k3t c yn yd) (yd^4):=by
  obtain ⟨u,v,h⟩:IsCoprime (yn^4) (yd^4):=cop.pow_left.pow_right
  refine ⟨u,v-u*(X+c^2*X^2),?_⟩
  unfold k3t
  linear_combination h
 rw[separable_def,der]
 exact cop'
omit [PerfectRing F 2] in
theorem zv9 {c yn yd:F[X]} (cop:IsCoprime yn yd):
  Squarefree (k3t c yn yd):=
 (uic cop).squarefree
theorem zvd (c yn yd:F[X]) (ydn:yd≠0) (f₁:E)
  (Pzero:xvp (f₁*ι (k3t c yn yd))=0):
  xvp ((xvu f₁+ι c*Xf*xvp f₁)*xvp f₁)=0:=by
 let U:=xvp f₁
 let V:=xvu f₁+ι c*Xf*U
 have nd:ι yd≠0:=fun h=> ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 rw[k3w] at Pzero
 change U*(ι yn)^2+V*(ι yd)^2=0 at Pzero
 have h:V*(ι yd)^2=U*(ι yn)^2:=
  ((eq_neg_of_add_eq_zero_left Pzero).trans (CharTwo.neg_eq _)).symm
 have s:V*U=(U*ι yn/ι yd)^2:=by
  rw[div_pow]
  apply (eq_div_iff (pow_ne_zero 2 nd)).mpr
  linear_combination U*h
 exact (u2o (u:=V*U) (a:=U*ι yn/ι yd) (b:=0) (by simpa using s)).2
omit [PerfectRing F 2] in
theorem k3x {c l ν M yn yd:F[X]}
  (loc:M*yd^4=l^4*k3t c yn yd+(k3u l ν yn yd)^4)
  (R T:E):
  (ι yd*R+ι (k3u l ν yn yd)*T)^4+(ι l)^4*ι (k3t c yn yd)*T^4 =
   (ι yd)^4*(R^4+ι M*T^4):=by
 have four (u v:E):(u+v)^4=u^4+v^4:=by
  simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
 have h:=congrArg ι loc
 simp only[map_add,map_mul,map_pow] at h
 rw[four,mul_pow,mul_pow]
 linear_combination -T^4*h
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
local notation (priority:=high) "X" => Polynomial.X
private theorem nsq_inj {u v:E} (h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun h=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))
private theorem a8 {F:Type*} [Field F] (M:F[X]) (c:F)
  (h:M.derivative=C c):M.coeff 1=c:=by
 have e:=congrArg (fun P:F[X]=> P.coeff 0) h
 simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_zero] using e
attribute [local irreducible] Ndom
structure NativeAlphaData {D:ubN} (s:ubh D) (p q:K[X]) (R T:E) where
 gamma:K
 eta:K
 nu:K[X]
 gamma_ne:gamma≠0
 gamma_eq:gamma^4=Ndom.coeff 1
 loc:Ndom=nu^4+(C gamma)^4*(X+(C eta)^2*X^2)
 layer:AlphaLayer (C eta) (C gamma) nu Ndom (udN D) (planeMap q)
 line:planeValue s=planeMap p/planeMap q+
  (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q
 nextOdd_ne:xvp layer.next≠0
theorem zve {D:ubN} (s:ubh D) (p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (on:xvp (udN D)≠0)
  (flat:umN D q=0) (qd:q.derivative≠0)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  Nonempty (NativeAlphaData s p q R T):=by
 obtain ⟨gamma,a9,polar⟩:=u0r s p q p2 q2 R T normal
 obtain ⟨c0,c1,ν,aj,mform,_,_,mn,md,_,_,_⟩:=kTC
 have ai:Ndom.coeff 1=c0:=a8 Ndom c0 md
 have g4:=a9.trans ai
 have gn:gamma≠0:=fun h=> aj (by rw[←g4,h,zero_pow (by decide)])
 let η:=(frobeniusEquiv K 2).symm (c1/c0)
 have η2:η^2=c1/c0:=frobeniusEquiv_symm_pow_p _ _ _
 have cx:gamma^4*η^2=c1:=by rw[g4,η2,mul_comm,div_mul_cancel₀ _ aj]
 have loc:Ndom=ν^4+(C gamma)^4*(X+(C η)^2*X^2):=by
  have cross:C (gamma^4)*(C (η^2)*(X:K[X])^2)=C c1*X^2:=by
   rw[←mul_assoc,←C_mul,cx]
  rw[mform,←C_pow,←C_pow,mul_add,cross,g4]
  ring
 have ab:planeMap Ndom*udN D=planeMap (D.gj 2*D.gj 1):=by
  unfold udN
  rw[mul_comm,div_mul_cancel₀ _ (nz _ mn)]
 have wr:planeMap q=xvp (planeMap Ndom*udN D):=by
  apply nsq_inj
  change (planeMap q)^2=xmE (planeMap Ndom*udN D)
  rw[ab,ufU,←q2,map_pow]
 have qform:=wr.trans (k3v loc (udN D))
 obtain ⟨L⟩:=zv8 (udN D) (planeMap q) (C_ne_zero.mpr gn) loc on qform flat
 have qn:planeMap q≠0:=nz _ (fun h=> qd (by rw[h,derivative_zero]))
 have qdn:xmE (planeMap q)≠0:=by
  rw[ufU]
  exact nz _ qd
 have line:planeValue s=planeMap p/planeMap q+
   (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q:=by
  rw[←add_div]
  apply (eq_div_iff qn).mpr
  linear_combination polar-(planeMap p)*CharTwo.two_eq_zero (R:=E)
 exact ⟨⟨gamma,η,ν,gn,a9,loc,L,line,zvb L qdn⟩⟩
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
noncomputable def G (A:NativeAlphaData s p q R T):K[X]:=
 k3u (C A.gamma) A.nu A.layer.num A.layer.den
noncomputable def «Y» (A:NativeAlphaData s p q R T):K[X]:=
 k3t (C A.eta) A.layer.num A.layer.den
noncomputable def P (A:NativeAlphaData s p q R T):E:=
 xvp (A.layer.next*planeMap A.Y)
noncomputable def Q (A:NativeAlphaData s p q R T):E:=
 xvp (planeMap Ndom*A.layer.next)
noncomputable def discriminant (A:NativeAlphaData s p q R T):E:=
 let U:=xvp A.layer.next
 xvp ((xvu A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*U)*U)
noncomputable def phi (A:NativeAlphaData s p q R T):E:=
 planeMap A.layer.den*R+planeMap A.G*T
theorem P_ne_of_discriminant_ne (A:NativeAlphaData s p q R T) (h:A.discriminant≠0):
 A.P≠0:=fun z=> h (zvd _ _ _ A.layer.den_ne _ z)
theorem uAHD (A:NativeAlphaData s p q R T) (qn:q≠0):
  let a:=planeMap (D.gj 2)
  let b:=planeMap (D.gj 1)
  let v:=planeValue s
  let v₀:=planeMap p/planeMap q
  xvp (b*v)=xvp (b*v₀)+planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P/\
  xvp (a*v)=xvp (a*v₀)+planeMap (C A.gamma)*a*R/(A.layer.next*planeMap A.G)*A.Q:=by
 have Mne:Ndom≠0:=by
  obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=kTC
  exact hn
 have ab:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
  unfold udN
  rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mne),map_mul]
 exact zvc A.layer _ _ _ _ R ab (nz _ qn) A.line
theorem shifted_eq (A:NativeAlphaData s p q R T) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ud5 s q r=A.layer.next*A.phi^2:=by
 obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=kTC
 have comp:=(u4w s p q r p2 q2 r2 R T normal).1
 unfold ud5
 rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ hn))]
 rw[phi,add_pow_char _ _ 2]
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 linear_combination R^2*A.layer.odd_eq+T^2*qeq
theorem uDKd (A:NativeAlphaData s p q R T) (flat:A.discriminant=0):
  ∃ B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
   A.P=B.next*(planeMap (A.layer.num*B.den+B.num*A.layer.den))^2/\
   Squarefree (k3t (C A.eta) B.num B.den):=by
 obtain ⟨B⟩:=zva A.layer (C_ne_zero.mpr A.gamma_ne) A.loc A.nextOdd_ne flat
 exact ⟨B,k3y A.layer B,zv9 B.coprime⟩
end NativeAlphaData
theorem k3A {D:ubN} (s:ubh D) (p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (on:xvp (udN D)≠0)
  (flat:umN D q=0) (qd:q.derivative≠0)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ A:NativeAlphaData s p q R T,
   Squarefree A.Y/\
   ((A.discriminant≠0/\A.P≠0)\/
    ∃ B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
     A.discriminant=0/\
     (let W:=A.layer.num*B.den+B.num*A.layer.den
      let gg:=k3u (C A.gamma) A.nu B.num B.den
      let Y₁:=k3t (C A.eta) B.num B.den
      let Φz:=planeMap B.den*R+planeMap gg*T
      A.P=B.next*(planeMap W)^2/\Squarefree Y₁ /\
       Φz^4+(planeMap (C A.gamma))^4*planeMap Y₁*T^4=
        (planeMap B.den)^4*(R^4+planeMap Ndom*T^4))):=by
 obtain ⟨A⟩:=zve s p q p2 q2 on flat qd R T normal
 refine ⟨A,zv9 A.layer.coprime,?_⟩
 by_cases hz:A.discriminant=0
 ·obtain ⟨B,Peq,Ysf⟩:=A.uDKd hz
  exact Or.inr ⟨B,hz,Peq,Ysf,k3x B.locator R T⟩
 ·exact Or.inl ⟨hz,A.P_ne_of_discriminant_ne hz⟩
end
section
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
section Generic
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
theorem uwc {u:E} (h:xmE u=0):xvp u=0:=by
 by_contra z
 exact pow_ne_zero 2 z h
theorem zv6 (x:F) (u:E) (n:ℤ) (h:n<=ord x u)
  (hn:xvp u≠0):n/2<=ord x (xvp u):=by
 have dn:xmE u≠0:=pow_ne_zero _ hn
 have un:u≠0:=fun z=> dn (by rw[z,umm])
 have e:=usS x un dn n h
 change n-n%2<=ord x ((xvp u)^2) at e
 rw[ord_pow x hn] at e
 change n-n%2<=2*ord x (xvp u) at e
 omega
theorem k3z (x:F) (u:E) (n:ℤ) (h:u=0\/n<=ord x u):
  xvp u=0\/n/2<=ord x (xvp u):=by
 by_cases zn:xvp u=0
 ·exact Or.inl zn
 have un:u≠0:=fun z=> zn (uwc (by rw[z,umm]))
 exact Or.inr (zv6 x u n (h.resolve_left un) zn)
private theorem a7 (x:F) (u v:E) (n:ℤ)
  (h:n<=ord x u) (v0:0<=ord x v):
  u*v^2=0\/n<=ord x (u*v^2):=by
 by_cases un:u=0
 ·exact Or.inl (by rw[un,zero_mul])
 by_cases vn:v=0
 ·exact Or.inl (by rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 rw[ord_mul x un (pow_ne_zero _ vn),ord_pow x vn]
 exact Or.inr (by omega)
theorem k3B (x:F) {f V P Q C yn yd nu gamma eta:E}
  (fN:f≠0) (Cn:C≠0) (gn:gamma≠0)
  (g0:ord x gamma=0) (eta0:0<=ord x eta)
  (ny:0<=ord x yn) (dy:0<=ord x yd) (vnu:0<=ord x nu)
  (ynYd:(yd≠0/\ord x yd=0)\/(yn≠0/\ord x yn=0))
  (Veq:V=xvu f+eta*ι (Polynomial.X:F[X])*xvp f)
  (Peq:P=xvp f*yn^2+V*yd^2) (Qeq:Q=gamma^2*V+nu^2*xvp f)
  (Ceq:C=xvp (V*xvp f)):
  P≠0/\Q≠0/\
  let d:=ord x f/2
  d<=ord x P/\d<=ord x Q/\
  d+(ord x P-d)/2<=ord x C/\d+(ord x Q-d)/2<=ord x C:=by
 let U:=xvp f
 let ev:=xvu f
 let d:=ord x f/2
 have un:U≠0:=fun z=> Cn (by
  rw[Ceq,show xvp f=0 from z,mul_zero]
  exact uwc umm)
 have vn:V≠0:=fun z=> Cn (by rw[Ceq,z,zero_mul];exact uwc umm)
 have hu:d<=ord x U:=zv6 x f (ord x f) le_rfl un
 have xx:0<=ord x (ι (Polynomial.X:F[X])):=by rw[ord_algebraMap];positivity
 have exn:ι (Polynomial.X:F[X])≠0:=fun e=> X_ne_zero
  ((IsFractionRing.injective F[X] E) (by simpa using e))
 have vex:ev=0\/d<=ord x ev:=by
  by_cases en:ev=0
  ·exact Or.inl en
  have decomp:f=ev^2+ι (Polynomial.X:F[X])*U^2:=utC f
  have t:ev^2=f+ι (Polynomial.X:F[X])*U^2:=by
   rw[decomp,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have k:2*d<=ord x f:=by unfold d;omega
  have n:2*d<=ord x (ι (Polynomial.X:F[X])*U^2):=by
   rw[ord_mul x exn (pow_ne_zero _ un),ord_pow x un]
   omega
  have l:=uhn x (t ▸ pow_ne_zero 2 en) (Or.inr k) (Or.inr n)
  rw[min_self,←t,ord_pow x en] at l
  exact Or.inr (by omega)
 have hv:d<=ord x V:=by
  have h:eta*ι (Polynomial.X:F[X])*U=0\/d<=ord x (eta*ι (Polynomial.X:F[X])*U):=by
   by_cases etan:eta=0
   ·exact Or.inl (by rw[etan,zero_mul,zero_mul])
   rw[ord_mul x (mul_ne_zero etan exn) un,ord_mul x etan exn]
   exact Or.inr (by omega)
  change V=ev+eta*ι (Polynomial.X:F[X])*U at Veq
  have l:=uhn x (Veq ▸ vn) vex h
  rwa [min_self,←Veq] at l
 have pU:xvp (U*P)=yd*C:=by
  rw[Peq,show U*(xvp f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only[U];ring,
   odd_add,zv5,uwc (uhJ _),zero_add,←Ceq]
 have pV:xvp (V*P)=yn*C:=by
  rw[Peq,show V*(xvp f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only[U];ring,
   odd_add,zv5,uwc (uhJ _),add_zero,←Ceq]
 have qU:xvp (U*Q)=gamma*C:=by
  rw[Qeq,show U*(gamma^2*V+nu^2*xvp f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only[U];ring,
   odd_add,zv5,uwc (uhJ _),add_zero,←Ceq]
 have a9:xvp (0:E)=0:=uwc umm
 have pn:P≠0:=by
  intro z
  rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
  ·rw[z,mul_zero,a9] at pU
   exact mul_ne_zero yn Cn pU.symm
  ·rw[z,mul_zero,a9] at pV
   exact mul_ne_zero yn Cn pV.symm
 have qn:Q≠0:=by
  intro z
  rw[z,mul_zero,a9] at qU
  exact mul_ne_zero gn Cn qU.symm
 have pBound:d<=ord x P:=by
  change P=U*yn^2+V*yd^2 at Peq
  have a:=uhn x (Peq ▸ pn)
   (a7 x U yn d hu ny) (a7 x V yd d hv dy)
  rwa [min_self,←Peq] at a
 have qBound:d<=ord x Q:=by
  have eq:Q=V*gamma^2+U*nu^2:=by rw[Qeq];dsimp only[U];ring
  have a:=uhn x (eq ▸ qn)
   (a7 x V gamma d hv (by omega))
   (a7 x U nu d hu vnu)
  rwa [min_self,←eq] at a
 have cP:d+(ord x P-d)/2<=ord x C:=by
  rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
  ·have cN:xvp (U*P)≠0:=pU.symm ▸ mul_ne_zero yn Cn
   have c:=zv6 x (U*P) (d+ord x P) (by rw[ord_mul x un pn];omega) cN
   rw[pU,ord_mul x yn Cn,yo,zero_add] at c
   omega
  ·have cN:xvp (V*P)≠0:=pV.symm ▸ mul_ne_zero yn Cn
   have c:=zv6 x (V*P) (d+ord x P) (by rw[ord_mul x vn pn];omega) cN
   rw[pV,ord_mul x yn Cn,yo,zero_add] at c
   omega
 have cQ:d+(ord x Q-d)/2<=ord x C:=by
  have cN:xvp (U*Q)≠0:=qU.symm ▸ mul_ne_zero gn Cn
  have c:=zv6 x (U*Q) (d+ord x Q) (by rw[ord_mul x un qn];omega) cN
  rw[qU,ord_mul x gn Cn,g0,zero_add] at c
  omega
 exact ⟨pn,qn,pBound,qBound,cP,cQ⟩
