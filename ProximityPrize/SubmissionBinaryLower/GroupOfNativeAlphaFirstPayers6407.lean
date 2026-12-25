import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 600000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X : F[X]))
private theorem sq_inj {u v:E} (h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
theorem odd_add (u v:E):rationalOdd (u+v)=rationalOdd u+rationalOdd v:=by
 apply sq_inj
 rw[add_pow_char _ _ 2]
 exact rationalDerivative_add u v
theorem odd_square_mul (l f:E):rationalOdd (l^2*f)=l*rationalOdd f:=by
 apply sq_inj
 rw[mul_pow]
 change rationalDerivative (l^2*f)=l^2*rationalDerivative f
 rw[rationalDerivative_mul,(rational_derivative_eq_zero_iff_square _).2 ⟨l,rfl⟩,zero_mul,zero_add]
theorem odd_product (u v:E):
  rationalOdd (u*v)=rationalEven u*rationalOdd v+rationalOdd u*rationalEven v:=by
 refine (rational_parts_of_form (a:=rationalEven u*rationalEven v+Xf*rationalOdd u*rationalOdd v) ?_).2
 conv_lhs=> rw[rational_even_add_odd u,rational_even_add_odd v]
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
noncomputable def alphaY (c yn yd:F[X]):F[X]:=
 yn^4+yd^4*(X+c^2*X^2)
noncomputable def alphaG (l ν yn yd:F[X]):F[X]:=ν*yd+l*yn
structure AlphaLayer (c l ν M:F[X]) (f q:E) where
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
theorem alpha_layer {c l ν M:F[X]} (f q:E) (ln:l≠0)
  (loc:M=ν^4+l^4*(X+c^2*X^2)) (on:rationalOdd f≠0)
  (qform:q=(ι l)^2*(rationalEven f+ι c*Xf*rationalOdd f)+(ι ν)^2*rationalOdd f)
  (flat:rationalDerivative (q*rationalOdd f)=0):
  Nonempty (AlphaLayer c l ν M f q):=by
 let O:=rationalOdd f
 let V:=rationalEven f+ι c*Xf*O
 have oN:O≠0:=on
 have nl:ι l≠0:=fun h=> ln ((IsFractionRing.injective F[X] E) (by simpa using h))
 obtain ⟨J,j⟩:=ratio_square_of_flat_product q O on flat
 change q=(ι l)^2*V+(ι ν)^2*O at qform
 have vr:((J+ι ν)/ι l)^2=V/O:=by
  rw[div_pow,add_pow_char _ _ 2,j,qform]
  field_simp[oN,nl]
  linear_combination (ι ν)^2*O*CharTwo.two_eq_zero (R:=E)
 obtain ⟨yn,yd,ydn,cop,frac⟩:=common_fraction_representation ((J+ι ν)/ι l)
 have nd:ι yd≠0:=fun h=> ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 let f₁:=O/(ι yd)^2
 have odd:O=f₁*(ι yd)^2:=(div_mul_cancel₀ _ (pow_ne_zero 2 nd)).symm
 rw[frac,div_pow] at vr
 have ve:V=f₁*(ι yn)^2:=by
  have v:=(div_eq_div_iff (pow_ne_zero 2 nd) on).mp vr
  unfold f₁
  field_simp[nd]
  linear_combination -v
 have ev:rationalEven f=V+ι c*Xf*O:=by
  dsimp[V]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 refine ⟨⟨yn,yd,ydn,cop,f₁,div_ne_zero on (pow_ne_zero 2 nd),odd,ve,?_,?_,?_⟩⟩
 ·calc
   f=(rationalEven f)^2+Xf*O^2:=rational_even_add_odd f
   _=_:=by
    rw[ev,ve,odd]
    simp only[alphaY,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
 ·change q=(ι l)^2*V+(ι ν)^2*O at qform
  rw[qform,ve,odd]
  simp only[alphaG,map_add,map_mul,add_pow_char _ _ 2]
  ring
 ·rw[loc]
  have four (u v:F[X]):(u+v)^4=u^4+v^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  simp only[alphaG,alphaY,four]
  linear_combination -(l^4*yn^4)*CharTwo.two_eq_zero (R:=F[X])
theorem alpha_locator_odd {c l ν M:F[X]}
  (loc:M=ν^4+l^4*(X+c^2*X^2)) (f:E):
  rationalOdd (ι M*f)=(ι l)^2*(rationalEven f+ι c*Xf*rationalOdd f)+(ι ν)^2*rationalOdd f:=by
 have m:ι M=((ι ν)^2+(ι l)^2*ι c*Xf)^2+Xf*((ι l)^2)^2:=by
  rw[loc]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain ⟨ev,od⟩:=rational_parts_of_form m
 rw[odd_product,ev,od]
 ring
theorem alpha_second {c l ν M:F[X]} {f q:E} (A:AlphaLayer c l ν M f q)
  (ln:l≠0) (loc:M=ν^4+l^4*(X+c^2*X^2))
  (un:rationalOdd A.next≠0)
  (flat:rationalOdd ((rationalEven A.next+ι c*Xf*rationalOdd A.next)*rationalOdd A.next)=0):
  Nonempty (AlphaLayer c l ν M A.next (rationalOdd (ι M*A.next))):=by
 apply alpha_layer _ _ ln loc un (alpha_locator_odd loc A.next)
 let U:=rationalOdd A.next
 let V:=rationalEven A.next+ι c*Xf*U
 have z:rationalDerivative (V*U)=0:=by rw[rationalDerivative,flat,zero_pow (by decide)]
 rw[alpha_locator_odd loc]
 change rationalDerivative (((ι l)^2*V+(ι ν)^2*U)*U)=0
 have split:(((ι l)^2*V+(ι ν)^2*U)*U)=(ι l)^2*(V*U)+(ι ν*U)^2:=by ring
 rw[split,rationalDerivative_add,
  (rational_derivative_eq_zero_iff_square _).2 ⟨ι ν*U,rfl⟩,
  rationalDerivative_mul,(rational_derivative_eq_zero_iff_square _).2 ⟨ι l,rfl⟩,
  z,zero_mul,mul_zero,add_zero,add_zero]
theorem odd_mul_alphaY (c yn yd:F[X]) (f:E):
  rationalOdd (f*ι (alphaY c yn yd)) =
   rationalOdd f*(ι yn)^2+(rationalEven f+ι c*Xf*rationalOdd f)*(ι yd)^2:=by
 have m:ι (alphaY c yn yd)=((ι yn)^2+(ι yd)^2*ι c*Xf)^2+Xf*((ι yd)^2)^2:=by
  simp only[alphaY,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain ⟨ev,od⟩:=rational_parts_of_form m
 rw[odd_product,ev,od]
 ring
theorem alpha_second_cross {c l ν M:F[X]} {f q:E}
  (A:AlphaLayer c l ν M f q)
  (B:AlphaLayer c l ν M A.next (rationalOdd (ι M*A.next))):
  rationalOdd (A.next*ι (alphaY c A.num A.den))=
   B.next*(ι (A.num*B.den+B.num*A.den))^2:=by
 rw[odd_mul_alphaY,B.even_eq,B.odd_eq,map_add,map_mul,map_mul,add_pow_char _ _ 2]
 ring
theorem alpha_next_odd_ne {c l ν M:F[X]} {f q:E}
  (A:AlphaLayer c l ν M f q) (dn:rationalDerivative q≠0):
  rationalOdd A.next≠0:=by
 intro h
 apply dn
 change (rationalOdd q)^2=0
 rw[A.wronskian,mul_comm A.next,odd_square_mul,h,mul_zero,zero_pow (by decide)]
theorem alpha_plane_odd {c l ν M:F[X]} {f q:E}
  (A:AlphaLayer c l ν M f q) (a b v v₀ R:E)
  (ab:a*b=ι M*f) (qn:q≠0)
  (line:v=v₀+(ι l)^2*ι M*a*R^2/q):
  let G:=ι (alphaG l ν A.num A.den)
  rationalOdd (b*v)=rationalOdd (b*v₀)+ι l*ι M*R/G*rationalOdd (A.next*ι (alphaY c A.num A.den)) ∧
  rationalOdd (a*v)=rationalOdd (a*v₀)+ι l*a*R/(A.next*G)*rationalOdd (ι M*A.next):=by
 let G:=ι (alphaG l ν A.num A.den)
 have qeq:q=A.next*G^2:=A.wronskian
 have gn:G≠0:=fun h=> qn (by rw[qeq,h,zero_pow (by decide),mul_zero])
 have wb:b*((ι l)^2*ι M*a*R^2/q)=(ι l*ι M*R/G)^2*(A.next*ι (alphaY c A.num A.den)):=by
  conv_lhs=> rw[qeq]
  field_simp[A.next_ne,gn]
  have fEq:a*b=ι M*(A.next^2*ι (alphaY c A.num A.den)):=ab.trans (congrArg (ι M*·) A.factor)
  linear_combination ((ι l)^2*ι M*R^2)*fEq
 have wa:a*((ι l)^2*ι M*a*R^2/q)=(ι l*a*R/(A.next*G))^2*(ι M*A.next):=by
  conv_lhs=> rw[qeq]
  field_simp[A.next_ne,gn]
 constructor
 ·rw[line,mul_add,odd_add,wb,odd_square_mul]
 ·rw[line,mul_add,odd_add,wa,odd_square_mul]
omit [PerfectRing F 2] in
theorem alphaY_separable {c yn yd:F[X]} (cop:IsCoprime yn yd):
  Separable (alphaY c yn yd):=by
 have der₄ (p:F[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have der₂ (p:F[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der:(alphaY c yn yd).derivative=yd^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have cop':IsCoprime (alphaY c yn yd) (yd^4):=by
  obtain ⟨u,v,h⟩:IsCoprime (yn^4) (yd^4):=cop.pow_left.pow_right
  refine ⟨u,v-u*(X+c^2*X^2),?_⟩
  unfold alphaY
  linear_combination h
 rw[separable_def,der]
 exact cop'
omit [PerfectRing F 2] in
theorem alphaY_squarefree {c yn yd:F[X]} (cop:IsCoprime yn yd):
  Squarefree (alphaY c yn yd):=
 (alphaY_separable cop).squarefree
theorem discriminant_zero_of_cross_zero (c yn yd:F[X]) (ydn:yd≠0) (f₁:E)
  (Pzero:rationalOdd (f₁*ι (alphaY c yn yd))=0):
  rationalOdd ((rationalEven f₁+ι c*Xf*rationalOdd f₁)*rationalOdd f₁)=0:=by
 let U:=rationalOdd f₁
 let V:=rationalEven f₁+ι c*Xf*U
 have nd:ι yd≠0:=fun h=> ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 rw[odd_mul_alphaY] at Pzero
 change U*(ι yn)^2+V*(ι yd)^2=0 at Pzero
 have h:V*(ι yd)^2=U*(ι yn)^2:=
  ((eq_neg_of_add_eq_zero_left Pzero).trans (CharTwo.neg_eq _)).symm
 have s:V*U=(U*ι yn/ι yd)^2:=by
  rw[div_pow]
  apply (eq_div_iff (pow_ne_zero 2 nd)).mpr
  linear_combination U*h
 exact (rational_parts_of_form (u:=V*U) (a:=U*ι yn/ι yd) (b:=0) (by simpa using s)).2
omit [PerfectRing F 2] in
theorem alpha_phi_fourth {c l ν M yn yd:F[X]}
  (loc:M*yd^4=l^4*alphaY c yn yd+(alphaG l ν yn yd)^4)
  (R T:E):
  (ι yd*R+ι (alphaG l ν yn yd)*T)^4+(ι l)^4*ι (alphaY c yn yd)*T^4 =
   (ι yd)^4*(R^4+ι M*T^4):=by
 have four (u v:E):(u+v)^4=u^4+v^4:=by
  simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
 have h:=congrArg ι loc
 simp only[map_add,map_mul,map_pow] at h
 rw[four,mul_pow,mul_pow]
 linear_combination -T^4*h
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407Table4NonK B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nsq_inj {u v:E} (h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=> e.trans (CharTwo.neg_eq _))
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun h=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))
private theorem coefficient_of_constant_derivative {F:Type*} [Field F] (M:F[X]) (c:F)
  (h:M.derivative=C c):M.coeff 1=c:=by
 have e:=congrArg (fun P:F[X]=> P.coeff 0) h
 simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_zero] using e
attribute [local irreducible] Ndom
structure NativeAlphaData {D:KerD45Data} (s:KerD45Syzygy D) (p q:K[X]) (R T:E) where
 gamma:K
 eta:K
 nu:K[X]
 gamma_ne:gamma≠0
 gamma_eq:gamma^4=Ndom.coeff 1
 loc:Ndom=nu^4+(C gamma)^4*(X+(C eta)^2*X^2)
 layer:AlphaLayer (C eta) (C gamma) nu Ndom (nativeBetaCoefficient D) (planeMap q)
 line:planeValue s=planeMap p/planeMap q+
  (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q
 nextOdd_ne:rationalOdd layer.next≠0
theorem native_first_alpha {D:KerD45Data} (s:KerD45Syzygy D) (p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (on:rationalOdd (nativeBetaCoefficient D)≠0)
  (flat:nativeDifferentiatedProduct D q=0) (qd:q.derivative≠0)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  Nonempty (NativeAlphaData s p q R T):=by
 obtain ⟨gamma,gamma4,polar⟩:=native_normalized_plane_fourth s p q p2 q2 R T normal
 obtain ⟨c0,c1,ν,c0n,mform,_,_,mn,md,_,_,_⟩:=Ndom_decomp
 have c0eq:Ndom.coeff 1=c0:=coefficient_of_constant_derivative Ndom c0 md
 have g4:=gamma4.trans c0eq
 have gn:gamma≠0:=fun h=> c0n (by rw[←g4,h,zero_pow (by decide)])
 let η:=(frobeniusEquiv K 2).symm (c1/c0)
 have η2:η^2=c1/c0:=frobeniusEquiv_symm_pow_p _ _ _
 have cx:gamma^4*η^2=c1:=by rw[g4,η2,mul_comm,div_mul_cancel₀ _ c0n]
 have loc:Ndom=ν^4+(C gamma)^4*(X+(C η)^2*X^2):=by
  have cross:C (gamma^4)*(C (η^2)*(X:K[X])^2)=C c1*X^2:=by
   rw[←mul_assoc,←C_mul,cx]
  rw[mform,←C_pow,←C_pow,mul_add,cross,g4]
  ring
 have ab:planeMap Ndom*nativeBetaCoefficient D=planeMap (D.gj 2*D.gj 1):=by
  unfold nativeBetaCoefficient
  rw[mul_comm,div_mul_cancel₀ _ (nz _ mn)]
 have wr:planeMap q=rationalOdd (planeMap Ndom*nativeBetaCoefficient D):=by
  apply nsq_inj
  change (planeMap q)^2=rationalDerivative (planeMap Ndom*nativeBetaCoefficient D)
  rw[ab,rationalDerivative_algebraMap,←q2,map_pow]
 have qform:=wr.trans (alpha_locator_odd loc (nativeBetaCoefficient D))
 obtain ⟨L⟩:=alpha_layer (nativeBetaCoefficient D) (planeMap q) (C_ne_zero.mpr gn) loc on qform flat
 have qn:planeMap q≠0:=nz _ (fun h=> qd (by rw[h,derivative_zero]))
 have qdn:rationalDerivative (planeMap q)≠0:=by
  rw[rationalDerivative_algebraMap]
  exact nz _ qd
 have line:planeValue s=planeMap p/planeMap q+
   (planeMap (C gamma))^2*planeMap Ndom*planeMap (D.gj 2)*R^2/planeMap q:=by
  rw[←add_div]
  apply (eq_div_iff qn).mpr
  linear_combination polar-(planeMap p)*CharTwo.two_eq_zero (R:=E)
 exact ⟨⟨gamma,η,ν,gn,gamma4,loc,L,line,alpha_next_odd_ne L qdn⟩⟩
namespace NativeAlphaData
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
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
theorem P_ne_of_discriminant_ne (A:NativeAlphaData s p q R T) (h:A.discriminant≠0):
  A.P≠0:=fun z=> h (discriminant_zero_of_cross_zero _ _ _ A.layer.den_ne _ z)
theorem plane_equations (A:NativeAlphaData s p q R T) (qn:q≠0):
  let a:=planeMap (D.gj 2)
  let b:=planeMap (D.gj 1)
  let v:=planeValue s
  let v₀:=planeMap p/planeMap q
  rationalOdd (b*v)=rationalOdd (b*v₀)+planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P ∧
  rationalOdd (a*v)=rationalOdd (a*v₀)+planeMap (C A.gamma)*a*R/(A.layer.next*planeMap A.G)*A.Q:=by
 have Mne:Ndom≠0:=by
  obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=Ndom_decomp
  exact hn
 have ab:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D:=by
  unfold nativeBetaCoefficient
  rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mne),map_mul]
 exact alpha_plane_odd A.layer _ _ _ _ R ab (nz _ qn) A.line
theorem shifted_eq (A:NativeAlphaData s p q R T) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  nativeShiftedQuotient s q r=A.layer.next*A.phi^2:=by
 obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=Ndom_decomp
 have comp:=(native_general_companion s p q r p2 q2 r2 R T normal).1
 unfold nativeShiftedQuotient
 rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ hn))]
 rw[phi,add_pow_char _ _ 2]
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 linear_combination R^2*A.layer.odd_eq+T^2*qeq
theorem second_layer (A:NativeAlphaData s p q R T) (flat:A.discriminant=0):
  ∃ B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
   A.P=B.next*(planeMap (A.layer.num*B.den+B.num*A.layer.den))^2 ∧
   Squarefree (alphaY (C A.eta) B.num B.den):=by
 obtain ⟨B⟩:=alpha_second A.layer (C_ne_zero.mpr A.gamma_ne) A.loc A.nextOdd_ne flat
 exact ⟨B,alpha_second_cross A.layer B,alphaY_squarefree B.coprime⟩
end NativeAlphaData
theorem native_alpha_discriminant_split {D:KerD45Data} (s:KerD45Syzygy D) (p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (on:rationalOdd (nativeBetaCoefficient D)≠0)
  (flat:nativeDifferentiatedProduct D q=0) (qd:q.derivative≠0)
  (R T:E) (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ A:NativeAlphaData s p q R T,
   Squarefree A.Y ∧
   ((A.discriminant≠0∧A.P≠0) ∨
    ∃ B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
     A.discriminant=0 ∧
     (let W:=A.layer.num*B.den+B.num*A.layer.den
      let gg:=alphaG (C A.gamma) A.nu B.num B.den
      let Y₁:=alphaY (C A.eta) B.num B.den
      let Φz:=planeMap B.den*R+planeMap gg*T
      A.P=B.next*(planeMap W)^2∧Squarefree Y₁ ∧
       Φz^4+(planeMap (C A.gamma))^4*planeMap Y₁*T^4=
        (planeMap B.den)^4*(R^4+planeMap Ndom*T^4))):=by
 obtain ⟨A⟩:=native_first_alpha s p q p2 q2 on flat qd R T normal
 refine ⟨A,alphaY_squarefree A.layer.coprime,?_⟩
 by_cases hz:A.discriminant=0
 ·obtain ⟨B,Peq,Ysf⟩:=A.second_layer hz
  exact Or.inr ⟨B,hz,Peq,Ysf,alpha_phi_fourth B.locator R T⟩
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
theorem alpha_odd_zero_of_flat {u:E} (h:rationalDerivative u=0):rationalOdd u=0:=by
 by_contra z
 exact pow_ne_zero 2 z h
theorem alpha_odd_order_of_lower (x:F) (u:E) (n:ℤ) (h:n≤ ord x u)
  (hn:rationalOdd u≠0):n/2≤ ord x (rationalOdd u):=by
 have dn:rationalDerivative u≠0:=pow_ne_zero _ hn
 have un:u≠0:=fun z=> dn (by rw[z,general_derivative_zero])
 have e:=rational_derivative_lower_of_bound x un dn n h
 change n-n%2≤ ord x ((rationalOdd u)^2) at e
 rw[ord_pow x hn] at e
 change n-n%2≤2*ord x (rationalOdd u) at e
 omega
theorem alpha_odd_order_regular (x:F) (u:E) (n:ℤ) (h:u=0∨n≤ ord x u):
  rationalOdd u=0∨n/2≤ ord x (rationalOdd u):=by
 by_cases zn:rationalOdd u=0
 ·exact Or.inl zn
 have un:u≠0:=fun z=> zn (alpha_odd_zero_of_flat (by rw[z,general_derivative_zero]))
 exact Or.inr (alpha_odd_order_of_lower x u n (h.resolve_left un) zn)
private theorem alpha_coefficient_times_square (x:F) (u v:E) (n:ℤ)
  (h:n≤ ord x u) (v0:0≤ ord x v):
  u*v^2=0∨n≤ ord x (u*v^2):=by
 by_cases un:u=0
 ·exact Or.inl (by rw[un,zero_mul])
 by_cases vn:v=0
 ·exact Or.inl (by rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 rw[ord_mul x un (pow_ne_zero _ vn),ord_pow x vn]
 exact Or.inr (by omega)
theorem alpha_payer_local_orders (x:F) {f V P Q C yn yd nu gamma eta:E}
  (fN:f≠0) (Cn:C≠0) (gn:gamma≠0)
  (g0:ord x gamma=0) (eta0:0≤ ord x eta)
  (ny:0≤ ord x yn) (dy:0≤ ord x yd) (vnu:0≤ ord x nu)
  (ynYd:(yd≠0∧ord x yd=0)∨(yn≠0∧ord x yn=0))
  (Veq:V=rationalEven f+eta*ι (Polynomial.X:F[X])*rationalOdd f)
  (Peq:P=rationalOdd f*yn^2+V*yd^2) (Qeq:Q=gamma^2*V+nu^2*rationalOdd f)
  (Ceq:C=rationalOdd (V*rationalOdd f)):
  P≠0∧Q≠0 ∧
  let d:=ord x f/2
  d≤ ord x P∧d≤ ord x Q ∧
  d+(ord x P-d)/2≤ ord x C∧d+(ord x Q-d)/2≤ ord x C:=by
 let U:=rationalOdd f
 let ev:=rationalEven f
 let d:=ord x f/2
 have un:U≠0:=fun z=> Cn (by
  rw[Ceq,show rationalOdd f=0 from z,mul_zero]
  exact alpha_odd_zero_of_flat general_derivative_zero)
 have vn:V≠0:=fun z=> Cn (by rw[Ceq,z,zero_mul];exact alpha_odd_zero_of_flat general_derivative_zero)
 have hu:d≤ ord x U:=alpha_odd_order_of_lower x f (ord x f) le_rfl un
 have xx:0≤ ord x (ι (Polynomial.X:F[X])):=by rw[ord_algebraMap];positivity
 have exn:ι (Polynomial.X:F[X])≠0:=fun e=> X_ne_zero
  ((IsFractionRing.injective F[X] E) (by simpa using e))
 have vex:ev=0∨d≤ ord x ev:=by
  by_cases en:ev=0
  ·exact Or.inl en
  have decomp:f=ev^2+ι (Polynomial.X:F[X])*U^2:=rational_even_add_odd f
  have t:ev^2=f+ι (Polynomial.X:F[X])*U^2:=by
   rw[decomp,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have k:2*d≤ ord x f:=by unfold d;omega
  have n:2*d≤ ord x (ι (Polynomial.X:F[X])*U^2):=by
   rw[ord_mul x exn (pow_ne_zero _ un),ord_pow x un]
   omega
  have l:=general_ord_add_lower x (t ▸ pow_ne_zero 2 en) (Or.inr k) (Or.inr n)
  rw[min_self,←t,ord_pow x en] at l
  exact Or.inr (by omega)
 have hv:d≤ ord x V:=by
  have h:eta*ι (Polynomial.X:F[X])*U=0∨d≤ ord x (eta*ι (Polynomial.X:F[X])*U):=by
   by_cases etan:eta=0
   ·exact Or.inl (by rw[etan,zero_mul,zero_mul])
   rw[ord_mul x (mul_ne_zero etan exn) un,ord_mul x etan exn]
   exact Or.inr (by omega)
  change V=ev+eta*ι (Polynomial.X:F[X])*U at Veq
  have l:=general_ord_add_lower x (Veq ▸ vn) vex h
  rwa [min_self,←Veq] at l
 have pU:rationalOdd (U*P)=yd*C:=by
  rw[Peq,show U*(rationalOdd f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only[U];ring,
   odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),zero_add,←Ceq]
 have pV:rationalOdd (V*P)=yn*C:=by
  rw[Peq,show V*(rationalOdd f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only[U];ring,
   odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),add_zero,←Ceq]
 have qU:rationalOdd (U*Q)=gamma*C:=by
  rw[Qeq,show U*(gamma^2*V+nu^2*rationalOdd f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only[U];ring,
   odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),add_zero,←Ceq]
 have odd0:rationalOdd (0:E)=0:=alpha_odd_zero_of_flat general_derivative_zero
 have pn:P≠0:=by
  intro z
  rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
  ·rw[z,mul_zero,odd0] at pU
   exact mul_ne_zero yn Cn pU.symm
  ·rw[z,mul_zero,odd0] at pV
   exact mul_ne_zero yn Cn pV.symm
 have qn:Q≠0:=by
  intro z
  rw[z,mul_zero,odd0] at qU
  exact mul_ne_zero gn Cn qU.symm
 have pBound:d≤ ord x P:=by
  change P=U*yn^2+V*yd^2 at Peq
  have a:=general_ord_add_lower x (Peq ▸ pn)
   (alpha_coefficient_times_square x U yn d hu ny) (alpha_coefficient_times_square x V yd d hv dy)
  rwa [min_self,←Peq] at a
 have qBound:d≤ ord x Q:=by
  have eq:Q=V*gamma^2+U*nu^2:=by rw[Qeq];dsimp only[U];ring
  have a:=general_ord_add_lower x (eq ▸ qn)
   (alpha_coefficient_times_square x V gamma d hv (by omega))
   (alpha_coefficient_times_square x U nu d hu vnu)
  rwa [min_self,←eq] at a
 have cP:d+(ord x P-d)/2≤ ord x C:=by
  rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
  ·have cN:rationalOdd (U*P)≠0:=pU.symm ▸ mul_ne_zero yn Cn
   have c:=alpha_odd_order_of_lower x (U*P) (d+ord x P) (by rw[ord_mul x un pn];omega) cN
   rw[pU,ord_mul x yn Cn,yo,zero_add] at c
   omega
  ·have cN:rationalOdd (V*P)≠0:=pV.symm ▸ mul_ne_zero yn Cn
   have c:=alpha_odd_order_of_lower x (V*P) (d+ord x P) (by rw[ord_mul x vn pn];omega) cN
   rw[pV,ord_mul x yn Cn,yo,zero_add] at c
   omega
 have cQ:d+(ord x Q-d)/2≤ ord x C:=by
  have cN:rationalOdd (U*Q)≠0:=qU.symm ▸ mul_ne_zero gn Cn
  have c:=alpha_odd_order_of_lower x (U*Q) (d+ord x Q) (by rw[ord_mul x un qn];omega) cN
  rw[qU,ord_mul x gn Cn,g0,zero_add] at c
  omega
 exact ⟨pn,qn,pBound,qBound,cP,cQ⟩
