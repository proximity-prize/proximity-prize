import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option Elab.async false

set_option linter.all false
section UnitBetaRaw60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
set_option linter.unusedSectionVars false
private theorem expand60 (a b c M s R d e V q U g:Q)
  (dn:d≠0) (Mn:M≠0)
  (form:s=M*e^8+d^8)
  (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
  (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  ((g*e^2*d^2*(a*(V+M*R*e^2/d^2)))^2+s*q*(a*V))^2=
   ((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=by
 have eq:g^4*a*b=M*U^2*s:=by
  field_simp[Mn] at f
  linear_combination f
 have corr:a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
  have frac:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
   rw[form]
   field_simp[dn]
  rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
   add_pow_char_pow V (M*R*e^2/d^2) 2 2,quartic,frac]
  linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
 rw[add_sq,(CharTwo.two_eq_zero:(2:Q)=0),zero_mul,zero_mul,add_zero,fq]
 generalize V+M*R*e^2/d^2=W at corr ⊢
 linear_combination (g*e^2*d^2)^4*a^3*corr +
  a^2*V^2*e^8*d^8*eq+a^2*V^2*U^2*d^8*s*form +
  (a^2*V^2*U^2*d^8*s*M*e^8)*(CharTwo.two_eq_zero:(2:Q)=0)
private theorem normal (a b c M s R d e V q U g:Q)
 (dn:d≠0) (Mn:M≠0) (gn:g≠0) (en:e≠0)
 (form:s=M*e^8+d^8)
 (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
 (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
 ((a*(V+M*R*e^2/d^2))^2+s*q/(g*e^2*d^2)^2*(a*V))^2=
 a^3*c+a^4*M^3*R^4+(a*V*(q/(g*e^2)^2))^2*s:=by
 have eq:=expand60 a b c M s R d e V q U g dn Mn form f fq quartic
 generalize V+M*R*e^2/d^2=W at eq ⊢
 apply mul_left_cancel₀ (pow_ne_zero 4 (mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn)))
 calc
  _=((g*e^2*d^2*(a*W))^2+s*q*(a*V))^2:=by field_simp
  _=((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=eq
  _=_:=by field_simp
theorem prepare (x:F) (a b c M s R d e V q U g:Q)
 (α ρ τ δ θ t B:ℤ)
 (ha:At x a α) (hr:At x R ρ) (hd:At x d τ) (he:At x e 0)
 (hg:At x g 0) (hm:At x M δ) (hs:At x s δ) (hq:At x q θ)
 (hc:Ge x c 0) (hu:Ge x (∂ (a*V)) 0)
 (form:s=M*e^8+d^8)
 (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
 (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8)
 (tt:t=θ+δ-4*τ) (tp:0≤t) (bp:0≤B)
 (b1:2*B-1≤3*α) (b2:2*B-1≤4*α+3*δ+4*ρ)
 (b3:max 0 (-(α+δ+ρ-2*τ))+B≤θ) (ds:0≤δ) (jl:2≤α+ρ+6*τ):
 Test x (a*s*R/(e^3*d)^2) (s*q/(g*e^2*d^2)^2) (a*V) (a*(V+M*R*e^2/d^2))
  (a*R*(d/e)^6) (α+δ+ρ-2*τ) t B:=by
 have dn:=hd.1
 have en:=he.1
 refine ⟨(((ha.prod hs).prod hr).quot (((he.power 3).prod hd).power 2)).scale (by omega),
  ((hs.prod hq).quot (((hg.prod (he.power 2)).prod (hd.power 2)).power 2)).scale (by omega),hu,
  ((ha.prod hr).prod ((hd.quot he).power 6)).lo (by omega),?_,?_,tp,bp⟩
 ·rw[form,mul_add a V]
  congr 1
  rw[show a*(M*R*e^2/d^2)=a*(M*R*e^2/d^2)+a*R*(d/e)^6+a*R*(d/e)^6 from
   (by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero])]
  congr 1
  field_simp
 ·intro n hz
  refine Ge.unSq (i:=2*min B (max 0 (-(α+δ+ρ-2*τ))+B+n)-1) ?_ (le_refl _)
  rw[normal a b c M s R d e V q U g dn hm.1 hg.1 en form f fq quartic]
  have c1:= (ha.power 3).ge.prod hc
  have c2:=((ha.power 4).prod (hm.power 3)).prod (hr.power 4)
  have q1:=hz.prod (hq.quot ((hg.prod (he.power 2)).power 2)).ge
  have c3:=((q1.prod q1).prod hs.ge)
  rw[←sq] at c3
  exact ((c1.sum c2.ge).sum c3).weak (by omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaRaw60

section UnitBetaGrid60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
noncomputable def pol (f:K[X]):G:=ext (planeMap f)
noncomputable def po (f:K[X]) (x:L):ℤ:=(f.map jK).rootMultiplicity x
noncomputable def alpha (d:NativeFlatBetaData S p q r):G:=
 pol (D.gj 2)*pol d.source*ext d.R/(pol d.e^3*pol d.d)^2
noncomputable def temp (d:NativeFlatBetaData S p q r) (g:K):G:=
 pol d.source*pol q/(pol (C g)*pol d.e^2*pol d.d^2)^2
noncomputable def zv (S:KerD45Syzygy D):G:=
 pol (D.gj 2)*ext (planeValue S)
noncomputable def wv (d:NativeFlatBetaData S p q r):G:=
 pol (D.gj 2)*(ext (planeValue S)+pol Ndom*ext d.R*pol d.e^2/pol d.d^2)
noncomputable def jv (d:NativeFlatBetaData S p q r):G:=
 pol (D.gj 2)*ext d.R*(pol d.d/pol d.e)^6
abbrev Lab (d:NativeFlatBetaData S p q r) (g:K):=Tape (alpha d) (temp d g)
def zz (a ρ τ y:ℤ):=a+y+ρ-2*τ
def tt (θ τ y:ℤ):=θ+y-4*τ
theorem po_at (x:L) (f:K[X]) (h:f≠0):At x (pol f) (po f x):=by
 refine ⟨(_root_.map_ne_zero ext).mpr (fun z=> h ((IsFractionRing.injective K[X] E)
   (by simpa using z))),?_⟩
 rw[pol,extend_algebraMap,ord_algebraMap,po]
theorem sn (d:NativeFlatBetaData S p q r):d.source≠0:=by
 intro h
 have k:=d.degree_source
 rw[h,natDegree_zero] at k
 omega
theorem gn (c:g^4=Ndom.coeff 1):g≠0:=
 fun h=> locator_structure.2.1 (by rw[←c,h,zero_pow (by decide)])
theorem ga (x:L) (c:g^4=Ndom.coeff 1):At x (pol (C g)) 0:=
 (po_at x _ (C_ne_zero.mpr (gn c))).scale (by rw[po,map_C,rootMultiplicity_C,Nat.cast_zero])
theorem ra (d:NativeFlatBetaData S p q r) (x:L):At x (ext d.R) (ROrder d x):=
 ⟨(_root_.map_ne_zero ext).mpr d.R_ne,rfl⟩
theorem ua (x:L):Ge x (∂ (zv S)) 0:=by
 right
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative,extend_algebraMap,ord_algebraMap]
 positivity
theorem u0 (i:I) (h:Ge (nativeDomainEmbedding i) (∂ (zv S)) 1):
 (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
 have ph:D.f0.coeff 4=(D.Pj 2).comp (Polynomial.X^2):=D.f0_coeff_even 2
 rw[coeff_map,ph]
 let f:=(D.Pj 2).comp (Polynomial.X^2)
 change f.eval (BinaryIRSProfile.domain i)=0
 change Ge (jK (BinaryIRSProfile.domain i)) _ _ at h
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative] at h
 by_contra b
 have pn:f≠0:=fun n=>b (by rw[n,eval_zero])
 have h1:=(po_at (jK (BinaryIRSProfile.domain i)) f pn).up h
 rw[po,←eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero b,Nat.cast_zero] at h1
 omega
theorem e0 (x:L) (ht:0< tauOrder d x):po d.e x=0:=by
 have cop:IsCoprime (d.d.map jK) (d.e.map jK):=d.coprime.map (Polynomial.mapRingHom jK)
 have dn:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d.d_ne
 unfold tauOrder at ht
 have dv:(d.d.map jK).eval x=0:=(rootMultiplicity_pos dn).mp (by omega)
 unfold po
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro bad
 obtain ⟨u,v,h⟩:=cop
 have m:=congrArg (eval x) h
 rw[eval_add,eval_mul,eval_mul,eval_one,dv,bad,mul_zero,mul_zero,add_zero] at m
 exact zero_ne_one m
theorem e4 (F:NativeRootLevel d) (h:2≤F.j) (x:L):∃ n:ℤ,po d.e x=4*n:=by
 have m:4∣2^F.j:=pow_dvd_pow 2 h
 have k:po d.e x=((2:ℕ)^F.j:ℤ)*((F.e0.map jK).rootMultiplicity x:ℤ):=by
  have u:=(po_at x _ d.e_ne).2
  rw[F.denominator,pol,map_pow,map_pow] at u
  rw[F.denominator,←u]
  exact ((po_at x _ F.e_nonzero).power _).2
 rw[k]
 obtain ⟨v,hv⟩:=m
 refine ⟨(v:ℤ)*(F.e0.map jK).rootMultiplicity x,?_⟩
 rw[←Nat.cast_pow,hv,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
theorem lower (F:NativeRootLevel d) (hf:2≤F.j) (c:g^4=Ndom.coeff 1)
 (qn:q≠0) (D₁:Lab d g) (x:L):
 Floor60 D₁.j (zz (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x))
 (tt (po q x) (tauOrder d x) (sourceOrder d x)) (D₁.fee x):=by
 obtain ⟨n,hn⟩:=e4 F hf x
 have ha:At x (pol (D.gj 2)) (leadingOrder D x):=po_at _ _ D.g2_ne_zero
 have hs:At x (pol d.source) (sourceOrder d x):=po_at _ _ (sn d)
 have hd:At x (pol d.d) (tauOrder d x):=po_at _ _ d.d_ne
 have he:=(po_at x _ d.e_ne).scale hn
 refine Floor60.shift (n:=n) (D₁.fl ?_ ?_)
 ·exact (((ha.prod hs).prod (ra d x)).quot (((he.power 3).prod hd).power 2)).scale (by unfold zz;omega)
 exact ((hs.prod (po_at x _ qn)).quot ((((ga x c).prod (he.power 2)).prod
  (hd.power 2)).power 2)).scale (by unfold tt;omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaGrid60

section UnitBetaPoint60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
def Ready (x:L) (A T V W J:G) (a ρ τ y θ:ℤ):Prop:=
 ∀ b:ℤ,0≤ tt θ τ y→0≤ b→2*b-1≤3*a→2*b-1≤4*a+3*y+4*ρ→
  max 0 (-zz a ρ τ y)+b≤θ→0≤y→2≤a+ρ+6*τ→
  Test x A T V W J (zz a ρ τ y) (tt θ τ y) b
theorem ready (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (h:0< tauOrder d x) (m:po Ndom x=sourceOrder d x):
 Ready x (alpha d) (temp d g) (zv S) (wv d) (jv d)
 (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x) (po q x):=by
 intro b tp bp b1 b2 b3 ys jl
 have mn:Ndom≠0:=fun z=> locator_structure.2.1 (by rw[z,coeff_zero])
 let v:=rationalOdd (nativeBetaCoefficient D)/(planeMap d.e)^4
 have frm:(planeMap (C g))^4*(planeMap (D.gj 2)*planeMap (D.gj 1)/planeMap Ndom)=v^2*planeMap d.source:=by
  rw[←map_pow,←C_pow,c,←map_mul]
  exact d.coefficient_form
 have hc:Ge x (pol (D.gj 0)) 0:=by right;rw[pol,extend_algebraMap,ord_algebraMap];positivity
 refine prepare x (pol (D.gj 2)) (pol (D.gj 1)) (pol (D.gj 0)) (pol Ndom) (pol d.source)
  (ext d.R) (pol d.d) (pol d.e) (ext (planeValue S)) (pol q) (ext v) (pol (C g))
  (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x)
  (po q x) (tt (po q x) (tauOrder d x) (sourceOrder d x)) b
  (po_at x _ D.g2_ne_zero) (ra d x) (po_at x _ d.d_ne) ((po_at x _ d.e_ne).scale (e0 x h))
  (ga x c) ((po_at x _ mn).scale m) (po_at x _ (sn d)) (po_at x _ qn) hc (ua x)
  ?_ ?_ ?_ ?_ (by unfold tt;omega) tp bp b1 b2 b3 ys jl
 ·simpa only [pol,map_add,map_mul,map_pow] using congrArg (fun y=>ext (planeMap y)) d.source_form
 ·simpa only [pol,map_div₀,map_mul,map_pow] using congrArg ext frm
 ·simpa only [pol,map_mul,map_pow] using congrArg ext (show planeMap q=v*planeMap d.d^4 from d.wronskian_form)
 ·simpa only [pol,map_add,map_mul,map_pow,map_div₀] using congrArg ext d.quartic_value
variable {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
theorem Ready.hard (h:Ready x A T V W J a ρ τ y θ)
 (D₁:Tape A T) (hy:y=1) (ht:4≤τ) (ha:0≤a) (tp:0< tt θ τ y)
 (eq:betaD a ρ τ= -8∨betaD a ρ τ=0):
 Hard D₁.j a (zz a ρ τ y) (tt θ τ y) (D₁.fee x) (Ge x (∂ V) 1):=by
 let b:=min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (θ-max 0 (-zz a ρ τ y)))
 have c:Test x A T V W J (zz a ρ τ y) (tt θ τ y) b:=by
  unfold betaD at eq
  unfold tt at tp
  apply h b tp.le<;>first | omega | (dsimp only[b,zz];omega)
 apply c.hard
 all_goals unfold betaD at eq;unfold tt at tp;dsimp only[b,zz,tt];omega
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaPoint60

section UnitBetaExterior63
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}

/- At a zero budget exterior point with equal leading and middle orders,
   the two Wronskian products force the leading coefficient derivative
   to be a unit. The second level test instead gives a zero. -/
private theorem coefficient62 (x:L) (i j:Fin 3) (b:K[X])
 (sq:b^2=(D.gj i*D.gj j).derivative) (S:KerD45Syzygy D) :
 pol b^2*ext (planeValue S)=
 pol (D.gj i)*pol ((D.Pj j).comp (Polynomial.X^2))+pol (D.gj j)*pol ((D.Pj i).comp (Polynomial.X^2)):=by
 unfold pol
 rw[← map_pow,← map_pow,sq,← map_mul,native_plane_wronskian_product]
 simp only [map_add,map_mul]

private theorem contact62 {x:L} {a u θ:ℤ} {b c e v q r A B C:G}
 (ba:At x b a) (ca:At x c a) (en:Ge x e 0) (vn:At x v (-u))
 (qa:At x q θ) (rshape:r=q*v^2)
 (p1:q^2*v=b*B+c*A) (p2:r^2*v=c*C+e*B)
 (az:Ge x A 1) (cn:Ge x C 0)
 (pos:0<a) (eq:5*u=2*θ) (lb:a<4*u):False:=by
 have w:Ge x (q^2*v) (a+1):=((qa.power 2).prod vn).lo (by omega)
 rw[p1] at w
 have bz:Ge x B 1:=by
  have h:=w.cancel (ca.ge.prod az)
  rw[mul_comm] at h
  exact (h.left ba).weak (by omega)
 have z:Ge x (r^2*v) 1:=by
  rw[p2]
  exact ((ca.ge.prod cn).weak (by omega)).add ((en.prod bz).weak (by omega))
 rw[rshape] at z
 have := (((qa.prod (vn.power 2)).power 2).prod vn).up z
 omega

private theorem gePol62 (x:L) (p:K[X]):Ge x (pol p) 0:=by
 right
 rw[pol,extend_algebraMap,ord_algebraMap]
 positivity

theorem native62 (G₀:PlaceInputs D p q r) (x:L) (liftY:L[X])
 (B:BetaExteriorOrders (leadingOrder D x) (middleExteriorOrder D x)
   (ROrder d x) (tauOrder d x) (sourceOrder d x) (po q x)
   (ord x (ext d.rootK)) (-ord x (ext (planeValue S)+algebraMap L[X] G liftY)))
 (ht:0<tauOrder d x) (ha:0<leadingOrder D x)
 (h:betaD (leadingOrder D x) (ROrder d x) (tauOrder d x)=0)
 (e:leadingOrder D x=middleExteriorOrder D x) (az:Ge x (∂ (zv S)) 1):False:=by
 let m := -ord x (ext (planeValue S)+algebraMap L[X] G liftY)
 have key:0<m ∧ 5*m=2*po q x ∧ leadingOrder D x<4*m:=by
  have hd:=B.determinant_order
  have hp:=B.plane_pole
  have hw:=B.wronskian_order
  have hy:=B.source_unit_at_denominator_root ht
  have hm:=B.minimum_alternative
  unfold betaD at h
  dsimp only [m]
  clear * - hd hp hw hy hm h e ha ht
  rcases hm with hm|hm|hm<;>omega
 have vv:At x (ext (planeValue S)) (-m):=by
  have hy:Ge x (algebraMap L[X] G liftY) 0:=by
   right;rw[ord_algebraMap];positivity
  have hn:At x (ext (planeValue S)+algebraMap L[X] G liftY) (-m):=by
   constructor
   ·intro z
    have ht:=key.1
    dsimp only [m] at ht
    rw[z,general_ord_zero] at ht
    omega
   ·dsimp only [m];omega
  have h0:=hn.plus hy (by omega)
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at h0
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative] at az
 exact contact62 (r:=pol r) (po_at x _ D.g2_ne_zero)
  ((po_at x _ G₀.middle).scale e.symm) (gePol62 x (D.gj 0)) vv
  (po_at x _ G₀.qNonzero) (by simpa only [pol,map_mul,map_pow] using congrArg ext d.centre)
  (coefficient62 x 2 1 q G₀.qSquare S) (coefficient62 x 1 0 r G₀.rSquare S)
  az (gePol62 x _) ha key.2.1 key.2.2

theorem exclude62 {a H ρ τ y θ γ m:ℤ} {x:L} {A T V W J:G}
 (B:BetaExteriorOrders a H ρ τ y θ γ m)
 (D₁:Tape A T) (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (hx:0<τ→0<a→betaD a ρ τ=0→a=H→Ge x (∂ V) 1→False)
 (level:2≤D₁.j) (ht:8≤τ) (ha:3≤a) (e:betaD a ρ τ=0) (eq:a=H):False:=by
 have sy:=B.source_unit_at_denominator_root (by omega)
 have hw:=B.wronskian_order
 have tt0:tt θ τ y=a:=by unfold tt;omega
 apply hx (by omega) (by omega) e eq
 unfold betaD at e
 have C:=R (by omega) (a+2) (by omega) (by omega) (by omega) (by omega)
  (by unfold zz;omega) (by omega) (by omega)
 exact C.markT (D₁.sz level) (by omega)

theorem two62 {a H ρ τ y θ γ m:ℤ} {x:L} {A T V W J:G}
 (B:BetaExteriorOrders a H ρ τ y θ γ m)
 (D₁:Tape A T) (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (level:3≤D₁.j) (ht:τ=32) (ha:a=2) (e:betaD a ρ τ=0) (eq:a=H):False:=by
 have hy:=B.source_unit_at_denominator_root (by omega)
 have hw:=B.wronskian_order
 unfold betaD at e
 have C:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
  (by unfold zz;omega) (by omega) (by omega)
 rw[show zz a ρ τ y= -50 by unfold zz;omega,show tt θ τ y=2 by unfold tt;omega] at C
 have C₁:=C.shift (D₁.az (by omega)) (D₁.rr (by omega)) (i:= -24) (by decide)
 have C₂:=C₁.shift (D₁.rz level) (D₁.uu level) (i:= -11) (by decide)
 have :=C₂.parity.1 (by decide)
 omega
/- A common comparison on the domain and away from the domain.
   The middle polynomial has order H+y. The contact equations for q
   and r share the middle coefficient B. If the first coefficient A
   vanished too deeply, the first equation would force a deep zero of
   B, contradicting the exact order on the left in the second equation. -/
private theorem compare64 {x:L} {a h m θ j:ℤ} {b c e v q r A B C:G}
 (ba:At x b a) (ca:At x c h) (en:Ge x e 0) (vn:At x v (-m))
 (qa:At x q θ) (rshape:r=q*v^2)
 (p1:q^2*v=b*B+c*A) (p2:r^2*v=c*C+e*B)
 (az:Ge x A j) (cn:Ge x C 0)
 (low:a<4*m) (up:2*θ-5*m<h):j+h≤a+2*θ-5*m:=by
 by_contra! bad
 let n:=2*θ-5*m
 have w:Ge x (q^2*v) (a+n+1):=((qa.power 2).prod vn).lo (by dsimp only [n];omega)
 rw[p1] at w
 have bz:Ge x B (n+1):=by
  have h:=w.cancel ((ca.ge.prod az).weak (by dsimp only [n];omega))
  rw[mul_comm] at h
  exact (h.left ba).weak (by omega)
 have z:Ge x (r^2*v) (n+1):=by
  rw[p2]
  exact ((ca.ge.prod cn).weak (by dsimp only [n];omega)).add ((en.prod bz).weak (by omega))
 rw[rshape] at z
 have u:=(((qa.prod (vn.power 2)).power 2).prod vn).up z
 dsimp only [n] at u
 omega

def Contact64 (x:L) (V:G) (a H ρ τ y:ℤ):Prop:=
 8≤τ→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→8*a+20*ρ-8*τ+12*y<4*a→
 ∀ j:ℤ,Ge x (∂ V) j→
  4*j≤8*a+20*ρ-8*τ+12*y ∧ (1≤j→8≤8*a+20*ρ-8*τ+12*y)

private theorem move64 {x:L} {m:ℤ} {v e:G}
 (hn:0<m) (eq:m= -ord x (v+e)) (ge:Ge x e 0):At x v (-m):=by
 have u:At x (v+e) (-m):=by
  refine ⟨?_,by omega⟩
  intro h;rw[h,general_ord_zero] at eq;omega
 have a:=u.plus ge (by omega)
 rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at a

private theorem native64 (G₀:PlaceInputs D p q r) (x:L)
 (a H ρ τ y θ m:ℤ)
 (ba:At x (pol (D.gj 2)) a) (ca:At x (pol (D.gj 1)) (H+y))
 (qa:At x (pol q) θ) (data:NativeFlatBetaData S p q r)
 (ha:0≤a) (hw:2*θ=a+H-y+8*τ)
 (val:0<m→At x (ext (planeValue S)) (-m))
 (low:8≤τ→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→2*τ-ρ-y≤m):
 Contact64 x (zv S) a H ρ τ y:=by
 intro step lo hi small j dv
 have p:=low step lo hi
 have even:Ge x (∂ (zv S)) (if j=1 then 2 else j):=by
  split_ifs with h
  ·by_cases z:∂ (zv S)=0
   ·exact Or.inl z
   have atv:At x (∂ (zv S)) (ord x (∂ (zv S))):=⟨z,rfl⟩
   have dz:∂ (∂ (zv S))=0:=by
    rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative,
     rationalDerivative_extend,rationalDerivative_algebraMap,B6407ExteriorHasse.derivative_comp_square,map_zero,map_zero]
   have u:=atv.even (Or.inl dz)
   have hh:=dv.low z
   exact Or.inr (by omega)
  exact dv
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative] at even
 have lim:=compare64 (r:=pol r) ba ca (gePol62 x (D.gj 0)) (val (by omega))
  qa (by simpa only [pol,map_mul,map_pow] using congrArg ext data.centre)
  (coefficient62 x 2 1 q G₀.qSquare S) (coefficient62 x 1 0 r G₀.rSquare S)
  even (gePol62 x _) (by omega) (by omega)
 split_ifs at lim<;>omega

theorem exterior64 (G₀:PlaceInputs D p q r) (x:L) (liftY:L[X])
 (B:BetaExteriorOrders (leadingOrder D x) (middleExteriorOrder D x)
   (ROrder d x) (tauOrder d x) (sourceOrder d x) (po q x)
   (ord x (ext d.rootK)) (-ord x (ext (planeValue S)+algebraMap L[X] G liftY))):
 Contact64 x (zv S) (leadingOrder D x) (middleExteriorOrder D x)
   (ROrder d x) (tauOrder d x) (sourceOrder d x):=by
 intro big
 have y:=B.source_unit_at_denominator_root (by omega)
 have w:=B.wronskian_order
 refine native64 G₀ x _ _ _ _ _ _ (-ord x (ext (planeValue S)+algebraMap L[X] G liftY)) (po_at x _ D.g2_ne_zero)
   ((po_at x _ G₀.middle).scale (by rw[y,add_zero];rfl))
   (po_at x _ G₀.qNonzero) d B.leading_nonnegative w ?_ ?_ big
 ·intro pos
  apply move64 pos rfl
  right;rw[ord_algebraMap];positivity
 intro _ lo hi
 rcases B.minimum_alternative with h|h|h<;>omega

private theorem simple64 (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (locator_root i)
 exact ⟨nn,by omega⟩

theorem node64 (G₀:PlaceInputs D p q r) (i:I) (liftY:K[X])
 (B:BetaNodeOrders (D.k i) (nodeLeading D i) (nodeMiddle D i)
   (nodeROrder d i) (nodeTau d i) (d.source.rootMultiplicity (BinaryIRSProfile.domain i))
   (q.rootMultiplicity (BinaryIRSProfile.domain i)) (ord (BinaryIRSProfile.domain i) d.rootK)
   (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))):
 Contact64 (nativeDomainEmbedding i) (zv S) (nodeLeading D i) (nodeMiddle D i)
   (nodeROrder d i) (nodeTau d i) (d.source.rootMultiplicity (BinaryIRSProfile.domain i)):=by
 intro big
 let x:=BinaryIRSProfile.domain i
 have y:=B.source_order.trans (ite_eq_left (by omega))
 have atp (f:K[X]) (fn:f≠0):At (nativeDomainEmbedding i) (pol f) (f.rootMultiplicity x):=by
  apply (po_at _ _ fn).scale
  unfold po
  change ((f.map jK).rootMultiplicity (jK x):ℤ)=_
  rw[←eq_rootMultiplicity_map (jK).injective]
 have hh:nodeMiddle D i+1=((D.gj 1).rootMultiplicity x:ℤ):=by
  have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
   fun v=> hn ((IsFractionRing.injective K[X] E) (by simpa using v))
  obtain ⟨mn,ms⟩:=simple64 i
  unfold nodeMiddle
  rw[ord_div _ (nz _ G₀.middle) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one]
  exact sub_add_cancel _ _
 refine native64 G₀ (nativeDomainEmbedding i) _ _ _ _ _ _ (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))
   (atp _ D.g2_ne_zero) ((atp _ G₀.middle).scale (by rw[y,hh]))
   (atp _ G₀.qNonzero) d B.leading_nonnegative B.wronskian_order ?_ ?_ big
 ·intro pos
  apply move64 (e:=pol liftY) pos
  ·have hn:planeValue S+planeMap liftY≠0:=by
    intro z;rw[z,general_ord_zero] at pos;omega
   rw[pol,←map_add]
   exact congrArg Neg.neg (ord_extend jK x _ hn).symm
  exact gePol62 _ _
 intro _ lo hi
 have hc:0≤betaContactConstant (D.k i):=by unfold betaContactConstant;split_ifs<;>decide
 rcases B.third_term_alternative with h|h|h<;>omega

variable {x:L} {A T V W J:G} {a H ρ τ y θ:ℤ}
theorem Ready.test64 (B:Ready x A T V W J a ρ τ y θ)
 (ha:0≤a) (hy:0≤y) (ht:8≤τ) (tp:0≤tt θ τ y) (d:-12≤8*a+20*ρ-8*τ)
 (ys:y≤1):
 Test x A T V W J (zz a ρ τ y) (tt θ τ y) (levelBudget64 a ρ τ y (tt θ τ y)):=by
 apply B _ tp
 all_goals simp only [levelBudget64,tt,zz] at tp ⊢ <;> omega

theorem Ready.law64 (B:Ready x A T V W J a ρ τ y θ)
 (D₁:Tape A T) (contact:Contact64 x V a H ρ τ y)
 (ha:0≤a) (hy:0≤y) (ht:8≤τ) (tp:0≤tt θ τ y) (d:-12≤8*a+20*ρ-8*τ)
 (ys:y≤1):
 Law64 D₁.j a H ρ τ y (tt θ τ y) (D₁.fee x):=by
 let z:=zz a ρ τ y
 let t:=tt θ τ y
 let b:=levelBudget64 a ρ τ y t
 have C:Test x A T V W J z t b:=B.test64 ha hy ht tp d ys
 have fl:=D₁.fl C.af C.tf
 have R (h:2≤D₁.j):Test x D₁.R T (V+A) (W+D₁.R) J (root1 z t) t b:=
  C.shift (D₁.az (by omega)) (D₁.rr h) (by
   have p:=fl.az (by omega)
   have q:=fl.sz h
   unfold root1;omega)
 have U (h:3≤D₁.j):Test x D₁.U T (V+A+D₁.R) (W+D₁.R+D₁.U) J (root2 z t) t b:=
  (R (by omega)).shift (D₁.rz h) (D₁.uu h) (by
   have p:=fl.rz h
   have q:=fl.sz (by omega)
   unfold root2 root1;omega)
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·intro e;rw[D₁.f0 e];exact C.logA (D₁.a e)
 ·intro e h;rw[D₁.f1 e];exact C.logT (D₁.s e) h
 ·intro e;rw[D₁.f2 e];exact (R e.ge).logA (D₁.r e)
 ·intro e;rw[D₁.f3 e];exact (U e.ge).logA (D₁.u e)
 ·intro h lo hi sm
  have e:=C.der2
  rw[D₁.sz h,zero_mul,zero_add,mul_comm] at e
  exact (contact ht lo hi sm _ (e.left C.tf)).1
 ·intro h lo hi sm low b3 t3 s3
  change 3≤t at t3
  change 3≤t+root1 z t at s3
  have e:=(R (by omega)).mark (D₁.rz h) (by omega) b3
  rw[rationalDerivative_add,D₁.az (by omega),add_zero] at e
  exact (not_le_of_gt low) ((contact ht lo hi sm _ e).2 le_rfl)
 intro h lo hi sm low b3 t3 s3
 change 3≤t at t3
 change 3≤t+root2 z t at s3
 have e:=(U (by omega)).mark (D₁.uz h) (by omega) b3
 rw[rationalDerivative_add,rationalDerivative_add,D₁.az (by omega),D₁.rz (by omega),add_zero,add_zero] at e
 exact (not_le_of_gt low) ((contact ht lo hi sm _ e).2 le_rfl)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaExterior63

section UnitBetaEarlyRule68
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false

/-- The first two tests of the derivative tower only depend on parity.
At the next step it suffices to know both input orders are even. -/
structure EarlyFloor68 (l:ℕ) (z t φ:ℤ) : Prop where
 first : l = 0 → -(z%2) ≤ φ
 firstEven : 1 ≤ l → z%2 = 0
 second : l = 1 → -(t%2) ≤ φ
 secondEven : 2 ≤ l → t%2 = 0

theorem early_shift68 {l:ℕ} {z t φ n:ℤ}
 (f:Floor60 l (z-6*n) (t-4*n) φ) : EarlyFloor68 l z t φ := by
 have a : (z-6*n)%2 = z%2 := by omega
 have b : (t-4*n)%2 = t%2 := by omega
 exact ⟨fun h => by simpa only [a] using f.a h,
        fun h => by simpa only [a] using f.az h,
        fun h => by simpa only [b] using f.s h,
        fun h => by simpa only [b] using f.sz h⟩

variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}

/-- No divisibility condition on the denominator order is needed here. -/
theorem early_lower68 (c:g^4=Ndom.coeff 1) (qn:q≠0) (L₁:Lab d g) (x:L) :
 EarlyFloor68 L₁.j (zz (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x))
 (tt (po q x) (tauOrder d x) (sourceOrder d x)) (L₁.fee x) := by
 have ha:At x (pol (D.gj 2)) (leadingOrder D x):=po_at _ _ D.g2_ne_zero
 have hs:At x (pol d.source) (sourceOrder d x):=po_at _ _ (sn d)
 have hd:At x (pol d.d) (tauOrder d x):=po_at _ _ d.d_ne
 have he:=po_at x _ d.e_ne
 refine early_shift68 (n:=po d.e x) (L₁.fl ?_ ?_)
 · exact (((ha.prod hs).prod (ra d x)).quot (((he.power 3).prod hd).power 2)).scale (by unfold zz;omega)
 · exact ((hs.prod (po_at x _ qn)).quot ((((ga x c).prod (he.power 2)).prod
     (hd.power 2)).power 2)).scale (by unfold tt;omega)

def EarlyReady68 (a ρ τ y t:ℤ) : Prop :=
 0 < τ ∧ 0 ≤ t ∧ 0 ≤ levelBudget64 a ρ τ y t ∧ 2 ≤ a+ρ+6*τ

structure EarlyLaw68 (l:ℕ) (z t b φ:ℤ) : Prop where
 parity : (z < 0 → z%2 = 0) ∧ (t+z < 0 → (t+z)%2 = 0)
 first : l = 0 → fee64 z t b ≤ φ
 second : l = 1 → z < 0 → min (b-1) t-z-t ≤ φ
 shifted : 2 ≤ l →
   (root1 z t < 0 → root1 z t%2 = 0) ∧
   (t + root1 z t < 0 → (t + root1 z t)%2 = 0)

theorem Ready.early68 {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
 (B:Ready x A T V W J a ρ τ y θ) (L₁:Tape A T)
 (hy:0≤y) (hr:EarlyReady68 a ρ τ y (tt θ τ y)) :
 EarlyLaw68 L₁.j (zz a ρ τ y) (tt θ τ y)
   (levelBudget64 a ρ τ y (tt θ τ y)) (L₁.fee x) := by
 let z:=zz a ρ τ y
 let t:=tt θ τ y
 let b:=levelBudget64 a ρ τ y t
 obtain ⟨_,ht,hb,hp⟩:=hr
 have C:Test x A T V W J z t b := by
  refine B _ ht hb ?_ ?_ ?_ hy hp
  all_goals simp only [b,levelBudget64,t,tt,z,zz] <;> omega
 have f:=L₁.fl C.af C.tf
 refine ⟨C.parity,?_,?_,?_⟩
 · intro h
   rw [L₁.f0 h]
   exact C.logA (L₁.a h)
 · intro h neg
   rw [L₁.f1 h]
   exact C.logT (L₁.s h) neg
 · intro h
   have R : Test x L₁.R T (V+A) (W+L₁.R) J (root1 z t) t b :=
     C.shift (L₁.az (by omega)) (L₁.rr h) (by
       have p:=f.az (by omega)
       have q:=f.sz h
       unfold root1
       omega)
   exact R.parity

end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
/-- At the two early levels, parity is available even when the
ordinary full tower cannot yet be used. Further down only the
parity conditions, independent of the fee, are required. -/
structure EarlyInfo68 (j:ℕ) (a ρ τ y t φ:ℤ):Prop where
 floor : EarlyFloor68 j (zz a ρ τ y) t φ
 law : EarlyReady68 a ρ τ y t →
   EarlyLaw68 j (zz a ρ τ y) t (levelBudget64 a ρ τ y t) φ

def CheckTape68 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole65 a ρ τ → EarlyInfo68 j a ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)

def TotalTape68 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckTape68 p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaEarlyRule68

section UnitBetaLocal0Step63
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowFour68_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))+6436220:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f24 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f25 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f26 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f27 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))+6436220) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases f19 with f19|f19
  ·linarith only[f19,f21]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f21,hh2]
   ·rcases lt_or_ge (τ/4) (1) with hh3|hh3
    ·linarith only[f11,f24,hh2,hh3]
    ·rcases lt_or_ge t (2) with hh4|hh4
     ·rcases f20 with f20|f20|f20|f20
      ·linarith only[f20,f24,hh3]
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh6|hh6
       ·rcases lt_or_ge ρ (2) with hh7|hh7
        ·linarith only[f0,f1,f14,f19,f20,f27,f6,hh6,hh7]
        ·rcases lt_or_ge (τ/4) (2) with hh9|hh9
         ·linarith only[f1,f13,f19,f24,f27,f6,f7,hh6,hh7,hh9]
         ·rcases f17 with f17|f17|f17
          ·linarith only[f17,f24,hh9]
          ·rcases lt_or_ge (τ/2) (5) with hh11|hh11
           ·linarith only[f11,f17,hh11]
           ·rcases lt_or_ge (τ/4) (3) with hh12|hh12
            ·linarith only[f11,f24,hh11,hh12]
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh13|hh13
             ·rcases lt_or_ge ρ (5) with hh14|hh14
              ·linarith only[f0,f1,f14,f19,f20,f27,f6,hh13,hh14]
              ·rcases lt_or_ge (τ/4) (4) with hh15|hh15
               ·linarith only[bad,f0,f10,f13,f16,f18,f24,f5,f7,f9,hh14,hh15]
               ·rcases lt_or_ge ρ (6) with hh16|hh16
                ·linarith only[bad,f0,f10,f14,f16,f20,f24,f4,f6,f9,hh15,hh16,hh4]
                ·rcases lt_or_ge τ (17) with hh17|hh17
                 ·linarith only[bad,f0,f10,f13,f16,f18,f5,f7,f9,hh16,hh17]
                 ·rcases lt_or_ge (ρ) (7) with ht0|ht0
                  ·rcases lt_or_ge (τ/2) (9) with ht0|ht0
                   ·linarith only[f11,hh17,ht0]
                   ·linarith only[bad,f10,f11,f13,f16,f18,f20,f5,f7,f9,ht0]
                  ·linarith only[bad,f10,f13,f16,f18,f20,f5,f7,f9,ht0]
             ·linarith only[bad,f0,f1,f10,f13,f16,f18,f24,f27,f4,f6,f9,hh12,hh13,hh4]
          ·linarith only[bad,f10,f13,f14,f17,f18,f20,f24,f5,f9,hh9]
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·linarith only[bad,f0,f1,f10,f13,f15,f18,f24,f26,f27,f5,f6,f9,hh3,hh6,hh7]
        ·linarith only[f26,hh4,hh7]
      ·linarith only[bad,f10,f13,f15,f18,f20,f24,f4,f5,f9,hh3]
      ·linarith only[bad,f10,f13,f15,f18,f20,f24,f4,f5,f9,hh3]
     ·rcases f20 with f20|f20|f20|f20
      ·linarith only[f20,f24,hh3]
      ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
       ·linarith only[bad,f0,f10,f12,f14,f15,f18,f20,f24,f4,f9,hh3,hh6]
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-2) with hh7|hh7
        ·rcases lt_or_ge ρ (1) with hh8|hh8
         ·linarith only[bad,f0,f1,f10,f14,f16,f19,f20,f25,f4,f9,hh7,hh8]
         ·rcases lt_or_ge (τ/4) (2) with hh9|hh9
          ·linarith only[bad,f0,f1,f10,f16,f18,f24,f25,f5,f6,f9,hh4,hh7,hh8,hh9]
          ·rcases f17 with f17|f17|f17
           ·linarith only[f17,f24,hh9]
           ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
            ·linarith only[f17,f24,hh11]
            ·linarith only[bad,f10,f14,f16,f18,f20,f24,f4,f6,f9,hh11,hh4]
           ·linarith only[bad,f10,f17,f18,f20,f24,f4,f5,f6,f9,hh4,hh9]
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
         ·linarith only[f25,f27,hh4,hh7,hh8]
         ·rcases lt_or_ge (t/2) (2) with hh10|hh10
          ·linarith only[bad,f0,f1,f10,f13,f15,f18,f24,f26,f27,f4,f6,f9,hh10,hh3,hh8]
          ·linarith only[bad,f0,f1,f10,f12,f16,f18,f20,f26,f27,f4,f6,f9,hh10,hh6,hh8]
      ·linarith only[bad,f10,f13,f15,f18,f20,f24,f4,f6,f9,hh3,hh4]
      ·linarith only[bad,f10,f13,f15,f18,f20,f24,f4,f6,f9,hh3,hh4]
 ·rcases f19 with f19|f19
  ·linarith only[bad,f10,f13,f15,f19,f21,f4,f5,f9]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f19,hh2]
   ·rcases lt_or_ge (τ/4) (1) with hh3|hh3
    ·linarith only[f11,f24,hh2,hh3]
    ·rcases f20 with f20|f20|f20|f20
     ·linarith only[f20,f24,hh3]
     ·rcases lt_or_ge (ρ/2) (1) with hh5|hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh6|hh6
       ·linarith only[f0,f1,f12,f14,f19,f20,f27,f6,hh5,hh6]
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·linarith only[f1,f12,f13,f24,f26,f27,f6,hh3,hh5,hh6,hh7]
        ·rcases lt_or_ge (ρ/2) (0) with hh8|hh8
         ·linarith only[bad,f0,f10,f12,f15,f18,f20,f21,f24,f4,f9,hh3,hh8]
         ·rcases lt_or_ge (a+y+ρ-2*τ) (-4) with hh9|hh9
          ·rcases lt_or_ge (excess65 4 τ) (3) with hh10|hh10
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-2) with hh11|hh11
            ·rcases lt_or_ge (τ/4) (2) with hh12|hh12
             ·linarith only[bad,f0,f1,f10,f14,f16,f19,f24,f25,f26,f5,f6,f9,hh11,hh12,hh7]
             ·linarith only[f16,f24,hh10,hh12]
            ·linarith only[f25,hh11,hh9]
           ·linarith only[bad,f0,f1,f10,f12,f13,f18,f20,f27,f4,f6,f9,hh10,hh5,hh6]
          ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh10|hh10
           ·linarith only[f26,f27,hh10,hh7,hh9]
           ·rcases lt_or_ge (t/2) (2) with hh11|hh11
            ·linarith only[bad,f0,f1,f10,f13,f15,f18,f24,f26,f27,f4,f6,f9,hh10,hh11,hh3]
            ·linarith only[bad,f0,f1,f10,f12,f16,f18,f20,f26,f4,f6,f9,hh11,hh8,hh9]
      ·rcases lt_or_ge (τ/4) (2) with hh6|hh6
       ·linarith only[bad,f0,f10,f12,f13,f16,f18,f24,f5,f7,f9,hh5,hh6]
       ·rcases f17 with f17|f17|f17
        ·linarith only[f17,f24,hh6]
        ·rcases lt_or_ge (τ/2) (5) with hh8|hh8
         ·linarith only[f11,f17,hh8]
         ·rcases lt_or_ge (τ/4) (3) with hh9|hh9
          ·linarith only[f11,f24,hh8,hh9]
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-9) with hh10|hh10
           ·rcases lt_or_ge τ (13) with hh11|hh11
            ·linarith only[f0,f1,f14,f19,f25,f7,hh10,hh11]
            ·rcases lt_or_ge (τ/2) (7) with hh12|hh12
             ·linarith only[f11,hh11,hh12]
             ·rcases lt_or_ge (τ/4) (4) with hh13|hh13
              ·linarith only[f11,f24,hh12,hh13]
              ·rcases lt_or_ge ρ (6) with hh14|hh14
               ·linarith only[bad,f0,f10,f16,f18,f20,f21,f24,f4,f9,hh13,hh14]
               ·rcases lt_or_ge τ (17) with hh15|hh15
                ·linarith only[bad,f0,f10,f13,f16,f18,f5,f7,f9,hh14,hh15]
                ·rcases lt_or_ge (ρ) (7) with ht0|ht0
                 ·rcases lt_or_ge (τ/2) (9) with ht0|ht0
                  ·linarith only[f11,hh15,ht0]
                  ·linarith only[bad,f10,f11,f13,f16,f18,f20,f5,f7,f9,ht0]
                 ·linarith only[bad,f10,f13,f16,f18,f20,f5,f7,f9,ht0]
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·linarith only[bad,f0,f1,f10,f13,f16,f18,f24,f25,f26,f5,f6,f9,hh10,hh11,hh9]
            ·linarith only[bad,f10,f16,f18,f20,f21,f24,f26,f4,f6,f9,hh11,hh9]
        ·linarith only[bad,f10,f13,f14,f17,f18,f20,f24,f5,f9,hh6]
     ·linarith only[bad,f10,f13,f15,f18,f20,f24,f4,f5,f9,hh3]
     ·linarith only[bad,f10,f13,f15,f18,f20,f24,f4,f5,f9,hh3]

private theorem rowFour68_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))+3094166:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 ≤ m:=s.hit rfl h₀ h₁ h₂ h₃ lev.1 lev.2
 have hard (h₀:8 ≤ τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard lev.2 h₀ (.inl ⟨rfl,h₁⟩)).odd lev.1 h₂
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f24 : 0 ≤ 1-a ∨ 0 ≤ -H ∨ 0 ≤ 3-τ ∨ 0 ≤ i-1 := by clear * - pay;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f30 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f34 : 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t ∧ 0 ≤ -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t) := by clear * - hrz;omega
 have f35 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ 7-τ ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4) ∧ 0 ≤ 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2) := by clear * - hard d;omega
 have f36 : 0 ≤ τ-(5) ∨ 0 ≤ (3)-τ ∨ 0 ≤ a-(4) ∨ 0 ≤ (2)-a ∨ 0 ≤ ρ-(1) ∨ 0 ≤ (-1)-ρ ∨ 0 ≤ H-(5) ∨ 0 ≤ (3)-H ∨ 0 ≤ m-1 := by clear * - hit;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))+3094166) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases lt_or_ge t (0) with hh1|hh1
  ·linarith only[f13,f18,f6,f7,hh1]
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
   ·linarith only[f2,f25,hh2]
   ·rcases lt_or_ge a (2) with hh3|hh3
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·linarith only[f0,f2,f8,hh2,hh3,hh4]
     ·rcases f19 with f19|f19
      ·linarith only[bad,f0,f10,f13,f15,f19,f5,f6,f9,hh1,hh4]
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·linarith only[f11,f19,hh6]
       ·rcases lt_or_ge (τ/4) (1) with hh8|hh8
        ·linarith only[f11,f30,hh6,hh8]
        ·rcases lt_or_ge t (1) with hh10|hh10
         ·rcases lt_or_ge ρ (2) with hh11|hh11
          ·linarith only[f0,f13,f19,f2,f30,f6,hh10,hh11,hh2,hh8]
          ·rcases lt_or_ge τ (6) with hh13|hh13
           ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh14|hh14
            ·linarith only[f1,f19,f33,f7,hh1,hh11,hh13,hh14]
            ·linarith only[bad,f0,f1,f10,f13,f15,f18,f30,f33,f5,f6,f9,hh10,hh14,hh8]
           ·rcases lt_or_ge (τ/4) (2) with hh14|hh14
            ·linarith only[f30,hh13,hh14]
            ·rcases f17 with f17|f17|f17
             ·linarith only[f17,f30,hh14]
             ·rcases lt_or_ge (τ/2) (5) with hh16|hh16
              ·linarith only[f11,f17,hh16]
              ·rcases lt_or_ge (τ/4) (3) with hh17|hh17
               ·linarith only[f11,f30,hh16,hh17]
               ·rcases lt_or_ge ρ (5) with hh18|hh18
                ·linarith only[f0,f13,f19,f2,f30,f6,hh10,hh17,hh18,hh2]
                ·rcases lt_or_ge (τ/2) (7) with hh19|hh19
                 ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh20|hh20
                  ·linarith only[f1,f11,f19,f33,f7,hh1,hh18,hh19,hh20]
                  ·linarith only[bad,f0,f1,f10,f13,f16,f18,f30,f33,f5,f6,f9,hh10,hh17,hh20]
                 ·rcases lt_or_ge (τ/4) (4) with hh20|hh20
                  ·linarith only[f11,f30,hh19,hh20]
                  ·rcases lt_or_ge ρ (7) with hh21|hh21
                   ·linarith only[f0,f13,f19,f2,f30,f6,hh10,hh2,hh20,hh21]
                   ·rcases lt_or_ge (τ/4) (5) with hh22|hh22
                    ·linarith only[bad,f0,f10,f13,f16,f18,f30,f5,f7,f9,hh21,hh22]
                    ·linarith only[bad,f10,f13,f16,f19,f2,f30,f5,f6,f9,hh10,hh2,hh22]
             ·linarith only[bad,f10,f13,f17,f2,f30,f4,f6,f9,hh10,hh14,hh2,hh3]
         ·rcases lt_or_ge (t/2) (1) with hh11|hh11
          ·linarith only[f32,hh10,hh11]
          ·rcases lt_or_ge (a+y+ρ-2*τ) (-4) with hh12|hh12
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-2) with hh13|hh13
            ·rcases lt_or_ge ρ (2) with hh14|hh14
             ·linarith only[f0,f1,f19,f2,f31,hh13,hh14,hh2,hh3]
             ·rcases lt_or_ge H (3) with hh16|hh16
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh17|hh17
               ·rcases f17 with f17|f17|f17
                ·linarith only[f0,f1,f17,f19,f2,f32,f33,f6,hh11,hh16,hh17,hh2]
                ·rcases lt_or_ge (τ/2) (5) with hh19|hh19
                 ·linarith only[f11,f17,hh19]
                 ·linarith only[bad,f10,f11,f16,f18,f2,f32,f4,f6,f9,hh11,hh19,hh2,hh3]
                ·linarith only[bad,f0,f10,f17,f18,f2,f32,f4,f6,f9,hh11,hh14,hh2,hh3]
               ·linarith only[bad,f0,f1,f10,f16,f18,f32,f33,f4,f6,f9,hh11,hh14,hh17,hh3]
              ·linarith only[bad,f0,f10,f16,f18,f2,f4,f5,f9,hh14,hh16,hh2]
            ·linarith only[f31,hh12,hh13]
           ·linarith only[bad,f0,f1,f10,f15,f18,f30,f32,f4,f6,f9,hh11,hh12,hh3,hh8]
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·linarith only[f3,f4,hh3,hh4]
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·linarith only[f13,f18,f32,f6,hh3,hh5]
      ·rcases f19 with f19|f19
       ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh7|hh7
        ·linarith only[bad,f0,f1,f10,f15,f18,f19,f2,f32,f4,f6,f9,hh2,hh5,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh8|hh8
         ·linarith only[f31,hh7,hh8]
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (4) with hh9|hh9
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f31,f34,f4,f6,f8,f9,hh8,hh9]
          ·rcases f21 with f21|f21
           ·linarith only[f19,f21]
           ·rcases lt_or_ge t (4) with hh11|hh11
            ·linarith only[bad,f0,f1,f10,f13,f15,f19,f34,f4,f6,f8,f9,hh11,hh9]
            ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh12|hh12
             ·linarith only[bad,f10,f15,f19,f2,f21,f4,f6,f9,hh11,hh12]
             ·rcases lt_or_ge ρ (-3) with hh13|hh13
              ·rcases lt_or_ge (a/2) (5) with hh14|hh14
               ·linarith only[f0,f2,f3,f4,f8,hh12,hh13,hh14]
               ·rcases lt_or_ge t (5) with hh15|hh15
                ·linarith only[f13,f18,f3,f4,f6,hh14,hh15]
                ·rcases lt_or_ge (t/2) (3) with hh16|hh16
                 ·linarith only[f32,hh15,hh16]
                 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh17|hh17
                  ·linarith only[bad,f10,f15,f19,f2,f21,f32,f4,f6,f9,hh16,hh17]
                  ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (4) with hh18|hh18
                   ·linarith only[bad,f0,f1,f10,f15,f18,f19,f2,f32,f33,f4,f6,f9,hh16,hh17,hh18]
                   ·rcases lt_or_ge H (0) with hh19|hh19
                    ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (5) with hh20|hh20
                     ·linarith only[f0,f1,f18,f19,f21,f31,f33,f6,hh18,hh19,hh20]
                     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh21|hh21
                      ·linarith only[f0,f1,f19,f2,f21,f31,f8,hh20,hh21]
                      ·rcases lt_or_ge (ρ) (-7) with ht0|ht0
                       ·linarith only[bad,f10,f13,f15,f19,f21,f4,f9,ht0]
                       ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh21,ht0]
                    ·linarith only[bad,f10,f15,f19,f2,f21,f4,f9,hh17,hh19]
              ·linarith only[bad,f0,f10,f15,f19,f2,f4,f6,f9,hh11,hh12,hh13]
       ·rcases f20 with f20|f20|f20|f20
        ·linarith only[f19,f20]
        ·rcases lt_or_ge (τ/4) (1) with hh8|hh8
         ·linarith only[f19,f30,hh8]
         ·rcases lt_or_ge (ρ/2) (0) with hh9|hh9
          ·linarith only[bad,f0,f10,f12,f15,f18,f2,f20,f30,f4,f9,hh2,hh8,hh9]
          ·rcases f24 with f24|f24|f24|f24
           ·linarith only[f24,hh3]
           ·rcases lt_or_ge (a+y+ρ-2*τ) (-3) with hh11|hh11
            ·rcases lt_or_ge ρ (1) with hh12|hh12
             ·linarith only[f0,f1,f19,f20,f24,hh11,hh12]
             ·rcases lt_or_ge (τ/4) (2) with hh13|hh13
              ·linarith only[f1,f24,f30,f32,f6,hh11,hh12,hh13,hh5]
              ·rcases f17 with f17|f17|f17
               ·linarith only[f17,f30,hh13]
               ·rcases lt_or_ge (τ/2) (5) with hh15|hh15
                ·linarith only[f11,f17,hh15]
                ·rcases lt_or_ge (τ/4) (3) with hh16|hh16
                 ·linarith only[f11,f30,hh15,hh16]
                 ·rcases lt_or_ge ρ (4) with hh17|hh17
                  ·linarith only[bad,f0,f10,f16,f18,f20,f24,f30,f4,f9,hh16,hh17]
                  ·rcases lt_or_ge (τ/4) (4) with hh18|hh18
                   ·linarith only[bad,f0,f10,f16,f18,f3,f30,f32,f4,f6,f9,hh17,hh18,hh4,hh5]
                   ·linarith only[bad,f10,f16,f18,f20,f3,f30,f32,f4,f6,f9,hh18,hh4,hh5]
               ·linarith only[bad,f10,f13,f17,f18,f20,f3,f30,f9,hh13,hh3,hh4]
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh12|hh12
             ·linarith only[f31,hh11,hh12]
             ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh14|hh14
              ·rcases lt_or_ge (a/2) (2) with hh15|hh15
               ·linarith only[bad,f0,f1,f10,f15,f18,f3,f30,f31,f32,f4,f6,f9,hh12,hh15,hh5,hh8]
               ·linarith only[bad,f0,f1,f10,f13,f15,f18,f3,f30,f31,f33,f6,f9,hh12,hh14,hh15,hh8]
              ·linarith only[bad,f0,f1,f10,f12,f13,f15,f16,f18,f33,f4,f6,f9,hh14,hh9]
           ·linarith only[f24,f30,hh8]
           ·rcases lt_or_ge a (3) with hh11|hh11
            ·rcases lt_or_ge ρ (1) with hh12|hh12
             ·linarith only[f0,f2,f30,hh11,hh12,hh2,hh8]
             ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh14|hh14
               ·linarith only[f1,f11,f19,f32,f33,hh12,hh13,hh14,hh3,hh5]
               ·linarith only[bad,f0,f1,f10,f15,f18,f24,f3,f30,f33,f6,hh11,hh12,hh14,hh4,hh8]
              ·rcases lt_or_ge (τ/4) (2) with hh14|hh14
               ·linarith only[f11,f30,hh13,hh14]
               ·rcases f17 with f17|f17|f17
                ·linarith only[f17,f30,hh14]
                ·rcases lt_or_ge (τ/4) (3) with hh16|hh16
                 ·linarith only[f17,f30,hh16]
                 ·linarith only[bad,f10,f16,f18,f2,f24,f3,f30,f32,f6,hh11,hh16,hh2,hh4,hh5]
                ·linarith only[bad,f10,f13,f17,f18,f20,f24,f3,f30,hh14,hh3,hh4]
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·rcases lt_or_ge ρ (1) with hh13|hh13
              ·linarith only[f0,f2,f3,f30,f4,hh12,hh13,hh2,hh8]
              ·rcases lt_or_ge τ (6) with hh14|hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh15|hh15
                ·linarith only[f1,f19,f32,f33,hh11,hh13,hh14,hh15,hh5]
                ·linarith only[bad,f0,f1,f10,f15,f18,f24,f3,f30,f33,f4,f6,hh12,hh13,hh15,hh8]
               ·rcases lt_or_ge (τ/4) (2) with hh15|hh15
                ·linarith only[f30,hh14,hh15]
                ·rcases f17 with f17|f17|f17
                 ·linarith only[f17,f30,hh15]
                 ·rcases lt_or_ge (τ/2) (5) with hh17|hh17
                  ·linarith only[f11,f17,hh17]
                  ·rcases lt_or_ge (τ/4) (3) with hh18|hh18
                   ·linarith only[f11,f30,hh17,hh18]
                   ·rcases lt_or_ge ρ (4) with hh19|hh19
                    ·linarith only[f0,f2,f3,f30,f4,hh12,hh18,hh19,hh2]
                    ·rcases lt_or_ge (τ/4) (4) with hh20|hh20
                     ·linarith only[bad,f0,f10,f16,f18,f24,f30,f32,f4,f6,hh11,hh19,hh20,hh5]
                     ·linarith only[bad,f10,f16,f18,f20,f24,f30,f32,f4,f6,hh11,hh20,hh5]
                 ·linarith only[bad,f10,f13,f17,f18,f20,f24,f4,hh11,hh14]
             ·rcases lt_or_ge (excess65 4 τ) (2) with hh13|hh13
              ·rcases lt_or_ge t (3) with hh15|hh15
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh16|hh16
                ·linarith only[f0,f1,f16,f19,f20,f3,f32,f33,f4,f6,hh12,hh13,hh16,hh5]
                ·linarith only[bad,f0,f1,f10,f13,f15,f18,f24,f3,f30,f33,f6,hh12,hh15,hh16,hh8]
               ·rcases lt_or_ge (t/2) (2) with hh16|hh16
                ·linarith only[f32,hh15,hh16]
                ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                 ·linarith only[bad,f0,f10,f11,f12,f16,f18,f24,f3,f32,f4,f6,hh12,hh16,hh17,hh9]
                 ·linarith only[f11,f16,hh13,hh17]
              ·rcases lt_or_ge τ (5) with hh14|hh14
               ·linarith only[bad,f10,f13,f18,f20,f24,f3,f4,hh12,hh13,hh14]
               ·rcases lt_or_ge (τ/2) (3) with hh15|hh15
                ·linarith only[f11,hh14,hh15]
                ·rcases lt_or_ge (τ/4) (2) with hh16|hh16
                 ·linarith only[f11,f30,hh15,hh16]
                 ·rcases f17 with f17|f17|f17
                  ·linarith only[f17,f30,hh16]
                  ·rcases lt_or_ge (τ/4) (3) with hh18|hh18
                   ·linarith only[f17,f30,hh18]
                   ·rcases lt_or_ge (ρ) (4) with ht0|ht0
                    ·linarith only[bad,f10,f16,f18,f20,f24,f3,f30,f4,hh12,hh18,ht0]
                    ·linarith only[bad,f10,f13,f16,f18,f20,f24,f3,f4,hh12,ht0]
                  ·linarith only[bad,f10,f13,f17,f18,f20,f24,f3,hh11,hh12,hh14]
        ·rcases lt_or_ge (τ/2) (1) with ht0|ht0
         ·linarith only[f11,f19,ht0]
         ·linarith only[bad,f10,f11,f13,f15,f18,f20,f32,f4,f6,f9,hh5,ht0]
        ·linarith only[bad,f10,f13,f15,f18,f19,f20,f3,f4,f9,hh4]
 ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh1|hh1
  ·rcases f19 with f19|f19
   ·linarith only[f19,f25]
   ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh3|hh3
    ·rcases lt_or_ge (t/2) (1) with hh5|hh5
     ·linarith only[f19,f25,f32,f6,f7,hh5]
     ·rcases lt_or_ge τ (5) with hh6|hh6
      ·linarith only[f0,f1,f14,f19,f32,f33,f7,hh3,hh5,hh6]
      ·rcases lt_or_ge (τ/2) (3) with hh7|hh7
       ·linarith only[f11,hh6,hh7]
       ·rcases lt_or_ge (τ/4) (2) with hh8|hh8
        ·linarith only[f11,f30,hh7,hh8]
        ·rcases f17 with f17|f17|f17
         ·linarith only[f17,f30,hh8]
         ·rcases lt_or_ge (τ/2) (5) with hh10|hh10
          ·linarith only[f11,f17,hh10]
          ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
           ·linarith only[f11,f30,hh10,hh11]
           ·rcases f35 with f35|f35|f35|f35
            ·linarith only[bad,f10,f16,f18,f25,f30,f32,f35,f5,f6,f9,hh11,hh5]
            ·linarith only[f17,f35]
            ·linarith only[bad,f0,f1,f10,f14,f16,f18,f25,f30,f34,f35,f4,f6,f9,hh11]
            ·rcases lt_or_ge ((t+(a+y+ρ-2*τ+t)/2)/4) (-1) with hh13|hh13
             ·linarith only[bad,f0,f1,f10,f14,f16,f18,f25,f32,f34,f35,f5,f6,f9,hh13,hh5]
             ·linarith only[bad,f0,f1,f10,f14,f16,f18,f25,f30,f34,f35,f4,f6,f9,hh11,hh13]
         ·linarith only[bad,f10,f14,f17,f18,f25,f30,f5,f7,f9,hh8]
    ·linarith only[f33,f34,hh1,hh3]
  ·rcases lt_or_ge (τ/4) (1) with hh2|hh2
   ·linarith only[bad,f10,f14,f15,f18,f25,f30,f5,f7,f9,hh2]
   ·rcases f24 with f24|f24|f24|f24
    ·linarith only[bad,f0,f1,f10,f14,f15,f18,f24,f30,f34,f4,f6,f9,hh1,hh2]
    ·linarith only[bad,f0,f1,f10,f15,f18,f24,f25,f30,f34,f5,f6,f9,hh1,hh2]
    ·linarith only[f24,f30,hh2]
    ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36|f36
     ·linarith only[bad,f0,f1,f10,f14,f16,f18,f24,f25,f34,f36,f4,f6,hh1]
     ·linarith only[f30,f36,hh2]
     ·linarith only[bad,f10,f14,f15,f16,f18,f24,f25,f36,f4]
     ·linarith only[bad,f0,f1,f10,f14,f15,f18,f24,f30,f34,f36,f4,f6,hh1,hh2]
     ·linarith only[bad,f0,f1,f10,f15,f18,f24,f25,f30,f34,f36,f4,f6,hh1,hh2]
     ·linarith only[bad,f0,f10,f14,f15,f18,f24,f25,f30,f36,f4,hh2]
     ·linarith only[bad,f10,f14,f15,f16,f18,f24,f25,f36,f4]
     ·linarith only[bad,f0,f1,f10,f15,f18,f24,f25,f30,f34,f36,f4,f6,hh1,hh2]
     ·linarith only[bad,f0,f1,f14,f15,f18,f24,f25,f30,f34,f36,f4,f6,hh1,hh2]

private theorem rowFour68_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))-244900*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp:=s.double63
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f34 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f37 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))-244900*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases f19 with f19|f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
   ·linarith only[f11,f19,hh3]
   ·rcases lt_or_ge (τ/4) (1) with hh4|hh4
    ·linarith only[f11,f34,hh3,hh4]
    ·rcases lt_or_ge (t/2) (1) with hh5|hh5
     ·linarith only[f13,f19,f36,f6,f7,hh5]
     ·rcases lt_or_ge ρ (2) with hh6|hh6
      ·linarith only[f0,f14,f25,f34,hh4,hh6]
      ·rcases lt_or_ge (τ/4) (2) with hh7|hh7
       ·linarith only[bad,f0,f10,f16,f18,f25,f34,f36,f5,f6,f9,hh5,hh6,hh7]
       ·linarith only[bad,f10,f14,f16,f18,f25,f34,f36,f5,f6,f9,hh5,hh7]
 ·rcases lt_or_ge (t/2) (1) with hh1|hh1
  ·linarith only[f13,f18,f25,f36,f6,hh1]
  ·rcases f19 with f19|f19
   ·rcases f21 with f21|f21
    ·linarith only[f19,f21]
    ·rcases lt_or_ge (ρ/2) (-1) with hh4|hh4
     ·linarith only[bad,f0,f10,f12,f13,f15,f19,f21,f26,f4,f9,hh4]
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (2) with hh5|hh5
      ·linarith only[bad,f0,f1,f10,f15,f18,f19,f21,f26,f36,f37,f4,f6,f9,hh1,hh5]
      ·linarith only[bad,f0,f1,f10,f12,f13,f15,f19,f26,f37,f4,f6,f9,hh4,hh5]
   ·rcases f20 with f20|f20|f20|f20
    ·linarith only[f19,f20]
    ·rcases lt_or_ge (τ/4) (1) with hh4|hh4
     ·linarith only[f19,f34,hh4]
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh5|hh5
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
        ·linarith only[f0,f1,f14,f19,f20,f37,f6,hh6,hh8]
        ·rcases lt_or_ge ρ (1) with hh9|hh9
         ·linarith only[bad,f0,f1,f10,f14,f16,f19,f20,f26,f35,f4,f9,hh5,hh9]
         ·linarith only[bad,f0,f1,f10,f16,f18,f20,f26,f35,f37,f4,f6,f9,hh5,hh8,hh9]
       ·rcases lt_or_ge (τ/4) (2) with hh8|hh8
        ·linarith only[bad,f0,f10,f16,f18,f26,f34,f36,f4,f5,f6,f9,hh1,hh6,hh8]
        ·rcases f17 with f17|f17|f17
         ·linarith only[f17,f34,hh8]
         ·rcases lt_or_ge (τ/2) (5) with hh10|hh10
          ·linarith only[f11,f17,hh10]
          ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
           ·linarith only[f11,f34,hh10,hh11]
           ·rcases lt_or_ge ρ (5) with hh13|hh13
            ·linarith only[bad,f0,f10,f14,f16,f18,f20,f26,f34,f4,f9,hh11,hh13]
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh14|hh14
             ·linarith only[bad,f0,f1,f10,f16,f18,f20,f26,f36,f37,f4,f5,f6,f9,hh1,hh14]
             ·linarith only[bad,f0,f1,f10,f16,f18,f20,f26,f36,f37,f4,f6,f9,hh1,hh13,hh14]
         ·linarith only[bad,f10,f13,f17,f18,f20,f25,f26,f34,f5,f9,hh8]
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh6|hh6
       ·linarith only[bad,f0,f1,f10,f13,f15,f18,f26,f34,f35,f37,f4,f6,f9,hh4,hh5,hh6]
       ·linarith only[bad,f0,f1,f10,f13,f15,f16,f18,f20,f26,f37,f4,f6,f9,hh6]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f26,f36,f4,f6,f9,hh1]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f26,f4,f5,f9]

private theorem rowFour68_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))-4405326:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f23 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f24 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f26 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))-4405326) := by clear * - bad64;omega
 rcases lt_or_ge ρ (1) with hh0|hh0
 ·linarith only[f0,f14,f21,f8,hh0]
 ·rcases f19 with f19|f19
  ·linarith only[bad,f0,f10,f13,f15,f19,f21,f5,f9,hh0]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f19,hh2]
   ·rcases lt_or_ge (τ/4) (1) with hh3|hh3
    ·linarith only[f11,f23,hh2,hh3]
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·linarith only[f13,f19,f21,f25,f6,hh4]
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh6|hh6
      ·rcases lt_or_ge ρ (3) with hh7|hh7
       ·linarith only[f0,f1,f14,f19,f21,f25,f26,hh4,hh6,hh7]
       ·rcases lt_or_ge (τ/4) (2) with hh8|hh8
        ·linarith only[f1,f19,f21,f23,f25,f26,hh4,hh6,hh7,hh8]
        ·rcases f17 with f17|f17|f17
         ·linarith only[f17,f23,hh8]
         ·rcases lt_or_ge (τ/2) (5) with hh10|hh10
          ·linarith only[f11,f17,hh10]
          ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
           ·linarith only[f11,f23,hh10,hh11]
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-8) with hh12|hh12
            ·rcases lt_or_ge (ρ) (6) with ht0|ht0
             ·linarith only[f14,f19,f21,f24,hh12,ht0]
             ·linarith only[bad,f10,f14,f16,f18,f21,f25,f4,f6,f9,hh4,ht0]
            ·linarith only[bad,f0,f1,f10,f16,f18,f21,f23,f24,f25,f4,f6,f9,hh11,hh12,hh4]
         ·linarith only[bad,f10,f13,f14,f17,f18,f21,f23,f4,f9,hh8]
      ·linarith only[bad,f0,f1,f10,f14,f15,f18,f21,f23,f26,f4,f6,f9,hh3,hh6]

private theorem rowFour68_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ H-a := by clear * - pos d;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f32 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294370*((8*a+20*ρ-8*τ))+1785736*(H)-140696*(a)-13449*(y)-1641698*(τ)+2052123*((excess65 4 τ))+26885*(i)+81486*(m)-977347*((a%2))+0) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases lt_or_ge (ρ/2) (0) with hh1|hh1
  ·rcases lt_or_ge a (3) with hh2|hh2
   ·linarith only[f0,f12,f14,f8,hh1,hh2]
   ·rcases lt_or_ge t (2) with hh3|hh3
    ·linarith only[f13,f18,f6,hh2,hh3]
    ·rcases f19 with f19|f19
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh5|hh5
      ·linarith only[bad,f0,f1,f10,f15,f19,f21,f33,f4,f6,f9,hh2,hh3,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (2) with hh6|hh6
       ·linarith only[f33,f35,hh3,hh5,hh6]
       ·rcases lt_or_ge t (4) with hh7|hh7
        ·linarith only[bad,f0,f1,f10,f13,f15,f18,f35,f4,f6,f8,f9,hh6,hh7]
        ·rcases lt_or_ge ρ (-2) with hh8|hh8
         ·rcases lt_or_ge a (9) with hh9|hh9
          ·linarith only[f0,f18,f21,f8,hh8,hh9]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh10|hh10
           ·linarith only[f18,f2,f21,hh10,hh9]
           ·rcases lt_or_ge (t/2) (3) with hh11|hh11
            ·linarith only[f13,f18,f34,f6,hh11,hh9]
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (4) with hh12|hh12
             ·linarith only[bad,f0,f1,f10,f15,f19,f2,f21,f34,f35,f4,f6,f9,hh10,hh11,hh12]
             ·linarith only[bad,f0,f1,f10,f13,f15,f18,f19,f21,f35,f4,f6,f9,hh12]
         ·linarith only[bad,f0,f10,f15,f18,f19,f21,f4,f6,f9,hh7,hh8]
     ·rcases lt_or_ge (a/2) (2) with hh5|hh5
      ·linarith only[bad,f0,f10,f12,f15,f19,f21,f3,f4,f6,f9,hh1,hh3,hh5]
      ·rcases lt_or_ge t (3) with hh6|hh6
       ·rcases f30 with f30|f30|f30
        ·linarith only[bad,f0,f10,f12,f15,f18,f3,f30,f4,f6,f9,hh1,hh5,hh6]
        ·linarith only[bad,f10,f13,f15,f19,f21,f3,f30,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f13,f15,f19,f3,f30,f6,f8,f9,hh5,hh6]
       ·rcases lt_or_ge (t/2) (2) with hh7|hh7
        ·linarith only[f34,hh6,hh7]
        ·rcases f30 with f30|f30|f30
         ·linarith only[bad,f0,f10,f12,f15,f18,f21,f3,f30,f4,f9,hh1,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f21,f30,f34,f4,f6,f9,hh7]
         ·linarith only[bad,f10,f13,f15,f19,f30,f34,f4,f6,f8,f9,hh7]
  ·rcases f19 with f19|f19
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·linarith only[bad,f10,f13,f14,f15,f19,f21,f5,f6,f9,hh3]
    ·linarith only[bad,f0,f10,f12,f13,f15,f18,f19,f5,f6,f9,hh1,hh3]
   ·rcases f30 with f30|f30|f30
    ·rcases lt_or_ge τ (1) with hh4|hh4
     ·linarith only[bad,f10,f13,f15,f18,f21,f30,f5,f9,hh4]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,hh4,hh5]
      ·rcases lt_or_ge (τ/4) (1) with hh6|hh6
       ·linarith only[f11,f32,hh5,hh6]
       ·rcases lt_or_ge (8*a+20*ρ-8*τ) (22) with hh7|hh7
        ·rcases lt_or_ge (a+y+ρ-2*τ) (-6) with hh8|hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-3) with hh9|hh9
          ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
           ·linarith only[f0,f1,f11,f18,f21,f33,f7,hh11,hh9]
           ·rcases lt_or_ge (τ/4) (2) with hh12|hh12
            ·linarith only[f11,f32,hh11,hh12]
            ·rcases f17 with f17|f17|f17
             ·linarith only[f17,f32,hh12]
             ·rcases lt_or_ge (τ/2) (5) with hh14|hh14
              ·linarith only[f11,f17,hh14]
              ·rcases lt_or_ge (τ/4) (3) with hh15|hh15
               ·linarith only[f11,f32,hh14,hh15]
               ·rcases lt_or_ge ρ (6) with hh16|hh16
                ·rcases lt_or_ge (2*a+5*ρ-2*τ) (4) with hh17|hh17
                 ·rcases lt_or_ge t (1) with hh18|hh18
                  ·rcases lt_or_ge τ (13) with hh20|hh20
                   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-9) with hh21|hh21
                    ·linarith only[f0,f1,f18,f21,f33,f7,hh20,hh21]
                    ·linarith only[f1,f13,f32,f33,f6,hh15,hh16,hh18,hh21]
                   ·linarith only[f0,f18,f30,f6,hh16,hh18,hh20]
                  ·rcases lt_or_ge (t/2) (1) with hh19|hh19
                   ·linarith only[f34,hh18,hh19]
                   ·rcases lt_or_ge H (1) with hh20|hh20
                    ·linarith only[f2,f30,f34,f6,hh17,hh19,hh20]
                    ·rcases lt_or_ge (τ/4) (4) with hh22|hh22
                     ·rcases lt_or_ge t (3) with hh23|hh23
                      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-3) with hh25|hh25
                       ·rcases lt_or_ge (a/2) (1) with hh26|hh26
                        ·linarith only[bad,f10,f16,f19,f21,f3,f32,f34,f4,f6,f9,hh15,hh19,hh26]
                        ·linarith only[bad,f0,f1,f10,f16,f18,f21,f3,f32,f34,f35,f6,f9,hh19,hh22,hh25,hh26]
                       ·linarith only[f0,f1,f19,f2,f32,f35,f6,hh15,hh17,hh20,hh23,hh25]
                      ·linarith only[bad,f10,f16,f19,f21,f30,f32,f4,f6,f9,hh15,hh23]
                     ·linarith only[bad,f0,f10,f16,f18,f21,f30,f32,f4,f9,hh16,hh22]
                 ·rcases lt_or_ge ((a + y + ρ - 2*τ + t)/4) (-3) with ht0|ht0
                  ·linarith only[bad,f10,f13,f16,f18,f32,f35,f4,f6,f9,hh15,hh17,ht0]
                  ·linarith only[bad,f10,f13,f16,f19,f30,f32,f35,f4,f6,f9,hh15,ht0]
                ·rcases lt_or_ge τ (14) with hh18|hh18
                 ·linarith only[bad,f0,f10,f13,f16,f19,f5,f7,f9,hh16,hh18]
                 ·rcases lt_or_ge (τ/4) (4) with hh19|hh19
                  ·linarith only[f32,hh18,hh19]
                  ·rcases lt_or_ge (ρ/2) (4) with hh21|hh21
                   ·rcases lt_or_ge ρ (7) with hh22|hh22
                    ·rcases lt_or_ge (t/2) (1) with hh23|hh23
                     ·linarith only[f0,f18,f30,f32,f34,f6,hh19,hh22,hh23]
                     ·linarith only[bad,f0,f10,f16,f19,f21,f30,f34,f4,f6,f9,hh16,hh23]
                    ·rcases lt_or_ge (τ/4) (5) with hh23|hh23
                     ·linarith only[bad,f0,f10,f13,f16,f19,f32,f5,f7,f9,hh22,hh23]
                     ·linarith only[bad,f0,f10,f12,f16,f18,f21,f30,f32,f4,f9,hh21,hh23]
                   ·linarith only[bad,f0,f10,f12,f13,f16,f18,f21,f30,f5,f9,hh21]
             ·linarith only[bad,f10,f13,f17,f18,f21,f30,f32,f5,f9,hh12]
          ·linarith only[f33,hh8,hh9]
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh9|hh9
          ·linarith only[f13,f18,f35,f6,f7,hh8,hh9]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh10|hh10
           ·linarith only[f0,f1,f19,f2,f21,f32,hh10,hh6,hh8]
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·linarith only[f0,f1,f13,f19,f32,f34,f35,f6,hh11,hh6,hh7,hh9]
            ·rcases lt_or_ge (ρ/2) (1) with hh12|hh12
             ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh13|hh13
              ·linarith only[f0,f1,f12,f18,f2,f30,f35,f6,hh10,hh12,hh13]
              ·rcases lt_or_ge (t/2) (2) with hh14|hh14
               ·linarith only[f0,f1,f13,f19,f32,f34,f35,f6,hh13,hh14,hh6,hh7]
               ·rcases lt_or_ge H (4) with hh15|hh15
                ·rcases lt_or_ge τ (5) with hh16|hh16
                 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh17|hh17
                  ·linarith only[f0,f1,f18,f30,f33,f34,f6,hh14,hh15,hh16,hh17]
                  ·rcases lt_or_ge ((a + y + ρ - 2*τ + t)/4) (1) with ht0|ht0
                   ·linarith only[f33,f34,f35,hh14,hh17,ht0]
                   ·linarith only[bad,f10,f15,f19,f30,f34,f35,f4,f6,f9,hh14,hh7,ht0]
                 ·linarith only[bad,f0,f1,f10,f16,f19,f30,f34,f35,f4,f6,f9,hh13,hh14,hh16]
                ·linarith only[bad,f10,f15,f16,f19,f2,f21,f4,f9,hh10,hh15]
             ·linarith only[bad,f0,f1,f10,f12,f16,f19,f34,f4,f6,f9,hh11,hh12,hh7,hh8]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (6) with hh8|hh8
         ·linarith only[f2,hh7,hh8]
         ·rcases lt_or_ge (t/2) (2) with hh9|hh9
          ·rcases lt_or_ge ρ (2) with hh10|hh10
           ·linarith only[f0,f13,f18,f2,f32,f34,f6,hh10,hh6,hh8,hh9]
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·linarith only[bad,f10,f13,f15,f16,f18,f2,f34,f5,f6,f9,hh11,hh8]
            ·rcases lt_or_ge (τ/4) (2) with ht0|ht0
             ·linarith only[bad,f10,f16,f19,f32,f34,f4,f6,f9,hh10,hh11,hh8,ht0]
             ·linarith only[bad,f10,f13,f16,f18,f32,f34,f4,f6,f9,hh8,hh9,ht0]
          ·linarith only[bad,f10,f15,f16,f18,f2,f30,f34,f4,f6,f9,hh8,hh9]
    ·linarith only[bad,f0,f10,f12,f13,f15,f19,f21,f30,f5,f9,hh1]
    ·linarith only[bad,f0,f10,f12,f13,f15,f19,f21,f30,f5,f9,hh1]
 ·rcases lt_or_ge (ρ/2) (0) with hh1|hh1
  ·linarith only[bad,f0,f10,f12,f14,f15,f18,f21,f4,f5,f9,hh1]
  ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh2|hh2
   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh3|hh3
    ·rcases lt_or_ge τ (2) with hh4|hh4
     ·linarith only[f0,f1,f14,f18,f33,f7,hh3,hh4]
     ·rcases f19 with f19|f19
      ·linarith only[f19,hh4]
      ·rcases lt_or_ge (τ/4) (1) with hh6|hh6
       ·linarith only[f32,hh4,hh6]
       ·rcases lt_or_ge (a+y+ρ-2*τ) (-6) with hh7|hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-3) with hh8|hh8
         ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
          ·linarith only[f0,f1,f11,f14,f18,f33,f7,hh10,hh8]
          ·rcases lt_or_ge (τ/4) (2) with hh11|hh11
           ·linarith only[f11,f32,hh10,hh11]
           ·rcases f17 with f17|f17|f17
            ·linarith only[f17,f32,hh11]
            ·rcases lt_or_ge (τ/2) (5) with hh13|hh13
             ·linarith only[f11,f17,hh13]
             ·rcases lt_or_ge (τ/4) (3) with hh14|hh14
              ·linarith only[f11,f32,hh13,hh14]
              ·rcases lt_or_ge (8*a+20*ρ-8*τ) (16) with hh15|hh15
               ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-9) with hh16|hh16
                ·rcases lt_or_ge τ (13) with hh17|hh17
                 ·linarith only[f0,f1,f14,f18,f33,f7,hh16,hh17]
                 ·rcases lt_or_ge (τ/2) (7) with hh18|hh18
                  ·linarith only[f11,hh17,hh18]
                  ·rcases lt_or_ge (τ/4) (4) with hh19|hh19
                   ·linarith only[f11,f32,hh18,hh19]
                   ·rcases lt_or_ge (ρ/2) (4) with hh20|hh20
                    ·rcases lt_or_ge (ρ/2) (3) with hh21|hh21
                     ·linarith only[bad,f0,f10,f12,f14,f16,f19,f21,f32,f4,f9,hh19,hh21]
                     ·rcases lt_or_ge ρ (7) with hh22|hh22
                      ·rcases lt_or_ge (t/2) (1) with hh23|hh23
                       ·linarith only[f0,f18,f21,f32,f34,f6,hh19,hh22,hh23]
                       ·linarith only[bad,f0,f10,f12,f14,f16,f19,f21,f34,f4,f6,f9,hh21,hh23]
                      ·rcases lt_or_ge (τ/4) (5) with hh23|hh23
                       ·linarith only[bad,f0,f10,f13,f16,f19,f32,f5,f7,f9,hh22,hh23]
                       ·linarith only[bad,f0,f10,f12,f16,f19,f21,f32,f4,f5,f9,hh20,hh23]
                    ·linarith only[bad,f0,f10,f12,f13,f14,f16,f19,f21,f5,f9,hh20]
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh17|hh17
                 ·linarith only[f13,f18,f33,f35,f6,f7,hh16,hh17]
                 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (4) with hh18|hh18
                  ·rcases lt_or_ge t (2) with hh19|hh19
                   ·linarith only[f0,f1,f13,f19,f2,f32,f35,f6,hh14,hh17,hh18,hh19]
                   ·rcases lt_or_ge H (1) with hh20|hh20
                    ·linarith only[f19,f2,f21,f6,hh18,hh19,hh20]
                    ·rcases lt_or_ge (a%2) (1) with hh21|hh21
                     ·linarith only[bad,f10,f14,f16,f19,f21,f32,f6,f9,hh14,hh19,hh21]
                     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-8) with hh22|hh22
                      ·rcases lt_or_ge τ (13) with hh23|hh23
                       ·rcases lt_or_ge (a/2) (1) with hh24|hh24
                        ·linarith only[bad,f10,f14,f16,f19,f3,f32,f4,f6,f9,hh14,hh19,hh24]
                        ·linarith only[bad,f0,f1,f10,f16,f18,f21,f3,f33,f9,hh21,hh22,hh23,hh24]
                       ·linarith only[bad,f0,f1,f10,f16,f19,f21,f33,f4,f9,hh16,hh20,hh23]
                      ·linarith only[bad,f0,f1,f10,f16,f19,f21,f32,f33,f4,f9,hh14,hh20,hh22]
                  ·linarith only[f2,hh15,hh18]
               ·rcases lt_or_ge ((a + y + ρ - 2*τ + t)/4) (-3) with ht0|ht0
                ·linarith only[bad,f10,f13,f16,f18,f32,f35,f4,f6,f9,hh14,hh15,ht0]
                ·linarith only[bad,f10,f13,f16,f19,f21,f32,f35,f4,f6,f9,hh14,ht0]
            ·linarith only[bad,f10,f13,f14,f17,f19,f21,f32,f5,f9,hh11]
         ·linarith only[f33,hh7,hh8]
        ·rcases lt_or_ge a (4) with hh8|hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh10|hh10
          ·rcases lt_or_ge t (2) with hh11|hh11
           ·rcases lt_or_ge (t/2) (1) with hh12|hh12
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh13|hh13
             ·linarith only[f13,f18,f35,f6,f7,hh13,hh7]
             ·linarith only[bad,f0,f1,f10,f13,f15,f19,f32,f34,f35,f5,f6,f9,hh12,hh13,hh6]
            ·linarith only[f34,hh11,hh12]
           ·rcases lt_or_ge a (1) with hh12|hh12
            ·linarith only[bad,f0,f1,f10,f14,f15,f19,f5,f6,f9,hh11,hh12,hh7]
            ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
             ·linarith only[f0,f1,f11,f14,f18,f35,hh10,hh11,hh12,hh13]
             ·linarith only[bad,f0,f1,f10,f11,f16,f19,f4,f6,f9,hh11,hh13,hh7,hh8]
          ·linarith only[bad,f0,f1,f10,f14,f15,f19,f32,f35,f4,f6,f9,hh10,hh6,hh8]
         ·rcases lt_or_ge (a/2) (2) with hh9|hh9
          ·linarith only[f3,f4,hh8,hh9]
          ·rcases f22 with f22|f22|f22
           ·linarith only[f22,hh4]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh11|hh11
            ·linarith only[f2,f22,hh11]
            ·rcases lt_or_ge (ρ/2) (1) with hh12|hh12
             ·rcases lt_or_ge t (4) with hh13|hh13
              ·rcases lt_or_ge (t/2) (2) with hh14|hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh15|hh15
                ·linarith only[f0,f1,f12,f18,f21,f34,f35,f6,hh12,hh14,hh15,hh8]
                ·linarith only[bad,f0,f1,f10,f13,f15,f19,f3,f32,f34,f35,f6,f9,hh14,hh15,hh6,hh9]
               ·linarith only[f34,hh13,hh14]
              ·rcases lt_or_ge (a%2) (1) with hh14|hh14
               ·linarith only[bad,f10,f15,f16,f19,f2,f21,f6,f9,hh11,hh13,hh14]
               ·rcases lt_or_ge t (5) with hh15|hh15
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh16|hh16
                 ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                  ·linarith only[f0,f1,f11,f18,f21,f3,f35,f6,hh13,hh14,hh16,hh17,hh9]
                  ·linarith only[bad,f10,f11,f16,f19,f21,f3,f4,f6,f9,hh13,hh17,hh9]
                 ·linarith only[f33,f35,hh15,hh16,hh3]
                ·linarith only[bad,f10,f15,f16,f19,f2,f21,f4,f6,f9,hh11,hh15]
             ·linarith only[bad,f0,f1,f10,f12,f13,f16,f19,f3,f9,hh12,hh7,hh8,hh9]
           ·linarith only[bad,f10,f15,f16,f19,f21,f22,f3,f9,hh8,hh9]
    ·linarith only[f33,hh2,hh3]
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·linarith only[bad,f0,f1,f10,f13,f14,f15,f21,f5,f6,f9,hh2,hh3]
    ·rcases f19 with f19|f19
     ·linarith only[bad,f0,f10,f12,f13,f15,f18,f19,f5,f6,f9,hh1,hh3]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[bad,f0,f10,f11,f12,f15,f19,f4,f5,f6,f9,hh1,hh3,hh5]
      ·rcases lt_or_ge (τ/4) (1) with ht0|ht0
       ·linarith only[f11,f32,hh5,ht0]
       ·linarith only[bad,f10,f13,f15,f19,f21,f32,f4,f9,hh2,ht0]

theorem cert0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 Check65 ⟨294370,1785736,-140696,-13449,-1641698,2052123,0⟩ corrected65 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=rowFour68_0 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFour68_1 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFour68_2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowFour68_3 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFour68_4 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem pay0 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid corrected65 3996640 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaLocal0Step63

section UnitBetaOutside63
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
theorem makeOutside (B:BetaExteriorOrders a H ρ τ y θ γ u)
 (pole:τ=0→ρ<0→BetaExteriorPoleClass a H ρ y)
 (reg:0<τ→0<a→betaD a ρ τ=0→a=H→Ge x (∂ V) 1→False)
 (hD:0≤betaD a ρ τ) (ho:τ=0→a%2=1→1≤betaD a ρ τ)
 (he:0<τ→betaD a ρ τ=0→a%2=1→ρ≤ -2)
 (contact:Contact64 x V a H ρ τ y)
 (D:Tape A T) (hl:l≤4→l=D.j)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (fl:l≤4→Floor60 l (zz a ρ τ y) (tt θ τ y) (D.fee x)):
 Site 4 l a H ρ τ y (tt θ τ y) (D.fee x) 0 0:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hh:=B.middle_nonnegative
 have hw:=B.wronskian_order
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have sy:=B.source_unit_at_denominator_root
 refine ⟨by decide,ha,ht,it,le_rfl,le_rfl,by omega,by omega,by omega,by omega,fun _=>hh,
  by omega,by omega,by omega,by omega,?_,?_,fl,by omega,?_,?_,by omega,fun _=>⟨⟨θ,γ,u,B⟩,pole⟩,by omega,by omega,?_,by omega,?_,?_⟩
 ·intro _
  refine ⟨hy,sy,hD,ho,ext_polar48 B,?_,?_,?_,?_⟩
  ·intro h e
   exact ⟨(ext_order42 B e h).1,fun odd=>⟨he h e odd,(ext_odd45 B e h odd).1⟩⟩
  ·intro hτ hd
   have y0:=sy (by omega)
   have hc:=B.middle_wronskian_contact
   have par:=B.leading_parity
   have pol:=ext_polar48 B
   unfold betaD at pol
   have e:=B.minimum_alternative
   clear * - e hτ hd y0 hw hc par pol ha hh
   rcases e with h|h|h<;>omega
  ·intro hτ ea er eh
   have y0:=sy (by omega)
   have c:=R (by omega) 0 (by omega) le_rfl (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   have p:=c.parity.1 (by unfold zz;omega)
   unfold zz at p
   omega
  ·intro hτ ea er eh
   have y0:=sy (by omega)
   have c:=R (by omega) 6 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=5 by omega] at c
   obtain ⟨p,_⟩:=square_order (c.tf.prod (c.zat (by decide))) c.base (by decide)
   omega
 ·intro _
  have par:=B.minimum_alternative
  have hc:=B.middle_wronskian_contact
  have hp:=B.plane_pole
  have hd:=B.determinant_order
  have pol:=ext_polar48 B
  unfold betaD at pol
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  ·intro tg de he
   have h0:=sy (by omega)
   clear * - tg de he h0 hw ha hc par hp hd pol
   rcases par with h|h|h <;>omega
  ·intro tg de ea he
   have h0:=sy (by omega)
   clear * - tg de ea he h0 hw ha hc par hp hd pol
   rcases par with h|h|h <;>omega
  ·intro de tg
   by_contra bad
   have pk:=pole tg (by omega)
   unfold BetaExteriorPoleClass at pk
   omega
  ·intro de eh ll lu big pa
   exact exclude62 B D R reg (by rw[←hl lu];omega) big pa de eh
  ·intro de eh ll lu big pa
   exact two62 B D R (by rw[←hl lu];omega) big pa de eh
  ·intro hl0 de big pos neg
   have e:=hl (by omega)
   have y0:=sy (by omega)
   have C:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   rw[D.f0 (by omega)]
   exact C.logarithm (D.a (by omega)) neg (Or.inl le_rfl)

 ·intro _ hτ ea er eh u
  have y0:=sy (by omega)
  have c:=R (by omega) 6 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at c
  -- If both derivatives vanish, differentiating the order-six contact
  -- forces the derivative of V to vanish at this place.
  have cap:D.j≤2:=(hl (by omega)).symm.le.trans u
  have hjl:=hl (by omega)
  interval_cases hj:D.j
  ·refine ⟨?_,by omega⟩
   rw[D.f0 hj]
   exact le_trans (by decide) (c.logA (D.a hj))
  ·refine ⟨?_,by omega⟩
   rw[D.f1 hj]
   exact le_trans (by decide) (c.logT (D.s hj) (by decide))
  ·have m:=c.markT (D.sz hj.ge) (by decide)
   exact False.elim (reg (by omega) (by omega) (by unfold betaD;omega) (by omega) m)
 ·intro _ hτ ea er u
  have y0:=sy (by omega)
  have c:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have e:D.j=0:=by have:=hl (by omega);omega
  rw[D.f0 e]
  apply le_trans _ (c.logA (D.a e))
  unfold zz
  omega
 ·intro _ lev hτ ea er eh
  have y0:=sy (by omega)
  have c:=R (by omega) 12 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -8 by unfold zz;omega,show tt θ τ y=8 by omega] at c
  have e:D.j=1:=by have:=hl (by omega);omega
  rw[D.f1 e]
  exact le_trans (by decide) (c.logT (D.s e) (by decide))
 ·intro _ lev hτ ea er eh
  have y0:=sy (by omega)
  have c:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -3 by unfold zz;omega,show tt θ τ y=3 by omega] at c
  have dj:D.j=0:=by have:=hl (by omega);omega
  rw[D.f0 dj]
  exact le_trans (by decide) (c.logA (D.a dj))
 ·intro le big
  rw[hl le]
  unfold betaD at hD
  exact (R (by omega)).law64 D contact ha hy.1 big (by omega) (by omega) hy.2
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaOutside63

section UnitBetaMake60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 3000000
theorem Hard.map {p q:Prop} (h:Hard l a u θ ρ p) (f:p→q):
 Hard l a u θ ρ q:=
 ⟨h.A,h.par,fun b c d e=>f (h.stand b c d e),h.fast,h.slow,
  fun b c d e=>f (h.tip b c d e),h.second,h.odd,fun b c d e=>f (h.plus b c d e),h.third,h.more,fun b c d e=>f (h.higher b c d e)⟩
private theorem dmid (B:BetaNodeOrders 2 a H ρ τ y θ γ u)
  (ht:τ=4) (hD:8*a+20*ρ-8*τ=4) (odd:a%2=1):1≤ H:=by
 have ha:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have hm:=B.third_term_alternative
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 have hi:=B.middle_high (by decide)
 have neg:ρ≤-1:=by
  by_contra! h
  have low:0≤ρ:=by omega
  have hi:ρ≤1:=by omega
  interval_cases ρ<;>omega
 rcases hm with h|h|h<;>omega
private theorem dsmall (B:BetaNodeOrders 2 a H ρ τ y θ γ u)
 (ht:τ=2∨τ=4) (hr:ρ=0) (hd:8*a+20*ρ-8*τ=8):H≠0:=by
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have hm:=B.third_term_alternative
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 rcases hm with h|h|h<;>omega
theorem makeNode (B:BetaNodeOrders k a H ρ τ y θ γ u) (hk:k≤3)
 (hL:0≤betaNodeL k a ρ τ) (h0:k=0→1≤betaNodeL k a ρ τ)
 (h3:k=3→6≤betaNodeL k a ρ τ) (s3:k=3→a=1) (hi3:k=3→2≤ H)
 (one:k=1→betaD a ρ τ= -8→a+1≤H)
 (contact:Contact64 x V a H ρ τ y)
 (D:Tape A T) (hl:l≤4→l=D.j)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (fl:l≤4→Floor60 l (zz a ρ τ y) (tt θ τ y) (D.fee x))
 (inn:0≤ i) (mnn:0≤ m)
 (g1:k=1→2≤a→1≤H→4≤τ→1≤ i)
 (g2:k=2→1≤a→1≤H→8≤τ→1≤ i)
 (g4:k=1→2≤a→1≤H→4≤τ→Ge x (∂ V) 1→1≤ m)
 (prim:k=2→2≤a→1≤H→Ge x (∂ V) 1→False):
 Site k l a H ρ τ y (tt θ τ y) (D.fee x) i m:=by
 have ht:=B.numerator_order
 have ha:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have hy (p:0<τ):y=1:=B.source_order.trans (ite_eq_left p)
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have pol:=node_polar48 B
 refine ⟨by omega,ha,ht,it,inn,mnn,g1,g2,fun _=>B.source_order,fun _=>B.middle_lower,
  B.middle_high,?_,?_,?_,?_,by omega,by omega,fl,?_,by omega,by omega,?_,by omega,?_,?_,by omega,fun _=>⟨θ,γ,u,B⟩,by omega,?_⟩
 ·intro h
  subst k
  have n:=h0 rfl
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol n
  exact ⟨by omega,by omega⟩
 ·intro h
  subst k
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol hL
  refine ⟨by omega,by omega,fun e=>⟨(k1_limit42 B e).1,one rfl e⟩,first_contact49 B,?_⟩
  intro hτ hα he bad
  have y1:=hy (by omega)
  have c:=R (by omega) 0
  have unit:=c (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have f:=unit.parity.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  subst k
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol hL
  refine ⟨by omega,by omega,fun e=>⟨fun pos=>(k2_order42 B e pos).1,fun z=>zero_two47 B e (by omega)⟩,
   dmid B,dsmall B,?_⟩
  intro he hτ hα
  have y1:=hy (by omega)
  have lo:=(k2_order42 B he (by omega)).1
  have unit:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have f:=unit.parity.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  have n:=h3 h
  rw[h] at n
  norm_num[betaNodeL,betaNodeIndicator,betaD] at n
  have p:=hi3 h
  exact ⟨by omega,s3 h,by omega⟩
 ·intro eq eτ ea er eh da le
  have y1:=hy (by omega)
  have u:=R (by omega) 3 (by unfold tt;omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at u
  exact g4 eq (by omega) (by omega) (by omega) (u.near0 D ((hl le) ▸ da))
 ·intro le big shape
  have mid:a+1≤H:=by
   rcases shape with ⟨e,b⟩|⟨e,b⟩
   ·exact one e b
   rw[e] at B
   exact (k2_order42 B b (by omega)).1
  have y1:=hy (by omega)
  have p:0< tt θ τ y:=by omega
  have w:=(R (by omega)).hard D y1 (by omega) ha p (shape.imp And.right And.right)
  rw[hl le]
  apply w.map
  intro hz
  by_cases sm:a≤1
  ·exact Or.inl sm
  rcases shape with ⟨e,_⟩|⟨e,_⟩
  ·exact Or.inr ⟨e,g4 e (by omega) (by omega) (by omega) hz⟩
  exact False.elim (prim e (by omega) (by omega) hz)

 ·intro _ eτ ea er eh le
  have y1:=hy (by omega)
  have u:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=2 by omega] at u
  have lab:=hl (by omega)
  have zero:D.j=0:=by
   by_contra nz
   have d:=u.par (D.az (by omega)) (by decide)
   exact (by decide : ¬ ((2:ℤ)+(-4))%4=0) d
  rw[D.f0 zero]
  have pay:=u.logA (D.a zero)
  exact ⟨by omega,le_trans (by decide) pay⟩
 ·intro _ eτ ea er eh
  have y1:=hy (by omega)
  have u:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have d:=u.parity.1 (by unfold zz;omega)
  unfold zz at d
  omega

 ·intro le big
  rw[hl le]
  have hb:=B.middle_lower
  have y1:=hy (by omega)
  have cost:-12≤8*a+20*ρ-8*τ:=by
   interval_cases k <;>
    norm_num[betaNodeL,betaNodeIndicator,betaD] at hL h0 h3 <;>omega
  exact (R (by omega)).law64 D contact ha (by omega) big (by omega) cost (by omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaMake60

section UnitBetaTwo60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open B6401ContactKerD B6401KerDOrders B6407Prefix B6407ExteriorHasse
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
private theorem topzero (f:K[X][X]) (x y:K)
 (shift:∀ j:ℕ,j<3→((shiftBi x y f).coeff j).coeff 0=0)
 (bound:(f.map (evalRingHom x)).natDegree≤2):
 f.map (evalRingHom x)=0:=by
 apply (taylorEquiv y).injective
 rw[map_zero]
 change taylor y (f.map (evalRingHom x))=0
 apply Polynomial.ext_iff.mpr
 intro j
 rw[coeff_zero]
 by_cases b:j<3
 ·rw[←shifted_fibre,residue,coeff_map]
  exact (coeff_zero_eq_eval_zero _).symm.trans (shift j b)
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_taylor]
 omega
private theorem double (f:K[X]) (x:K) (h:2≤f.rootMultiplicity x):
 f.derivative.eval x=0:=by
 by_cases n:f.derivative=0
 ·rw[n,eval_zero]
 exact (rootMultiplicity_pos n).mp (by
  have t:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x n
  omega)
theorem k2top (i:I) (two:D.k i=2)
 (prim:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (ha:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
 (hb:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
 (u:(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):False:=by
 let x:=BinaryIRSProfile.domain i
 have raw:=D.local_biMult_f0_f1 i
 have az:(D.gj 2).eval x=0:=by
  exact (rootMultiplicity_pos D.g2_ne_zero).mp (by unfold x;omega)
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (gj_derivative D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.f0_coeff_odd 2).trans (gj_derivative D 2).symm
 rcases prim with c|c
 ·apply c
  apply topzero _ x (D.y i) (fun j b=>raw.1 0 j (by rw[two];omega))
  have hi:(D.f0.map (evalRingHom x)).natDegree≤5:=natDegree_map_le.trans D.f0_natDegree_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  by_cases b:5<n
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  interval_cases n
  ·rw[coeff_map,a3];exact double _ _ hb
  ·exact u
  ·rw[coeff_map,a5];exact double _ _ ha
 ·apply c
  apply topzero _ x (D.y i) (fun j b=>raw.2 0 j (by rw[two];omega))
  have hi:(D.f1.map (evalRingHom x)).natDegree≤4:=natDegree_map_le.trans D.f1_natDegree_eq.le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  by_cases b:4<n
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  interval_cases n
  ·rw[coeff_map,D.f1_coeff_odd 3 (by decide),map_zero]
  ·rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2];exact az
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaTwo60
