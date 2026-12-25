import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaRaw60
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
set_option linter.all false


set_option Elab.async false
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
