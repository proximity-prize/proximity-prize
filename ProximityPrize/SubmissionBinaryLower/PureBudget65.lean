import ProximityPrize.SubmissionBinaryLower.PureInfinity65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Square6430
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative B6407ScaledShearPullback
open B6407NativePlace B6407TerminalResultant B6407NativeLabelAssembly B6402HardFactor
open B6407GateOrdinary B6407P0Profile
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
def pureSquareBounds64 (t n m v z exc:ℤ):Prop:=
 ∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂≤252000→0≤f₁→(241132≤f₁∨e₂-z≤f₁)→
 2674*z+1904*(n+m+e₂)+302*v≤570795401+10*f₁ ∧
 4031451*262144+10000000+835424*z≤4000000*t+7059217*n+3484978*m-3930097*v+5270*f₁-87048*e₂
def PureBetaObjective64 (D:KerD45Data):Prop:=
  pureSquareBounds64 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card
private theorem pure_resultant {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (data:NativePureSquareData s p q r):
  10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)≤8*((D.W_F:ℤ)-5242874)-2097176:=by
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
 have mn:Ndom≠0:=fun z=> by have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.g2_ne_zero
 have rr:=nz _ D.ResY_ne_zero
 have lam:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have e:=congrArg spatialDegree data.resultant_eq
 rw[spatialDegree_mul (mul_ne_zero rr a) lam,spatialDegree_mul rr a,
  spatialDegree_mul (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.rootK_ne),
  spatialDegree_pow (nz _ mn),spatialDegree_pow data.rootK_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,natDegree_C,locator_degree] at e
 have lo:=D.hWF_lo
 have hi:=D.natDegree_ResY_le_col1
 change 5242875≤ D.W_F+1 at lo
 change D.ResY.natDegree≤8*D.W_F-20971500+4+(D.gj 2).natDegree at hi
 clear * - e hi lo;omega
private theorem pure_arithmetic (k a t n m v z exc:ℤ) (ht:0≤t) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (resultant:10*k-2*a≤8*t-2097176) (lower:exc-n≤k)
  (finite:3*a≤10*k+9*(n+m)+4*n-27*v) (den:z≤ k+2*n)
  (short:1000*t+1310*(2*n+m)≤312578000+1197*v)
  (degree:a≤52000→190000≤t→t≤267000→ -45000≤k→k≤12000→1048576≤3*t+4*a-5*k):
  pureSquareBounds64 t n m v z exc:=by
 intro e₂ f₁ sz nn eq high nf cash
 constructor
 · linarith only [resultant,finite,den,lower,short,eq,hn,hm,hv,nf,sz,nn]
 by_contra! bad
 have hi:a≤52000:=by linarith
 have lo:190000≤t:=by linarith
 have th:t≤267000:=by linarith
 have kl: -45000≤k:=by linarith
 have kh:k≤12000:=by linarith
 have h:=degree hi lo th kl kh
 linarith

theorem pure_objective65 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (low:LowRepresentative d)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (s:KerD45Syzygy d.D) (p0:s.P0=0) (bn:d.D.gj 1≠0)
  (flat:rationalDerivative (nativeBetaCoefficient d.D)=0) (cross:ShortCross64 d.D):
  PureBetaObjective64 d.D:=by
 obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  low_representative_pure_square_rows d low geom s p0 bn flat cross
 have lower:=data.root_degree_lower6430 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 have zle:=data.odd_degree_budget6434 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at finite
 unfold Square6430.PureBetaObjective64
 have hlow:=d.D.hWF_lo
 norm_num[wY] at hlow
 have counts:=same_counts d (d.orders ▸ low.orderCap)
 refine pure_arithmetic _ _ _ _ _ _ _ _ (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (pure_resultant data) lower finite zle ?_
  (PureInfinity65.bound data bn qn p2 r2 _ _ _ rfl rfl rfl)
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2]
 have h:=geom.short39
 clear * - h
 omega
end ProximityPrize.SubmissionBinaryLower.Square6430
