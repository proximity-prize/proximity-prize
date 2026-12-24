import ProximityPrize.SubmissionBinaryLower.BetaGrid60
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
def Ready (x:L) (A T V W J:G) (a ρ τ y θ:ℤ):Prop:=
 ∀ b:ℤ,0< tt θ τ y→0≤ b→2*b-1≤3*a→2*b-1≤4*a+3*y+4*ρ→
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
  apply h b tp<;>first | omega | (dsimp only[b,zz];omega)
 apply c.hard
 all_goals unfold betaD at eq;unfold tt at tp;dsimp only[b,zz,tt];omega
theorem Ready.exterior63 (h:Ready x A T V W J a ρ τ y θ)
 (D₁:Tape A T) (hy:y=0) (ht:4≤τ) (ha:0≤a) (tp:0< tt θ τ y)
 (eq:betaD a ρ τ=0):
 Hard D₁.j a (zz a ρ τ y) (tt θ τ y) (D₁.fee x) (Ge x (∂ V) 1):=by
 let b:=min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (θ-max 0 (-zz a ρ τ y)))
 have c:Test x A T V W J (zz a ρ τ y) (tt θ τ y) b:=by
  unfold betaD at eq
  unfold tt at tp
  apply h b tp<;>first | omega | (dsimp only[b,zz];omega)
 apply c.hard
 all_goals unfold betaD at eq;unfold tt at tp;dsimp only[b,zz,tt];omega
