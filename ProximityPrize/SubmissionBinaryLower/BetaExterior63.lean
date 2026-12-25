import ProximityPrize.SubmissionBinaryLower.BetaPoint60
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
