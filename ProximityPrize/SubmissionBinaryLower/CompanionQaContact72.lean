import ProximityPrize.SubmissionBinaryLower.CpSite60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom

private theorem qa_parity72 {x:L} {a b c p q r M W:G} {θ k:ℤ}
    (ha:At x a 0) (hb:At x b 0) (hc:Ge x c 0) (hq:At x q θ)
    (hm:At x M 0) (hk:At x W k)
    (relation:r^2*a=p^2*b+q^2*c) (det:M^2*W=p^2+q*r)
    (pole:Ge x (∂ (b*(p/q))) 0) (even:θ%2=0):
    k%4=0 ∨ 2*θ≤k:=by
 have lower (j:ℤ) (hp:Ge x p j) (jl:j≤θ):Ge x r j:=by
  have p2:Ge x (p^2*b) (j+j+0):=by simpa only[pow_two] using (hp.prod hp).prod hb.ge
  have q2:Ge x (q^2*c) (j+j+0):=by simpa only[pow_two] using ((hq.lo jl).prod (hq.lo jl)).prod hc
  have w:=p2.add q2
  rw[←relation] at w
  exact Ge.raise 2 (w.left ha) (by intro i h;omega)
 have hd:= (hm.power 2).prod hk
 rw[det] at hd
 by_cases high:Ge x p θ
 ·right
  have p2:Ge x (p^2) (θ+θ):=by simpa only[pow_two] using high.prod high
  have d:=hd.up (p2.add (hq.ge.prod (lower θ high le_rfl)))
  omega
 have pn:p≠0:=fun h=>high (Or.inl h)
 have hp:At x p (ord x p):=⟨pn,rfl⟩
 have low:ord x p<θ:=lt_of_not_ge (fun h=>high (Or.inr h))
 have exactK:=(hp.power 2).plus (hq.ge.prod (lower _ hp.ge low.le)) (by omega)
 have eq:=hd.2.symm.trans exactK.2
 have par:=(hb.prod (hp.quot hq)).even (pole.weak (by omega))
 left;omega

private theorem qa_relation72 (a b c p q r y:K[X])
    (p2:p^2=(a*c).derivative) (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative):
    (r+q*y^2)^2*a=(p+q*y)^2*b+q^2*(c+b*y^2+a*y^4):=by
 have rel:r^2*a=p^2*b+q^2*c:=by
  rw[p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination -(a.derivative*b*c)*CharTwo.two_eq_zero (R:=K[X])
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,add_mul,rel]
 linear_combination -(b*q^2*y^2)*CharTwo.two_eq_zero (R:=K[X])

private theorem nzQa (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

theorem qa_contact72 {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
    (r2:r^2=(D.gj 1*D.gj 0).derivative) (cap:∀ i,D.k i≤3)
    (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) (zero:A.P=0)
    (me:ord x (ext (planeMap Ndom))=0)
    (an:ord x (ext (planeMap (D.gj 2)))=0) (be:ord x (ext (planeMap (D.gj 1)))=0)
    (qe:ord x (ext (planeMap q))%2=0):
    ord x (ext (nativeDeterminantValue p q r))%4=0 ∨
     2*ord x (ext (planeMap q))≤ord x (ext (nativeDeterminantValue p q r)):=by
 obtain ⟨y,e,m,site,ey,_,_,_,_,_,_,_,_,_,bd,_⟩:=
  native_alpha_shifted_plane_geometry_credit s p0 bn p q r qn p2 q2 r2 cap primitive x
 have iz:e-squarePolarAllowance D x=0:=by clear * - me ey site;omega
 let b:=ext (planeMap (D.gj 1))
 let V:=ext (planeValue s+planeMap (C y))
 let P:=ext (planeMap (p+q*C y))
 let Q:=ext (planeMap q)
 have eq:rationalOdd (b*V)=rationalOdd (b*(P/Q)):=by
  have u:=(A.shifted_odd_plane_equations qn y).2.1
  rw[zero,mul_zero,add_zero] at u
  simpa only [b,V,P,Q,map_mul,map_div₀,←rationalOdd_extend] using congrArg ext u
 have reg:Ge x (∂ (b*(P/Q))) 0:=by
  change Ge x ((rationalOdd (b*(P/Q)))^2) 0
  rw[←eq]
  change ∂ (b*V)=0∨2*(e-squarePolarAllowance D x)≤ord x (∂ (b*V)) at bd
  rw[iz,mul_zero] at bd
  exact bd
 let c:=D.gj 0+D.gj 1*(C y)^2+D.gj 2*(C y)^4
 have rel:=(congrArg (fun u:K[X]=>ext (planeMap u))
  (qa_relation72 _ _ _ p q r (C y) p2 q2 r2))
 have m0:Ndom≠0:=by intro z;have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have extNe (u:K[X]) (un:u≠0):ext (planeMap u)≠0:=(_root_.map_ne_zero ext).mpr (nzQa u un)
 have cl:Ge x (ext (planeMap c)) 0:=Or.inr (by rw[extended_polynomial_order];positivity)
 have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 exact qa_parity72 ⟨extNe _ D.g2_ne_zero,an⟩ ⟨extNe _ bn,be⟩ cl ⟨extNe _ qn,rfl⟩
  ⟨extNe _ m0,me⟩ ⟨kn,rfl⟩ (by simpa only[c,map_mul,map_pow,map_add] using rel)
  (native_terminal_shifted_determinant p q r (C y)) reg qe

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
