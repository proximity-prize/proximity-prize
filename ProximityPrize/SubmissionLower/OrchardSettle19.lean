import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.MidRoles18
import ProximityPrize.SubmissionLower.RadialFinal19
import ProximityPrize.SubmissionLower.Multiplicity19
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Koala73.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}{fee:ℚ}
/-- The denominator and numerator of the driver itself supply a jump
of length one in a chart with the full allowance. -/
theorem Offer.driver(hs:Speeds B l s v)
  (hn:500*(s/2+1)≤ s*δ)(hw:500*((v+1)/2+3)≤v*δ):
  Offer B G T j₀ l s v δ d fee:=by
 intro T' hT hh R hdata hreg Q hQ hbase hroom
 have h₁:up Q (sep R)∈level B l Q δ:=
  level_of_cap hs hdata.sep_bounds.1 hdata.sep_bounds.2
   (by rw[Nat.mul_comm δ];omega) (by rw[Nat.mul_comm δ];omega)
 have h₂:up Q (num d R)∈level B l Q δ:=
  level_of_cap hs (hdata.num_bounds d).1 (hdata.num_bounds d).2
   (by rwa[Nat.mul_comm δ]) (by rwa[Nat.mul_comm δ])
 refine⟨1,1,⟨⟨by decide,le_rfl,up Q (sep R),by simpa using h₁,hroom.nonzero,
  fun _=>up Q (num d R),fun _ _=>by simpa using h₂,?_⟩⟩⟩
 simpa using hroom.graph
/-- A graph can be priced from any regular separating law. -/
def Separate(k:Type)[Field k][Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(n w:ℕ):Prop:=
 ∃R:Poly E,Law R 3 n w∧R∈G∧pderiv 3 R∉G∧ShortEq k R
def Options(k:Type)[Field k][Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)(d:Derivation ℤ E E)
  (n w r:ℕ):Prop:=
 (∀(B:Box J)(l s v δ:ℕ)(fee:ℚ),Speeds B l s v →
  500*n≤r*s*δ→500*w≤r*v*δ→Offer B G T j₀ l s v δ d fee) ∨
 Separate k G n (w+1)
structure Harvest(k:Type) [Field k] [Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)(d:Derivation ℤ E E):Prop where
 one:Options k G T j₀ d 97 50 1
 two:Options k G T j₀ d 141 74 2
 three:Options k G T j₀ d 184 94 3
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
variable{B':Box J}{G:Ideal (Poly E)}{a' b' l' s' v' f f':ℕ}
theorem smaller(h:B'.S=B.S)(ht:B'.T=B.T)(ha:a'≤a)(hb:b'≤w):
  B'.size G a' b'≤B.size G a w:=by
 apply Submodule.finrank_mono
 intro x hx
 obtain⟨g,hg,rfl⟩:=B'.mem_view.mp hx
 rw[B'.mem_frame,h,ht] at hg
 exact B.mem_view.mpr ⟨_,B.mem_frame.mpr ⟨hg.1.mono ha,hg.2.mono hb⟩,rfl⟩
/-- Compare two charts by sampling their Hilbert functions at different
integer multiples of n. -/
theorem compare(hd:dim G=2)(h:B'.S=B.S)(ht:B'.T=B.T)
  (ha:B'.a*m≤B.a*n)(hb:B'.b*m≤B.b*n)(hm:0< m)(hn:0<n):
  coeff (B'.chart E) G 2*(m:ℚ)^2≤coeff (B.chart E) G 2*(n:ℚ)^2:=by
 let P:=affineHilbertPolynomial ((B'.chart E).pull G)
 let W:=affineHilbertPolynomial ((B.chart E).pull G)
 have hP:P.natDegree≤2:=((B'.chart E).dimension _).trans_le hd.le
 have hW:W.natDegree≤2:=((B.chart E).dimension _).trans_le hd.le
 let C:=Polynomial.monomial 2 (P.coeff 2*(m:ℚ)^2)
 have hC:C.natDegree≤2:=Polynomial.natDegree_monomial_le _
 suffices C.coeff 2≤W.coeff 2*(n:ℚ)^2 by
  change P.coeff 2*(m:ℚ)^2≤W.coeff 2*(n:ℚ)^2
  simpa[C,Polynomial.coeff_monomial] using this
 apply coeff_quad_le hC (b:=W.coeff 1*n-P.coeff 1*m) (c:=W.coeff 0-P.coeff 0)
 obtain⟨c,hc⟩:=eventually_atTop.mp (B'.size_eventual G)
 obtain⟨e,he⟩:=eventually_atTop.mp (B.size_eventual G)
 filter_upwards [eventually_ge_atTop c,eventually_ge_atTop e] with j hj hk
 have hv:P.eval ((m*j:ℕ):ℚ)≤W.eval ((n*j:ℕ):ℚ):=by
  rw[hc _ (hj.trans (Nat.le_mul_of_pos_left _ hm)),
   he _ (hk.trans (Nat.le_mul_of_pos_left _ hn))]
  exact Nat.cast_le.mpr (smaller h ht
   (by rw[←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ ha)
   (by rw[←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ hb))
 rw[eval_quad hP,eval_quad hW,Nat.cast_mul,Nat.cast_mul] at hv
 unfold C
 rw[Polynomial.eval_monomial]
 linarith only[hv]
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
variable{B':Box J}{G:Ideal (Poly E)}{a' b' l' s' v' f f':ℕ}
theorem ratio{x y:ℚ}(hx:0≤x)
  (hc:y*((l*a:ℕ):ℚ)^2≤x*((l'*a':ℕ):ℚ)^2)
  (hf:f'*a'^2≤f*a^2)(ha:0<a)(hl:0<l)(hl':0<l'):
  (f':ℚ)/(l':ℚ)^2*y≤(f:ℚ)/(l:ℚ)^2*x:=by
 have he:(f':ℚ)*(a':ℚ)^2≤(f:ℚ)*(a:ℚ)^2:=by exact_mod_cast hf
 push_cast at hc
 have h₁:=mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) f')
 have h₂:=mul_le_mul_of_nonneg_right he (show 0≤x*(l':ℚ)^2 by positivity)
 field_simp
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<(a:ℚ)^2 by positivity)
 linarith only[h₁,h₂]
/-- A smaller chart can be run independently, with no requirement of
heaviness in either direction of the chart change. -/
theorem scale(hd:dim G=2)(hs:Speeds B l s v)(hs':Speeds B' l' s' v')
  (ha:B'.a=l'*s')(hb:B'.b=l'*v')
  (hf:f'*s'^2≤f*s^2∧f'*v'^2≤f*v^2):
  (f':ℚ)/(l':ℚ)^2*coeff (B'.chart E) G 2≤(f:ℚ)/(l:ℚ)^2*coeff (B.chart E) G 2:=by
 have hS:=hs'.first.trans hs.first.symm
 have hT:=hs'.second.trans hs.second.symm
 rcases le_total (v'*s) (v*s') with h|h
 · refine ratio (coeff_nonneg hd.le) (compare hd hS hT ?_ ?_
    (Nat.mul_pos hs.pos hs.ordinary) (Nat.mul_pos hs'.pos hs'.ordinary))
    hf.1 hs.ordinary hs.pos hs'.pos
   · rw[ha,mul_comm]
     exact Nat.mul_le_mul_right _ hs.horizontal
   rw[hb]
   calc
    _=(l*l')*(v'*s):=by ring
    _≤(l*l')*(v*s'):=Nat.mul_le_mul_left _ h
    _=l*v*(l'*s'):=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
 refine ratio (coeff_nonneg hd.le) (compare hd hS hT ?_ ?_
  (Nat.mul_pos hs.pos hs.index) (Nat.mul_pos hs'.pos hs'.index))
  hf.2 hs.index hs.pos hs'.pos
 · rw[ha]
   calc
    _=(l*l')*(v*s'):=by ring
    _≤(l*l')*(v'*s):=Nat.mul_le_mul_left _ h
    _=l*s*(l'*v'):=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.horizontal
 rw[hb,mul_comm]
 exact Nat.mul_le_mul_right _ hs.vertical
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Koala73.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]{p:MidRate}{f:ℕ}
/-- The fee is measured on the whole surface with the original sample. -/
def Bound(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l f:ℕ):Prop:=
 Cap (load G T j₀ (fun _=>1)) 2 (((f:ℚ)/(l:ℚ)^2)*coeff (B.chart E) G 2)
def PayWith(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l s v f δ:ℕ)(d:Derivation ℤ E E)(p:MidRate):Prop:=
 Offer B G T j₀ l s v δ d ((p.c+1:ℚ)/l)→Bound B G T j₀ l f
structure Admissible(B:Box J) (l s v:ℕ):Prop where
 speeds:Speeds B l s v
 small:l≤22000
 multiple:3∣l
 ordered:v≤ s
 first:188≤ s
 second:v=76∨v=84∨84≤v
 last:s≤630
def Affordable(f δ:ℕ):Prop:=
 118093*18002≤f∧75521*76061*(64013+380*δ)+250000*21000000≤250000*f
def Fits(n w s v:ℕ):Prop:=
 n≤316∧w≤145∧2*(n-1)≤ s∧2*(w-3)+1≤v
/-- Geometric input for switching charts.  Each use of 'law' reconstructs
the graph and the curve bound on the full sample in the new chart. -/
structure Rules(k:Type) [Field k] [Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (d:Derivation ℤ E E)(p:MidRate):Prop where
 dimension:dim G=2
 law:∀{B l s v f δ n w},Admissible B l s v→ Affordable f δ →
  Separate k G n w→Fits n w s v→ PayWith B G T j₀ l s v f δ d p
/-- The chart at a fallback speed is exactly 120 times that speed in
each direction. -/
theorem exact_box(hs:188≤ s)(hu:s≤630)(hv:v=76∨v=84∨84≤v)
  (ht:v≤ s):
  ∃B:Box J,Admissible B 120 s v∧B.a=120*s∧B.b=120*v:=by
 let B:=scalarBox (120*s) (20*v) (by omega) (by omega)
 refine⟨B,⟨⟨?_,?_,by decide,by omega,by omega,le_rfl,?_⟩,by decide,by decide,ht,hs,hv,hu⟩,rfl,?_⟩
 · funext i
   fin_cases i<;>rfl
 · funext i
   fin_cases i<;>rfl
 · change 120*v≤6*(20*v)
   omega
 change 6*(20*v)=120*v
 omega
theorem Bound.scale{B':Box J}{s' v' l' f':ℕ}
  (h:Bound B' G T j₀ l' f')(hd:dim G=2)(hs:Speeds B l s v)
  (hs':Speeds B' l' s' v')(ha:B'.a=l'*s')(hb:B'.b=l'*v')
  (hf:f'*s'^2≤f*s^2∧f'*v'^2≤f*v^2):Bound B G T j₀ l f:=
 cap_mono h (fun _=>le_rfl) (Cluster.scale hd hs hs' ha hb hf)
end Aster71.Pole.Cluster
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
section UnitQuinticCut
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Aster71.Trace
/-- The full graph fee before removing the exceptional curves. -/
def na9y(δ:ℕ):ℚ:=
 75521*76061*(64013+380*(δ:ℚ))/250000
/-- Leave two curve units for the initial restriction to regular points. -/
def reserve19(g:ℕ):ℚ:=(g:ℚ)-2*118093
theorem nbL8{δ₁ g:ℕ}(h₁:118093*18002≤g)
  (h₂:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  {r:MidRate}{l:ℕ}(hc:r.c+1≤118093):
  ((r.c+1:ℚ)/l)*(18000/l)≤reserve19 g/(l:ℚ)^2 ∧
  na9y δ₁/(l:ℚ)^2+((r.c+1:ℚ)/l)*(161/l)≤reserve19 g/(l:ℚ)^2 ∧
  reserve19 g/(l:ℚ)^2+((r.c+1:ℚ)/l)*(2/l)≤(g:ℚ)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤118093:=by exact_mod_cast hc
 have hu:(118093:ℚ)*18002≤g:=by exact_mod_cast h₁
 have hv:(75521:ℚ)*76061*(64013+380*(δ₁:ℚ))+250000*21000000≤250000*g:=
  by exact_mod_cast h₂
 unfold na9y reserve19
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 all_goals linarith only[hh,hu,hv]
end Aster71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
/-- Persistence on a curve forced by a cut on the derivative graph. -/
def nb6o(δ₁:ℕ)(B₀:Box Coord)(j₀:K→ Coord→E)(l s v₀:ℕ)
  (d:Derivation ℤ E E)(b:f.MidBasis)(ι:K →+* E)(u:E)(n:ℕ)(r:MidRate):Prop:=
 ∀(R:Pole.Driver E) (G:Ideal (MvPolynomial Coord E)) (T:Finset K),
  Pole.Data R (s/2) ((v₀+1)/2) →
  G.IsPrime→dim G=2→ Pole.sep R∉G →
  (∀Q,Q.IsPrime→ Pole.base Q=G →
   Pole.Room B₀ l Q (Pole.sep R) (Pole.num d R) (Pole.last R)→ ∃q r,Nonempty (Pole.Cluster.Jump B₀ l Q q r δ₁)) →
  (∀z∈T,j₀ z∈zeroLocus E G) →
  (∀z∈T,eval (j₀ z) (Pole.sep R)≠0) →
  (∀z∈T,(Pole.mover d R).Regular d (j₀ z)) →
  JetData f ι u d j₀ T 3 n →
  (Pole.mover d R).mid_check d b ι u n r.x∉G →
  ¬ Cap (load G T j₀ (fun _=>1)) 2 (((Trace.na9y δ₁)/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
  ∃D,G≤D∧Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500 ∧
   Still ((Pole.mover d R).differential d) D (540*(r.x-18875))
    ((Pole.mover d R).mid_check d b ι u n r.x)
end Aster71
end
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {D A F:Poly E}{R:Driver E}{P Q:Ideal (Ext E)}{g:Ext E}
 {x:J→E}{s v e l i t n N:ℕ}{B:Box J}
 {T:Finset K}{j:K→J→E}{r:MidRate}
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
theorem graph_load(he:eqn D A∈Q)(hd:∀z∈T,eval (j z) D≠0):
  load Q T (liftPoint D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,local_size he (hd z hz)]
theorem graph_inj(D A:Poly E)(hj:Set.InjOn j (T:Set K)):
  Set.InjOn (liftPoint D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem lift_order
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0)(ht:0<t)(hn:0<N)
  (hf:F∈thick x t)(A:Poly E):
  g∈Q⊔thick (liftPoint D A x) (t*N):=by
 let y:=liftPoint D A x
 let I:=Q⊔thick y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply inc_thick
  change F^N∈thick x (t*N)
  rw[thick_eq_pow,pow_mul]
  rw[thick_eq_pow] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,inc_eval]
  exact pow_ne_zero _ hv
 refine cancel_jet (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem lift_proper(hp:Q.IsPrime)(hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem lift_section(he:eqn (sep R) (num d R)∈Q)
  (hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t)(hf:∀z∈T,F∈thick (j z) t):
  ∃g,(chart B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>lift_order hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
theorem cost_surface{δ₁:ℕ}(hl:0<l){x y:ℚ}(hx:0≤x)(hy:y≤(64013+380*(δ₁:ℚ))*x):
  (76061/(500*l:ℚ))*(75521/(500*l:ℚ))*y≤(Trace.na9y δ₁)/(l:ℚ)^2*x:=by
 unfold Trace.na9y
 field_simp
 linarith only[hx,hy,mul_nonneg (Nat.cast_nonneg (α:=ℚ) δ₁) hx]
theorem cost_curve(hl:0<l){x y:ℚ}(hx:0≤x)(hy:251*x≤y):
  37500/(l:ℚ)*x≤76061/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem pay_surface(hl:0<l)(ht:n+1≤75521*t):
  (76061/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((76061/(500*l:ℚ))*(75521/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤75521*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem pay_curve(hl:0<l)(ht:n+1≤76061*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(76061/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤76061*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive{δ₁:ℕ}(hr:∃q r,Nonempty (Cluster.Jump B l Q q r δ₁))(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (h:Room B l Q (sep R) (num d R) (last R))(hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2)(hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)(hne:F∉base Q)
  (ht:0<t)(ht':n+1≤75521*t)(hf:∀z∈T,F∈thick (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   (((Trace.na9y δ₁)/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((76061/(500*l:ℚ))*coeff (chart B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 obtain⟨q,r,⟨jump⟩⟩:=hr
 have hu:RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (76061/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
 rw[graph_load he hD] at hc
 exact hex (cap_mono hc (fun _=>le_rfl) (cost_surface hl (coeff_nonneg hd.le) (Cluster.upper h jump hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((76061/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F)(ht:0<t)
  (ht':n+1≤76061*t)(hf:∀z∈T,F∈thick (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=curve_cut (v:=fun _=>t*(500*l)*1) (graph_inj _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz=>by simpa using hg' z hz)
 rw[load_scale (w:=fun _=>1)] at hc
 apply hex
 refine cap_cancel hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)
theorem project_trace(hs:Speeds B l s v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((76061/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)):
  Trace B (base Q) (incident (base Q) T j) j l s v 37500:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:incident Q T (liftPoint (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=mem_incident.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,inc_eval] at hv
   exact hv
  apply hex
  rw[←load_incident Q,hm]
  exact load_unit hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(graph_dimension hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono incident_sub,fun z hz=>(mem_incident.mp hz).2,?_⟩
 rw[load_incident]
 intro hx
 apply hex
 rw[graph_load he hD]
 exact cap_mono hx (fun _=>le_rfl)
  (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem nc9j{δ₁:ℕ}(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (hr:r.Valid b.d)(hmax:r.surface≤75521)(hn:2*r.x≤n):
  nb6o δ₁ B j l s v d b ι u n r:=by
 intro R G T hdata hp hd hsep hrel _hsite hD hreg hj hcheck hex
 obtain⟨Q,hq,hbase,he⟩:=graph_exists hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(graph_dimension hq he hsep).symm.trans hd
 have hh:=room hs hs' hv hdata hsep he
 have ht:0<r.x-18875:=by
  obtain⟨_,hx,_⟩:=hr.bounds
  omega
 have hcost:r.wt b.d+1≤75521*(r.x-18875):=
  ((show r.wt b.d<r.surface*(r.x-18875) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18875:ℕ)=δ at ht hcost ⊢
 have hvan:=hj.mid_check hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  expensive (hrel Q hq hbase hh) hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht hcost hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi
end Aster71.Pole
end
end UnitQuinticCut
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
section UnitQuinticSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Koala73.Geometry
theorem mover_normal{E:Type} [Field E](d:Derivation ℤ E E)(R:Driver E):
  Normal d (mover d R):=by
 change deriv d R (sep R*sep R)=(sep R*sep R)*(vel d R (sep R)+vel d R (sep R))
 rw[scaled,Derivation.leibniz]
 simp only[smul_eq_mul]
 ring
end Aster71.Pole
end
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem Heavy.graph_parallel(h:Heavy B P T j s v l a 18000)(hs:Speeds B l s v)
  (hu:s≤630)(hM:M.Small B.S s)(hN:N.Small B.S 630)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
  · have h₀:=total_of_cap (hN.denom.mul (hM.velocity i))
    have h₁:=total_of_cap (hM.denom.mul (hN.velocity i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
   mul_left_comm,sub_self]
 intro A
 unfold Motion.differential
 rw[dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.nnb9[CharP E 2130706433]
  {δ₁ g:ℕ}(hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  (hbudget:Pole.Cluster.Supply B₀ G T j₀ l s v₀ δ₁ d)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=62∨v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)(tight:v₀<76→s≤547)
  (modeFee:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨(315≤ s∧141≤v₀))
  (graph:nb6o δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 18000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤316)(hw:w₀≤145)
  {A₀:Pole.Driver E}(hdata:Pole.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(Pole.mover d A₀).Small B₀.S s)(h₂:(Pole.mover d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(Pole.mover d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:WeightCap Fin.val 235 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤316)(ha₁:w₁≤145)
  (hRk:ShortEq k R)(hUk:ShortEq k U∨U∣R)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.reserve19 g)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.tight;omega
 let M:=Pole.mover d A₀
 have hM:Normal d M:=Pole.mover_normal d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (Pole.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (Pole.sep A₀*Pole.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(scalarMotion d R).Small B₀.S 630:=by
  rw[he.first];exact hLaw.first (by decide) (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 285:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.graph_implies_tangent he (p:=2130706433) (by decide) (by decide)
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.graph_parallel he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.excess
  apply load_unit hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hsG:(scalarMotion d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:Pole.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.sites y hy _ he')
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:GraphStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (fun I hI hi hgen _=>prime_second hU
    (nbe4 hI hi hgen hU' hR hR' hRk hUk) hV (hgen _ hmem hVk))
 obtain⟨hb₂,hx,_⟩:=hr.bounds
 have hnc:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.coupled_check hh.prime (le_refl _) hmG hsG ht (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (Aster71.scalar_rate d R)
   (show M.value=(scalarMotion d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.graph_separate hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hsv hs hb' hw (by omega) modeFee hV hVd hVw hU' hmem
 have hgd:affineDegree G≤170640:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:316*540≤170640)
 have extra (h:v₀<76):s≤547∧affineDegree G≤148500:=by
  refine⟨tight h,(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_⟩
  have small:U.totalDegree≤275:=by have:=tight h;exact hu.ordinary.trans (by omega)
  exact_mod_cast (Nat.mul_le_mul small hVd).trans (by decide:275*540≤148500)
 have hpd:=active_partial (hdeg.trans_lt (by decide:316<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (nbL8 (l:=l) hplain hcharge hc).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hrel:=hbudget A₀ hdata hm
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
  (fun z hz=>hh.sites z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd extra
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end Aster71
end
end UnitQuinticSurface
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Pay the entire sample set on one prime surface. The graph driver,
the scalar reconstruction polynomial and the distinguished prime factor
can be chosen independently. -/
theorem JetData.nc9k
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  (hoff:Pole.Cluster.Offer B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤316)(hw:w₀≤145)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:WeightCap Fin.val 235 V)
  (hVm:V∈G)(hUk:ShortEq k U∨U∣R)(hVk:ShortEq k V)
  (modeFee:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨(315≤ s∧141≤v₀))
  (hcur:RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l))
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤316)(ha₁:w₁≤145)(hRk:ShortEq k R)
  (hdata:Pole.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(Pole.mover d A₀).Small B₀.S s)(h₂:(Pole.mover d A₀).Small B₀.T v₀)
  (hL:L∉G)(hcostL:Tariff B₀ s v₀ L 2)
  (hreg:∀z∈T,eval (j₀ z) L≠0 →
   eval (j₀ z) (pderiv 3 R)≠0∧(Pole.mover d A₀).Regular d (j₀ z)):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.tight;omega
 obtain⟨hcost,_,hend⟩:=Trace.nbL8 (l:=l) hplain hcharge hc
 let C₀:=(r.c+1:ℚ)/l
 let A₁:=C₀*(18000/l)
 let M₀:=coeff (B₀.chart E) G 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 let S₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆T:=filter_subset _ _
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load G S₀ j₀ (fun _=>1)) 2 (A₁*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hheavy:Heavy B₀ G S₀ j₀ s v₀ l C₀ 18000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₁,M₀] using hex⟩
 exact Trace.nnb9 hplain hcharge (hoff S₀ hS hheavy) (hjet.sub hS (le_refl 3))
  he hι hd' hchar hr hn hn' hmax hl h3 ha hsv hs (Or.inr hv) hs' (by omega) modeFee
  (Pole.nc9j he (by omega) (Or.inr hv) hr hmax (by omega))
  hheavy hU hU' hi hu hb' hw hdata h₁ h₂
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hn=>by rw[←aeval_eq_eval];exact hz z (hS hn) V hVm) hR hR'
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hLaw hb₁ ha₁ hRk hUk hVk
end Aster71
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
/-- A separable law provides the graph, the curve charge and the
reconstruction polynomial at once. -/
theorem JetData.nEA5
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  (hoff:Pole.Cluster.Offer B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤316)(hw:w₀≤145)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:WeightCap Fin.val 235 V)
  (hVm:V∈G)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hu':pderiv 3 U∉G)(hord:2*(b₀-1)≤ s)(hidx:2*(w₀-3)+1≤v₀):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc':=hr.bounds.2.2.2.1
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcur:RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=
  (hjet.mid_curve hu hi (by omega:b₀<2130706433) he hord hidx hr (by omega) (by omega)).restrict
   (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hU'))
 refine JetData.nc9k hplain hcharge hoff hjet he hι hd' hchar hr hn hn' hmax hl h3 ha hsv
  hs hv hs' hprime hdim hz hU hU' hi hu hb' hw hV hVd hVw hVm (Or.inl hUk) hVk (Or.inl ⟨hord,hidx⟩)
  hcur hU' hu' hu hb' hw hUk (Pole.from_law hu hord hidx (by omega) (Or.inr hv)) ?_ ?_
  hu' ⟨?_,?_⟩ ?_
 · rw[he.first,Pole.implicit_mover];exact hu.first he.ordinary hord
 · rw[he.second,Pole.implicit_mover];exact hu.second hidx
 · rw[he.first];exact((WeightCap.of_total hu.ordinary).pd 3).mono (by omega)
 · rw[he.second];exact(hu.index.pd 3).mono (by omega)
 rw[Pole.implicit_mover]
 exact fun z ht hx=>⟨hx,(hjet.aligned z ht).full_regular
   (by rw[←aeval_eq_eval];exact hz z ht U hU') hx⟩
end Aster71
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Price the surface with an arbitrary separable short equation. Its
prime factor on the surface need not itself have a given height bound. -/
theorem JetData.nnb5
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g)
  (hoff:Pole.Cluster.Offer B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (haux:∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V)
  (hu:Law R 3 b₁ w₁)(hb':b₁≤316)(hw:w₁≤145)
  (hR:R∈G)(hRk:ShortEq k R)
  (hu':pderiv 3 R∉G)(hord:2*(b₁-1)≤ s)(hidx:2*(w₁-3)+1≤v₀):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 obtain⟨U,hU',hU,hdiv,_,hi,hshort⟩:=hu.ncY8 hprime hR hu'
 obtain⟨V,hVm,hV,hVd,hVw,hVk⟩:=haux U hU
 have hc':=hr.bounds.2.2.2.1
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcur:RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=
  (hjet.mid_curve hshort hi (by omega:b₁<2130706433) he hord hidx hr (by omega) (by omega)).restrict
   (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hU'))
 refine JetData.nc9k hplain hcharge hoff hjet he hι hd' hchar hr hn hn' hmax hl h3 ha hsv
  hs hv hs' hprime hdim hz hU hU' hi hshort hb' hw hV hVd hVw hVm (Or.inr hdiv) hVk
  (Or.inl ⟨hord,hidx⟩) hcur hR hu' hu hb' hw hRk
  (Pole.from_law hu hord hidx (by omega) (Or.inr hv)) ?_ ?_ hu' ⟨?_,?_⟩ ?_
 · rw[he.first,Pole.implicit_mover];exact hu.first he.ordinary hord
 · rw[he.second,Pole.implicit_mover];exact hu.second hidx
 · rw[he.first];exact((WeightCap.of_total hu.ordinary).pd 3).mono (by omega)
 · rw[he.second];exact(hu.index.pd 3).mono (by omega)
 rw[Pole.implicit_mover]
 exact fun z ht hx=>⟨hx,(hjet.aligned z ht).full_regular
   (by rw[←aeval_eq_eval];exact hz z ht R hR) hx⟩
end Aster71
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Build the geometric input once for the initial chart and all later
fallback charts on the same prime surface. -/
theorem JetData.ncp4
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (haux:∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V):
  Pole.Cluster.Rules k G T j₀ d r:=by
 refine⟨hdim,?_⟩
 rintro B l s v g δ a w ⟨he,hl,h3,hvs,hs,hv,hu⟩ ⟨hplain,hcharge⟩
  ⟨R,hr',hR,hR',hk⟩ ⟨h₁,h₂,h₃,h₄⟩ hoff
 exact JetData.nnb5 hplain hcharge hoff hjet he hι hd' hchar hr hn hn' hmax hl h3
  ((Nat.mul_le_mul_left l hvs).trans he.horizontal) hvs hs hv hu hprime hdim hz haux
  hr' h₁ h₂ hR hk hR' h₃ h₄
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace Aster71.Ascent.Jet
open Finset Aster71.Integral19
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {N n q r L p : ℕ} {x a W G C : K} {A B U V D H R P : Γ}
    {δ : Derivation ℤ K K} {v : Valuation K Γ} {J : Jet K Γ N} {yLawCurve19 f : ℕ → K}

/-- A zero-order equation GW=C has a direct induction once the
polynomial relation gives the initial bound. -/
theorem Cost.at_radius (h : J.Cost yLawCurve19 U V D x A) (hn : n ≤ N) (u : J.Chart yLawCurve19 U V D n) :
    J.Variation x A D n := by
  have e : J.shrink 1 zero_lt_one = J := by simp [shrink]
  have hh := h 1 zero_lt_one le_rfl n hn
  rw [e] at hh
  exact hh u

theorem implicit_control (e : J.Frame U V D B) (c : J.Chain yLawCurve19 W)
    (base : ∀ j < 4, J.v (yLawCurve19 j) ≤ U*V^j) (hG : 0 < J.v G)
    (hg : J.Cost yLawCurve19 U V D G H) (hc : J.Cost yLawCurve19 U V D C (H*(U*V^4)))
    (hD : H*D = J.v G) (he : G*W = C) (hW : J.v W ≤ B) :
    J.Small W B N := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k = 0
    · simpa only [h,size,J.at_zero,pow_zero,mul_one] using hW
    have h₀ : ∀ i < k, J.size W i ≤ B := fun i hi => ih i hi (by omega)
    have scope := c.chart e base hk h₀
    have cg := hg.at_radius hk scope
    have cc := hc.at_radius hk scope
    apply le_of_mul_le_mul_left _ hG
    apply isolate hk
    · rw [he]
      apply (cc.inc _ le_rfl (by omega)).trans
      rw [mul_right_comm H,hD]
      exact mul_le_mul' le_rfl e.large
    intro i hi hi'
    have hgi := cg.inc i hi hi'
    rw [hD] at hgi
    exact mul_le_mul' hgi (h₀ _ (by omega))

/-- No higher linear equation is needed in the h=0 case. -/
structure ZeroLaw (δ : Derivation ℤ K K) (v : Valuation K Γ) (yLawCurve19 : ℕ → K)
    (U V H A : Γ) (G C a : K) (f : ℕ → K) (N q r : ℕ) : Prop where
  u : 1 ≤ U
  v₁ : 1 ≤ V
  initial : ∀ i < 4, v (yLawCurve19 i) ≤ U * V^i
  along : ∀ i < 4, δ (yLawCurve19 i) = yLawCurve19 (i+1)
  roots : 0 < r
  degree : r ≤ q
  lead : G ≠ 0
  usable : a ≠ 0
  ode : G * (yLawCurve19 4) = C
  gap : a * (yLawCurve19 4)^q = ∑ i ∈ range (q-r+1), f i * (yLawCurve19 4)^i
  g : Recipe δ v yLawCurve19 U V N G H
  c : Recipe δ v yLawCurve19 U V N C (H*(U*V^4))
  first : Recipe δ v yLawCurve19 U V N a A
  rest : ∀ i ≤ q-r, Recipe δ v yLawCurve19 U V N (f i) (A * (U*V^4)^(q-i))

theorem ZeroLaw.raise {k : ℕ} (s : ZeroLaw δ v yLawCurve19 U V H A G C a f N q r)
    {w : Valuation K Γ} (hw : ∀ x, w x = v x ^ k) :
    ZeroLaw δ w yLawCurve19 (U^k) (V^k) (H^k) (A^k) G C a f N q r := by
  refine ⟨one_le_pow₀ s.u,one_le_pow₀ s.v₁,?_,s.along,s.roots,s.degree,
    s.lead,s.usable,s.ode,s.gap,s.g.raise hw,?_,s.first.raise hw,?_⟩
  · intro i hi
    rw [hw,pow_right_comm V,←mul_pow]
    exact pow_le_pow_left₀ zero_le (s.initial _ hi) k
  · simpa only [mul_pow,pow_right_comm V _ k] using s.c.raise hw
  intro i hi
  have e := (s.rest i hi).raise hw
  rw [mul_pow,pow_right_comm (U*V^4),mul_pow U,pow_right_comm V] at e
  exact e

theorem ZeroLaw.priced [CharP K p] (s : ZeroLaw δ v yLawCurve19 U V H A G C a f N q r)
    (hchar : N < p) (hp : 1 ≤ P) (ha : v a * P^r = A) (hr : 0 < R)
    (he : R * (H*V*P) = v G) : Paid δ v yLawCurve19 U V H A G a N L r := by
  have hν (i) (hi : i < N) := of_nat_one (p:=p) v (show 0 < i+1 by omega) (by omega)
  have hn (i) (hi : i < N) : ((i+1:ℕ):K) ≠ 0 := by
    intro z
    have hh := hν i hi
    rw [z,map_zero] at hh
    exact zero_ne_one hh
  have hU := zero_lt_one.trans_le s.u
  have hV := zero_lt_one.trans_le s.v₁
  have hP := zero_lt_one.trans_le hp
  have hg := lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.lead).symm
  have hz := lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.usable).symm
  have hb := s.g.first s.initial
  have eq : H * (R * (V*P)) = v G := by
    rw [←he];ac_rfl
  have hD : R*(V*P) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (hg.trans_le hb)
    rw [eq,mul_one];exact hb
  have hR : R ≤ R*(V*P) := by
    simpa using mul_le_mul' (le_refl R) (one_le_mul_of_one_le_of_one_le s.v₁ hp)
  have hframe : (taylor δ v R hr hn).Frame U V (R*(V*P)) (U*V^4*P) := by
    refine ⟨s.u,s.v₁,hD,?_,?_,?_⟩
    · exact mul_le_mul' (le_refl R) (by simpa using mul_le_mul' (le_refl V) hp)
    · change R * _ ≤ _
      rw [show V^4=V^3*V by rw [pow_succ]];exact le_of_eq (by ac_rfl)
    simpa using mul_le_mul' (le_refl (U*V^4)) hp
  have hgap : (taylor δ v R hr hn).Gap (yLawCurve19 4) a f (U*V^4*P) A P
      (fun i => A*(U*V^4)^(q-i)) q r := by
    refine ⟨mul_pos (mul_pos hU (pow_pos hV 4)) hP,hp,s.gap,hz,ha.ge,?_⟩
    intro i hi
    have hA := hz.trans_le (s.first.first s.initial)
    exact ⟨mul_pos hA (pow_pos (mul_pos hU (pow_pos hV 4)) _),gap_scale hp ha hi s.degree⟩
  have hzero : v (yLawCurve19 4) ≤ U*V^4*P :=
    hgap.zero_bound s.roots s.degree (fun i hi => (s.rest i hi).first s.initial)
  have hw := implicit_control hframe (taylor_chain δ v hr hn hν yLawCurve19 s.along) s.initial hg
    (s.g.cost hr hn hν hR hD) (s.c.cost hr hn hν hR hD) eq s.ode hzero
  intro i hi
  have ht := hw i hi
  rw [taylor_size δ v hr hn hν _ hi] at ht
  rw [map_mul,map_pow]
  apply clear he ha
  exact (pow_le_pow_left₀ zero_le ht L).trans (le_mul_of_one_le_right' (one_le_pow₀ hp))

theorem ZeroLaw.with_root [CharP K p] (s : ZeroLaw δ v yLawCurve19 U V H A G C a f N q r)
    (hchar : N < p) (hp : 1 ≤ P) (ha : v a * P^r = A) :
    Paid δ v yLawCurve19 U V H A G a N L r := by
  have hG := lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.lead).symm
  have hh := hG.trans_le (s.g.first s.initial)
  have hq' := mul_pos (mul_pos hh (zero_lt_one.trans_le s.v₁)) (zero_lt_one.trans_le hp)
  exact s.priced hchar hp ha (div_pos hG hq') (div_mul_cancel₀ _ hq'.ne')

theorem ZeroLaw.paid [CharP K p] (s : ZeroLaw δ v yLawCurve19 U V H A G C a f N q r)
    (hchar : N < p) : Paid δ v yLawCurve19 U V H A G a N L r := by
  have hw (x) : raised v r s.roots x = v x ^ r := rfl
  have ha := lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr s.usable).symm
  apply Paid.down s.roots hw
  apply (s.raise hw).with_root hchar (P:=A / v a)
  · rw [le_div_iff₀ ha,one_mul]
    exact s.first.first s.initial
  rw [hw,←mul_pow,mul_div_cancel₀ _ ha.ne']

theorem ZeroLaw.bidegree [CharP K p] {c j b e : ℕ}
    (s : ZeroLaw δ v yLawCurve19 U V (U^c*V^j) (U^b*V^e) G C a f N q r)
    (hchar : N < p) (L : ℕ) :
    ∀ i ≤ N, v (G^i * δ^[i] (yLawCurve19 4))^(r*L) * v a^(L+(L+1)*i) ≤
      U^(r*L*(1+c*i)+b*(L+(L+1)*i)) * V^(r*L*(4+(j+1)*i)+e*(L+(L+1)*i)) := by
  intro i hi
  rw [map_mul,map_pow]
  apply envelope
  rw [←map_pow,←map_mul]
  exact s.paid hchar i hi
end Aster71.Ascent.Jet
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
variable{M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {P G C₀ A:Poly E}{Q F₀:ℕ→ Poly E}{n w c h N:ℕ}
variable{I:Ideal (Poly E)}{T:Finset Koala73.Protocol.K}{j₀:Koala73.Protocol.K→J→E}
  {ι₀:Koala73.Protocol.K →+* E}{l s v m:ℕ}
  {fam:Family}{basis:fam.MidBasis}{rate:MidRate}{u:E}
open Aster71.Ascent.Jet
variable{f:ℕ→ Poly E}
theorem Equation.zero_law{Γ:Type} [LinearOrderedCommGroupWithZero Γ]
  {ν:Valuation F Γ}{U V:Γ}(ode:Equation φ δ G C₀ F₀ c j 0)
  (path:Journey φ d δ M)(hy:Coordinates φ δ)
  (hr:0<r)(hq:r≤q)(ha:φ A≠0)(hcost:Costs A a b)
  (gap:φ A*(trajectory φ δ 4)^q =
   ∑i∈range (q-r+1),φ (f i)*(trajectory φ δ 4)^i)
  (rest:∀i≤q-r,Costs (f i) (a+(q-i)) (b+4*(q-i)))
  (hc:∀k,ν (φ (MvPolynomial.C k))≤1)(hu:1≤U)(hv:1≤V)
  (hY:∀i:J,ν (φ (MvPolynomial.X i))≤U*V^i.val):
  ZeroLaw δ ν (trajectory φ δ) U V (U^c*V^j) (U^a*V^b)
   (φ G) (φ C₀) (φ A) (φ ∘ f) N q r:=by
 refine⟨hu,hv,?_,fun i _=>trajectory.step _ _ i,hr,hq,ode.lead,ha,?_,gap,
  ode.g.recipe path hy hc hu hv,?_,hcost.recipe path hy hc hu hv,?_⟩
 · intro i hi
   have h₀:=hY ⟨i,hi⟩
   rwa[←hy] at h₀
 · simpa using ode.ode
 · rw[mul_mul_mul_comm,←pow_succ,←pow_add]
   exact ode.source.recipe path hy hc hu hv
 intro i hi
 rw[mul_pow,mul_mul_mul_comm,←pow_add,←pow_mul,←pow_add]
 exact(rest i hi).recipe path hy hc hu hv
theorem Equation.zero_meter[CharP F p]{L:ℕ}(ode:Equation φ δ G C₀ F₀ c j 0)
  (path:Journey φ d δ M)(hy:Coordinates φ δ)
  (hr:0<r)(hq:r≤q)(ha:φ A≠0)(hcost:Costs A a b)
  (gap:φ A*(trajectory φ δ 4)^q =
   ∑i∈range (q-r+1),φ (f i)*(trajectory φ δ 4)^i)
  (rest:∀i≤q-r,Costs (f i) (a+(q-i)) (b+4*(q-i)))
  (hchar:N<p)(hL:0<L):
  Meter φ δ (G^r*A) r (r*c+a) (r*(j+1)+b) (min N (3*L)+4):=by
 intro Γ _ ν U V hc hu hv hY
 have law:=ode.zero_law (N:=N) path hy hr hq ha hcost gap rest hc hu hv hY
 have hg:=law.g.first law.initial
 have hA:=law.first.first law.initial
 rw[map_mul,map_pow]
 constructor
 · simpa only[Balance.unit,Balance.hor,Balance.ver,Nat.zero_add,pow_one,Nat.mul_one,
    map_mul,map_pow] using Balance.fixed hv hg hA r 0
 exact ExactFee.raw (W:=trajectory φ δ 4) rfl hL hg hA law.initial (law.bidegree hchar L)
/-- Same price as Equation.funded, now for G W = C. The direct argument
requires no estimate on the degree q, just r ≤ char E. -/
theorem Equation.zero_funded[CharP E 2130706433]
  (ode:Equation φ δ G C₀ F₀ c j 0)(hy:Coordinates φ δ)
  (hr:0<r)(hr':r≤2130706433)
  (hdegree:Bidegree R n w)(hR:R.map φ≠0)
  (hroot:(Polynomial.X-Polynomial.C (trajectory φ δ 4))^r∣R.map φ)
  (hq:(R.map φ).natDegree=q)
  (path:Journey φ d δ M)(hk:RingHom.ker φ=I)
  (hs:Speeds B l s v)(hh:r*c+(n-q)≤r*s)(hv:r*(j+1)+(w-4*q)≤r*v)
  (valid:rate.Valid m)(max₀:rate.surface≤75521)
  (hg:∀z∈T,eval (j₀ z) G≠0)(ha:∀z∈T,eval (j₀ z) (R.coeff q)≠0):
  Funds B φ δ I T j₀ (2*rate.x) (rate.x*rate.x-m*m) (2*rate.x-1)
   (rate.x-18875) (540*(rate.x-18875)) (76061/(l:ℚ)) (5750000000/(l:ℚ)^2):=by
 letI:CharP F 2130706433:=field_char (by decide) φ
 subst q
 obtain⟨het,_,_,hA,hcost,f,gap,rest⟩:=hdegree.gap hr hr' hR hroot
 obtain⟨h₃,h₄⟩:=standard_pay hs hr hh hv valid max₀
 have meter:=ode.zero_meter (N:=2000000000) (L:=3400000) path hy hr het hA hcost
  gap rest (p:=2130706433) (by decide) (by decide)
 refine Funds.of_unit meter hr (row_horizon valid.bounds.2.2.1) ?_ ?_ (by positivity) h₃ h₄
 · rw[←hk,RingHom.mem_ker,map_mul,map_pow]
   exact mul_ne_zero (pow_ne_zero _ ode.lead) hA
 intro z hz
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ (hg z hz)) (ha z hz)
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Integral19
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E F:Type} [Field E][Field F]{B:Box J}{φ:Poly E →+* F}
variable{R:Polynomial (Poly E)}{z:F}{p a b q r i j k:ℕ}
variable{M:Motion E J}{δ:Derivation ℤ F F}{d:Derivation ℤ E E}
  {P G C₀ A:Poly E}{Q F₀:ℕ→ Poly E}{n w c h N:ℕ}
variable{I:Ideal (Poly E)}{T:Finset Koala73.Protocol.K}{j₀:Koala73.Protocol.K→J→E}
  {ι₀:Koala73.Protocol.K →+* E}{l s v m:ℕ}
  {fam:Family}{basis:fam.MidBasis}{rate:MidRate}{u:E}
variable{Λ L N κ μ τ α β ν ρ η γ t e d₀ p₀ n₀:ℕ}{Z₁:Poly E}
/-- A single estimate for the actual leading order, including h=0. -/
theorem Equation.combined_meter[CharP E p]
  (ode:Equation φ δ G C₀ F₀ c j h)(hy:Coordinates φ δ)
  (path:Journey φ d δ M)(hdegree:Bidegree R n w)
  (hR:R.map φ≠0)(hq:(R.map φ).natDegree=q)
  (hroot:(Polynomial.X-Polynomial.C (trajectory φ δ 4))^r∣R.map φ)
  (hr:0<r)(hr':r≤p)(hh:h≤N)
  (hchar:N<p)(hL:0<L)(enough:h*L*r+(h-1)*q≤N):
  Meter φ δ (G^r*R.coeff q) r (r*c+(n-q)) (r*(j+1)+(w-4*q)) (min N (3*L)+4):=by
 letI:CharP F p:=field_char (by omega) φ
 subst q
 by_cases hzero:h=0
 · subst h
   obtain⟨het,_,_,hA,hcost,f,gap,rest⟩:=hdegree.gap hr hr' hR hroot
   exact ode.zero_meter path hy hr het hA hcost gap rest hchar hL
 obtain⟨f,hf⟩:=ode.pair hy (by omega) hh hdegree hr hr' hR hroot
 exact hf.exact_meter path hchar hL enough
theorem finite_margin(hh:h≤9)(hr:h*r≤585)(hq:q≤1000000):
  h*3400000*r+(h-1)*q≤2000000000:=by
 have hb:(h-1)*q≤8*1000000:=Nat.mul_le_mul (by omega) hq
 rw[Nat.mul_right_comm h 3400000]
 omega
theorem both_prices(hs:Speeds B l s v)(hm:0<r)
  (ha:a≤r*s)(hb:b≤r*v)
  (ht:p₀+e<κ*t)(ht':p₀+(e+(η-1))<μ*t)
  (hμ:0<μ)(hw:κ*μ≤ν):
  Pay B r a b p₀ e t ((μ:ℚ)/l) ((ν:ℚ)/l^2) ∧
  Pay B r a b p₀ (e+(η-1)) t 1 ((μ:ℚ)/l):=by
 have⟨hl,hr⟩:=scaled_bill hs hm ha hb ht
 have⟨hl',hr'⟩:=scaled_bill hs hm ha hb ht'
 exact⟨⟨surface_bill hs.pos hμ hw hl,surface_bill hs.pos hμ hw hr⟩,
  ⟨curve_bill hs.pos hl',curve_bill hs.pos hr'⟩⟩
theorem filter_price(hl:0<l)(hcost:ν+γ*τ≤Λ):
  (ν:ℚ)/l^2+γ/(l:ℚ)*(τ/l)≤Λ/(l:ℚ)^2:=by
 rw[div_mul_div_comm,←sq,←add_div]
 exact div_le_div_of_nonneg_right (by exact_mod_cast hcost) (by positivity)
/-- Pay to discard all samples where an exceptional divisor vanishes.
Only one copy of each multiplier is charged. -/
theorem discard(hs:Speeds B l s v)(heavy:Heavy B I T j₀ s v l (γ/(l:ℚ)) m)
  (hne:Z₁∉I)(hq:Tariff B s v Z₁ τ)(hcost:ν+γ*τ≤Λ)
  (hex:¬ Cap (load I T j₀ (fun _=>1)) 2 ((Λ:ℚ)/l^2*coeff (B.chart E) I 2)):
  ¬ Cap (load I (T.filter (fun z=>eval (j₀ z) Z₁≠0)) j₀ (fun _=>1)) 2
    ((ν:ℚ)/l^2*coeff (B.chart E) I 2):=by
 intro hcap
 have h:=heavy.curves.discard (d:=2) heavy.pos (by decide) le_rfl heavy.prime heavy.dim_eq
  hne (hq.allowed hs.pos hs.horizontal hs.vertical) hcap
 exact hex (cap_mono h (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (filter_price hs.pos hcost) (coeff_nonneg heavy.dim_eq.le)))
theorem joint_tariff(hs:Speeds B l s v)(hl:Tariff B s v Z₁ ρ)
  (hg:Costs G c j)(ha:Costs A a b)(hh:c+a≤τ*s)(hv:j+b≤τ*v):
  Tariff B s v (Z₁*(G*A)) (ρ+τ):=by
 constructor
 · have h:=hl.first
   rw[hs.first] at h ⊢
   rw[Nat.add_mul]
   exact h.mul ((hg.1.mul ha.1).mono hh)
 have h:=hl.second
 rw[hs.second] at h ⊢
 rw[Nat.add_mul]
 exact h.mul ((hg.2.mul ha.2).mono hv)
/-- For the natural surface coefficient Λ, split off the exceptional
polynomial Z₁, the leading coefficient G, and the actual top coefficient.
The mixed price ν then applies on the remaining samples. Neither G nor
the top coefficient is assumed to be a unit at all original samples. -/
theorem Equation.trim[CharP E 2130706433]
  (ode:Equation φ δ G C₀ F₀ c j h)(hy:Coordinates φ δ)
  (path:Journey φ d δ M)(hk:RingHom.ker φ=I)
  (hdegree:Bidegree R n w)(hR:R.map φ≠0)(hq:(R.map φ).natDegree=q)
  (hroot:(Polynomial.X-Polynomial.C (trajectory φ δ 4))^r∣R.map φ)
  (hr:0<r)(hr':r≤2130706433)(hh:h≤9)(hhr:h*r≤585)
  (hq':q≤1000000)(hmax:n₀+(η-1)≤10200004)
  (hs:Speeds B l s v)(heavy:Heavy B I T j₀ s v l (γ/(l:ℚ)) m)
  (hor:r*c+(n-q)≤r*s)(ver:r*(j+1)+(w-4*q)≤r*v)
  (ht:p₀+e<κ*t)(ht':p₀+(e+(η-1))<μ*t)
  (hμ:0<μ)(hw:κ*μ≤ν)
  (hl:Z₁∉I)(hl':Tariff B s v Z₁ ρ)
  (ha:c+(n-q)≤τ*s)(hb:j+(w-4*q)≤τ*v)
  (hcost:ν+γ*(ρ+τ)≤Λ)
  (hex:¬ Cap (load I T j₀ (fun _=>1)) 2 ((Λ:ℚ)/l^2*coeff (B.chart E) I 2)):
  ∃S⊆T,
   (∀z∈S,eval (j₀ z) Z₁≠0∧eval (j₀ z) G≠0∧eval (j₀ z) (R.coeff q)≠0) ∧
   Funds B φ δ I S j₀ p₀ e n₀ t η ((μ:ℚ)/l) ((ν:ℚ)/l^2) ∧
   ¬ Cap (load I S j₀ (fun _=>1)) 2 ((ν:ℚ)/l^2*coeff (B.chart E) I 2):=by
 have meter:=ode.combined_meter hy path hdegree hR hq hroot hr hr'
  (N:=2000000000) (L:=3400000) (by omega) (by decide) (by decide) (finite_margin hh hhr hq')
 have htop:φ (R.coeff q)≠0:=by rw[←hq];exact actual_lead hR
 have hpay:=both_prices hs hr hor ver ht ht' hμ hw
 have htariff:=joint_tariff hs hl' ode.g (hdegree.at_top htop).2.2 ha hb
 have hg:G*R.coeff q∉I:=by
  rw[←hk,RingHom.mem_ker,map_mul]
  exact mul_ne_zero ode.lead htop
 have hx:=discard hs heavy (heavy.prime.mul_notMem hl hg) htariff hcost hex
 let S:=T.filter (fun z=>eval (j₀ z) (Z₁*(G*R.coeff q))≠0)
 have hS (z) (hz:z∈S):
   eval (j₀ z) Z₁≠0∧eval (j₀ z) G≠0∧eval (j₀ z) (R.coeff q)≠0:=by
  have he:=(mem_filter.mp hz).2
  simpa only[map_mul,mul_ne_zero_iff] using he
 refine⟨S,filter_subset _ _,hS,
  Funds.of_unit meter hr (by omega) ?_ ?_ (by positivity) hpay.1 hpay.2,hx⟩
 · rw[←hk,RingHom.mem_ker,map_mul,map_pow]
   exact mul_ne_zero (pow_ne_zero _ ode.lead) htop
 intro z hz
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ (hS z hz).2.1) (hS z hz).2.2
end Aster71.Integral19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem graph_tangentW [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:76≤ s) (hv:62≤v) (hf:25200≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.excess
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
   exact_mod_cast hl
  exact load_unit h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
   have hd:=h.impose hc hf' (k:=5500) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
theorem Trace.graph_longW [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 25200)
  {i:Coord} (hjet:JetData f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.surface≤75521)
  (hs:165≤ s) (hv:165≤v₀) (hs':s≤816) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤180900) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤335)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G)
  (hstill:Still (M.differential d) D (400*(r.x-18875)) (M.mid_check d b ι u n r.x)):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 change b.d≤18875 at hb
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 change r.wt b.d<r.surface*(r.x-18875) at hc'
 generalize hδ:(18875:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:400*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75521*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.graph_tangentW hc hz (by omega) (by omega) (by decide) (by omega) hjet.values
 let budget:ℕ:=160000
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.nep7 hc hp hd hle ht hgd (le_of_not_ge hz) (by simpa[budget] using hmid)
    (by omega) (by omega) (by decide)
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤400*t*budget:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  unfold budget
  exact(total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((400*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((400*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end Aster71
end
section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+* F} {c:ℚ} {m:ℕ}
structure SteadyW (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:MidRate) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((354069:ℚ)/l) 16000
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 285
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
theorem SteadyW.reconstruct (h:SteadyW P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:(2:ℚ)≤(354069:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.bounds.2.2.2.1
  exact_mod_cast (show 2*l≤354069 by omega)
 have h₂:(1:ℚ)/2≤(16000:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have h₃:(l:ℚ)≤22000:=by exact_mod_cast ht
  linarith
 have hm:=h.heavy.moving (show(1:ℚ)≤_ from le_trans (by norm_num:(1:ℚ)≤2*(1/2))
  (mul_le_mul h₁ h₂ (by norm_num) (by positivity))) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end GraphGuardProof
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
theorem scale_priceW (c r l q v:ℕ) (L C₀:ℚ)
  (hc:110000≤c) (hr:16000≤r) (hl:0<l)
  (hs:l=3*q) (hv:0<v) (hp:0<L) (he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(110000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(16000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(110000:ℚ)*16000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem SteadyW.closed (h:SteadyW D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hh₀:=hr.bounds.2.2.2.1
 have hc:110000≤354068:=by decide
 have ht:16000≤16000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*(285:ℚ)*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide:0<285) h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hv':(62:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only[hp,hv'])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 refine le_trans (scale_priceW _ _ _ q v₀ L (coeff (B₀.chart E) (RingHom.ker φ) 2) hc ht hl' hq (by omega) hp ?_) (by norm_num)
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem graph_separateW [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v) (hs:76≤ s) (hmax:s≤600) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:272≤ s) (hb':b≤335) (hw:w≤145) (hwv:117≤v)
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:WeightCap Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,Tariff B s v L 200 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤235 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 200:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤78 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤78 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤200*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.weakerW(h:Trace B₀ D T j₀ 120 272 117 75600):
  Trace B₀ D T j₀ 120 272 117 37500:=by
 refine⟨h.prime,h.dim_eq,h.speeds,h.inj,h.sites,fun hc=>h.excess ?_⟩
 exact cap_mono hc (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (by norm_num) (coeff_nonneg h.dim_eq.le))
theorem Trace.longW(h:Trace B₀ D T j₀ 120 272 117 75600):
  Trace B₀ D T j₀ 40 816 351 25200:=by
 have hs:=h.speeds
 refine⟨h.prime,h.dim_eq,⟨hs.first,hs.second,by decide,by decide,by decide,
  ?_,?_⟩,h.inj,h.sites,fun hc=>h.excess ?_⟩
 · exact hs.horizontal
 · exact hs.vertical
 exact cap_mono hc (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (by norm_num) (coeff_nonneg h.dim_eq.le))
theorem Trace.settledW[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ 120 272 117)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75521)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤180900)
  (ht:Tangent ((scalarMotion d R).differential d) G)
  (h₁:(scalarMotion d R).Small B₀.S 816)(h₂:(scalarMotion d R).Small B₀.T 351)
  (hsp:(scalarMotion d R).Small B₀.T 285)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤335)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U∨U∣R)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((scalarMotion d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D)(h:Trace B₀ D (incident D T j₀) j₀ 120 272 117 75600)
  (hstill:Still ((scalarMotion d R).differential d) D (400*(r.x-18875))
   ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.excess
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.longW.graph_longW hj rfl hreg' h₁ h₂ hr (by omega) hmax
  (by decide) (by decide) (by decide) (by decide) hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.weakerW.nc9h hj (hle hR) hrd hreg' hsp hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index (by decide) (by decide) he.second
  (by intro i;rw[he.first,mul_one];exact le_trans (by decide:120*117≤120*272) he.horizontal)
  he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=nbe4 hjp hjd hgen (hle hU') (hle hR) hrd hRk hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open MvPolynomial Finset Koala73.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:Motion E J}{m n p w:ℕ}
open Integral19
local notation "primeK" => (2130706433:ℕ)
variable{a b h i j u s v l e a' b':ℕ}{f:ℕ→ Poly E}
open Koala73.Protocol
variable{I:Ideal (Poly E)}{T₀:Finset K}{j₀:K→J→E}{B:Box J}
  {fam:Family}{basis:fam.MidBasis}{rate:MidRate}{ι₀:K →+* E}{z₀:E}
/-- A multiplier which is a unit on all the samples remaining in this chart. -/
def Ticket(φ:Poly E →+* F)(δ:Derivation ℤ F F)(T₀:Finset K)
  (j₀:K→J→E)(s v:ℕ):Prop:=
 ∃(A:Poly E) (m a b:ℕ),φ A≠0∧(∀z∈T₀,eval (j₀ z) A≠0) ∧
  0< m∧a≤ m*s∧b≤ m*v∧Meter φ δ A m a b 10200004
theorem Ticket.sub{T₁:Finset K}(pay:Ticket φ δ T₀ j₀ s v)(sub:T₁⊆T₀):
  Ticket φ δ T₁ j₀ s v:=by
 obtain⟨A,m,a,b,h₀,h₁,rest⟩:=pay
 exact⟨A,m,a,b,h₀,fun z hz=>h₁ _ (sub hz),rest⟩
theorem unit[CharP E primeK](hs:Speeds B l 272 117)(T₀:Finset K)(j₀:K→J→E)
  (hy:Coordinates φ δ)(path:Journey φ d δ M)
  (ode:Equation φ δ G H f 212 90 h)(ht:h<6)
  {P₀:Polynomial (Poly E)}(hd:Bidegree P₀ 184 94)
  (hl:4≤P₀.natDegree)(hu:P₀.natDegree≤23)(ha:φ (P₀.coeff P₀.natDegree)≠0)
  (hp:P₀.map φ≠0)(hj:(P₀.map φ).natDegree=P₀.natDegree)
  (hr:(Polynomial.X-Polynomial.C (trajectory φ δ 4))^3∣P₀.map φ):
  ∃D,φ D≠0∧Tariff B 272 117 D 2 ∧
   Ticket φ δ (T₀.filter (fun z=>eval (j₀ z) D≠0)) j₀ 272 117:=by
 have hf:=ode.combined_meter (L:=3400000) (N:=2000000000) hy path hd hp hj hr
  (by decide) (by decide) (by omega) (by decide) (by decide)
  (finite_margin (by omega) (by omega) (by omega))
 have hx:=(hd.at_top ha).2.2
 refine⟨G*P₀.coeff P₀.natDegree,?_,⟨?_,?_⟩,_,_,_,_,?_,?_,by decide,by omega,by omega,hf⟩
 · rw[map_mul];exact mul_ne_zero ode.lead ha
 · rw[hs.first];exact(ode.g.1.mul hx.1).mono (by omega)
 · rw[hs.second];exact(ode.g.2.mul hx.2).mono (by omega)
 · rw[map_mul,map_pow];exact mul_ne_zero (pow_ne_zero _ ode.lead) ha
 intro z hz
 have hd:=(mem_filter.mp hz).2
 rw[map_mul,mul_ne_zero_iff] at hd
 rw[map_mul,map_pow]
 exact mul_ne_zero (pow_ne_zero _ hd.1) hd.2
def cost:ℕ:=75521*75921
theorem Ticket.force(pay:Ticket φ δ T₀ j₀ s v)
  (path:Journey φ d δ M)(hk:RingHom.ker φ=I)
  (hs:Speeds B l s v)(valid:rate.Valid basis.d)(hm:rate.surface≤75521)
  (hn:2*rate.x≤n)(hp:I.IsPrime)(hd:dim I=2)
  (hreg:∀z∈T₀,M.Regular d (j₀ z))
  (hj:JetData fam ι₀ z₀ d j₀ T₀ 3 n)
  (hne:M.mid_check d basis ι₀ z₀ n rate.x∉I)
  (hex:¬ Cap (load I T₀ j₀ (fun _=>1)) 2 ((cost:ℚ)/(l:ℚ)^2*coeff (B.chart E) I 2)):
  ∃D,I≤D∧Trace B D (incident D T₀ j₀) j₀ l s v 75600 ∧
   Still (M.differential d) D (400*(rate.x-18875)) (M.mid_check d basis ι₀ z₀ n rate.x):=by
 obtain⟨A,m,a,b,ha₀,hh,hp',ha,hb,hc⟩:=pay
 obtain⟨hd',hx,hx',_⟩:=valid.bounds
 have ht:=charge valid hm
 have ht':2*rate.x+(rate.x*rate.x-basis.d*basis.d+(400*(rate.x-18875)-1)) <
   75921*(rate.x-18875):=by omega
 have hpay:=both_prices (ν:=cost) (η:=400*(rate.x-18875)) hs hp' ha hb ht ht' (by decide) le_rfl
 have hn':2*rate.x-1+(400*(rate.x-18875)-1)≤10200004:=by omega
 have hne':A∉I:=by rw[←hk,RingHom.mem_ker];exact ha₀
 have paid:=Funds.of_unit hc hp' hn' hne' hh (by positivity) hpay.1 hpay.2
 exact path.cut hs hk hp hd basis (by omega) (by omega) hn hne hreg hj
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by decide)) (by positivity)) (by positivity) paid hex
end Aster71.Orchard
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
structure Context(b:f.MidBasis) (κ₀:K →+* k) (ι:K →+* E)
  (d:Derivation ℤ E E)(j:K→J→E)(T:Finset K)(n:ℕ)(r:MidRate):Prop where
 jets:JetData f ι (ν Polynomial.X) d j T 3 n
 lift:ι=(lifted E).comp κ₀
 natDeriv:NaturalDeriv k d
 char:∀i:ℕ,i+1<primeK→(i+1:E)≠0
 valid:r.Valid b.d
 length:2*r.x+1000000≤n
 top:n≤primeK
 max:r.surface≤75521
theorem Context.sub(c:Context b κ₀ ι d j T n r){S:Finset K}(he:S⊆T):
  Context b κ₀ ι d j S n r:=
 ⟨c.jets.sub he (le_refl 3),c.lift,c.natDeriv,c.char,c.valid,c.length,c.top,c.max⟩
def Aux(k:Type)[Field k][Algebra (Polynomial k) E](G:Ideal (Poly E)):Prop:=
 ∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
  WeightCap Fin.val 235 V∧ShortEq k V
theorem Context.settle(c:Context b κ₀ ι d j T n r)(he:Speeds B 120 272 117)
  (hh:Heavy B G T j 272 117 120 (354069/(120:ℚ)) 16000)
  (haux:Aux k G)(hLaw:Law R 3 335 145)(hR:R∈G)(hR':pderiv 3 R∉G)
  (hRk:ShortEq k R)(ht:Tangent ((scalarMotion d R).differential d) G)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j z))
  (hk:RingHom.ker φ=G)(path:Journey φ d δ (scalarMotion d R))
  {Z₀:Poly E}(hz:φ Z₀≠0)(hc:Tariff B 272 117 Z₀ 2)
  (pay:Ticket φ δ (T.filter (fun z=>eval (j z) Z₀≠0)) j 272 117):
  Bound B G T j 120 5820000000:=by
 obtain⟨U,hU',hU,hdiv,hpd,hi,hu⟩:=hLaw.ncY8 hh.prime hR hR'
 obtain⟨V,hmem,hV,hVd,hVw,hVk⟩:=haux U hU
 have hs₁:(scalarMotion d R).Small B.S 816:=by
  rw[he.first];exact hLaw.first Dp Dp
 have hs₂:(scalarMotion d R).Small B.T 351:=by
  rw[he.second];exact hLaw.second Dp
 have hs₃:(scalarMotion d R).Small B.T 285:=by
  rw[he.second];exact hLaw.second Dp
 have ha:120*117≤B.a:=le_trans (by decide:120*117≤120*272) he.horizontal
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:SteadyW G T b ι (ν Polynomial.X) d j n r B 120 272 117 R:=
   ⟨hh,c.jets,hR,hR',hreg,hs₃,ht,h'⟩
  exact hstable.closed c.lift c.natDeriv c.char c.valid c.length c.top
   Dp Dp Dp he.second
   (by intro i;rw[he.first,mul_one];exact ha) he.vertical hRk
   (fun I hI hI' hgen _=>prime_second hU
    (nbe4 hI hI' hgen hU' hR hR' hRk (Or.inr hdiv)) hV (hgen _ hmem hVk))
 obtain⟨L,hL,hcost,hA,hsep⟩:=Shadow.graph_separateW hh.prime hh.dim_eq hR hR' ht he
  Dp Dp Dp hU hi hu Dp Dp le_rfl le_rfl
  Dp hV hVd hVw hU' hmem
 have hgd:affineDegree G≤180900:=by
  refine(Trace.joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hu.ordinary hVd).trans (by decide:335*540≤180900)
 have hx:Tariff B 272 117 (L*Z₀) 202:=
  ⟨hcost.first.mul hc.first,hcost.second.mul hc.second⟩
 have hn:L*Z₀∉G:=hh.prime.mul_notMem hL (by rw[←hk,RingHom.mem_ker];exact hz)
 by_contra hex
 have hfee:354069/(120:ℚ)=((354069:ℕ):ℚ)/120:=by norm_num
 rw[hfee] at hh
 have hgt := discard he hh hn hx («ν»:=cost) (Λ:=5820000000) Dp hex
 let S:=T.filter (fun z=>eval (j z) (L*Z₀)≠0)
 have hsub:S⊆T:=filter_subset _ _
 have hS (z) (h:z∈S):eval (j z) L≠0∧eval (j z) Z₀≠0:=by
  simpa only[map_mul,mul_ne_zero_iff] using (mem_filter.mp h).2
 have hp:=pay.sub (show S⊆_ from fun z h=>mem_filter.mpr ⟨hsub h,(hS z h).2⟩)
 have hj:=c.jets.sub hsub (le_refl 3)
 have hreg':=fun z h=>hreg z (hsub h)
 have hlen:=c.length
 obtain⟨D,hle,htr,hstill⟩:=hp.force path hk he c.valid c.max (by omega)
  hh.prime hh.dim_eq hreg' hj hcheck hgt
 exact Trace.settledW hj he c.lift c.natDeriv c.char c.valid c.length c.top c.max
  hh.prime hh.dim_eq hgd ht hs₁ hs₂ hs₃ hreg' hU hU'
  (active_partial (hu.ordinary.trans_lt (by decide:335<primeK)) hi) hu.ordinary
  hR hR' hV hmem hRk (Or.inr hdiv) hVk (L:=L) (fun z hz=>(hS z hz).1)
  hA hsep hcheck hle htr hstill
end Aster71.Orchard
end
end
