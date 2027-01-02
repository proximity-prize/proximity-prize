import ProximityPrize.SubmissionLower.AngularTier18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open abk.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}{fee:ℚ}
/-- The denominator and numerator of the driver itself supply a jump
of length one in a chart with the full allowance. -/
theorem aai.dOB(hs:af0 B l s v)
  (hn:500*(s/2+1)≤ s*δ)(hw:500*((v+1)/2+3)≤v*δ):
  aai B G T j₀ l s v δ d fee:=by
 intro T' hT hh R hdata hreg Q hQ hbase hroom
 have h₁:up Q (sep R)∈level B l Q δ:=
  dOC hs hdata.bou.1 hdata.bou.2
   (by rw[Nat.mul_comm δ];omega) (by rw[Nat.mul_comm δ];omega)
 have h₂:up Q (num d R)∈level B l Q δ:=
  dOC hs (hdata.boI d).1 (hdata.boI d).2
   (by rwa[Nat.mul_comm δ]) (by rwa[Nat.mul_comm δ])
 refine⟨1,1,⟨⟨by decide,le_rfl,up Q (sep R),by simpa using h₁,hroom.nonzero,
  fun _=>up Q (num d R),fun _ _=>by simpa using h₂,?_⟩⟩⟩
 simpa using hroom.graph
/-- A graph can be priced from any regular separating law. -/
def boR(k:Type)[Field k][Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(n w:ℕ):Prop:=
 ∃R:Poly E,Law R 3 n w∧R∈G∧pderiv 3 R∉G∧aeU k R
def Options(k:Type)[Field k][Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)(d:Derivation ℤ E E)
  (n w r:ℕ):Prop:=
 (∀(B:Box J)(l s v δ:ℕ)(fee:ℚ),af0 B l s v →
  500*n≤r*s*δ→500*w≤r*v*δ→aai B G T j₀ l s v δ d fee) ∨
 boR k G n (w+1)
structure c2Q(k:Type) [Field k] [Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)(d:Derivation ℤ E E):Prop where
 one:Options k G T j₀ d 97 50 1
 two:Options k G T j₀ d 141 74 2
 three:Options k G T j₀ d 184 94 3
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
variable{B':Box J}{G:Ideal (Poly E)}{a' b' l' s' v' f f':ℕ}
theorem smaller(h:B'.S=B.S)(ht:B'.T=B.T)(ha:a'≤a)(hb:b'≤w):
  B'.size G a' b'≤B.size G a w:=by
 apply Submodule.finrank_mono
 intro x hx
 obtain⟨g,hg,rfl⟩:=B'.az0.mp hx
 rw[B'.azZ,h,ht] at hg
 exact B.az0.mpr ⟨_,B.azZ.mpr ⟨hg.1.mono ha,hg.2.mono hb⟩,rfl⟩
/-- Compare two charts by sampling their Hilbert functions at different
integer multiples of n. -/
theorem compare(hd:dim G=2)(h:B'.S=B.S)(ht:B'.T=B.T)
  (ha:B'.a*m≤B.a*n)(hb:B'.b*m≤B.b*n)(hm:0< m)(hn:0<n):
  coeff (B'.aeX E) G 2*(m:ℚ)^2≤coeff (B.aeX E) G 2*(n:ℚ)^2:=by
 let P:=affineHilbertPolynomial ((B'.aeX E).pull G)
 let W:=affineHilbertPolynomial ((B.aeX E).pull G)
 have hP:P.natDegree≤2:=((B'.aeX E).dimension _).trans_le hd.le
 have hW:W.natDegree≤2:=((B.aeX E).dimension _).trans_le hd.le
 let C:=Polynomial.monomial 2 (P.coeff 2*(m:ℚ)^2)
 have hC:C.natDegree≤2:=Polynomial.natDegree_monomial_le _
 suffices C.coeff 2≤W.coeff 2*(n:ℚ)^2 by
  change P.coeff 2*(m:ℚ)^2≤W.coeff 2*(n:ℚ)^2
  simpa[C,Polynomial.coeff_monomial] using this
 apply dOM hC (b:=W.coeff 1*n-P.coeff 1*m) (c:=W.coeff 0-P.coeff 0)
 obtain⟨c,hc⟩:=eventually_atTop.mp (B'.aAg G)
 obtain⟨e,he⟩:=eventually_atTop.mp (B.aAg G)
 filter_upwards [eventually_ge_atTop c,eventually_ge_atTop e] with j hj hk
 have hv:P.eval ((m*j:ℕ):ℚ)≤W.eval ((n*j:ℕ):ℚ):=by
  rw[hc _ (hj.trans (Nat.le_mul_of_pos_left _ hm)),
   he _ (hk.trans (Nat.le_mul_of_pos_left _ hn))]
  exact Nat.cast_le.mpr (smaller h ht
   (by rw[←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ ha)
   (by rw[←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ hb))
 rw[dON hP,dON hW,Nat.cast_mul,Nat.cast_mul] at hv
 unfold C
 rw[Polynomial.eval_monomial]
 linarith only[hv]
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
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
theorem scale(hd:dim G=2)(hs:af0 B l s v)(hs':af0 B' l' s' v')
  (ha:B'.a=l'*s')(hb:B'.b=l'*v')
  (hf:f'*s'^2≤f*s^2∧f'*v'^2≤f*v^2):
  (f':ℚ)/(l':ℚ)^2*coeff (B'.aeX E) G 2≤(f:ℚ)/(l:ℚ)^2*coeff (B.aeX E) G 2:=by
 have hS:=hs'.first.trans hs.first.symm
 have hT:=hs'.second.trans hs.second.symm
 rcases le_total (v'*s) (v*s') with h|h
 · refine ratio (amq hd.le) (compare hd hS hT ?_ ?_
    (Nat.mul_pos hs.pos hs.agv) (Nat.mul_pos hs'.pos hs'.agv))
    hf.1 hs.agv hs.pos hs'.pos
   · rw[ha,mul_comm]
     exact Nat.mul_le_mul_right _ hs.horizontal
   rw[hb]
   calc
    _=(l*l')*(v'*s):=by ring
    _≤(l*l')*(v*s'):=Nat.mul_le_mul_left _ h
    _=l*v*(l'*s'):=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
 refine ratio (amq hd.le) (compare hd hS hT ?_ ?_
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
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open abk.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]{p:bon}{f:ℕ}
/-- The fee is measured on the whole surface with the original sample. -/
def Bound(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l f:ℕ):Prop:=
 Cap (load G T j₀ (fun _=>1)) 2 (((f:ℚ)/(l:ℚ)^2)*coeff (B.aeX E) G 2)
def boQ(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l s v f δ:ℕ)(d:Derivation ℤ E E)(p:bon):Prop:=
 aai B G T j₀ l s v δ d ((p.c+1:ℚ)/l)→Bound B G T j₀ l f
structure Admissible(B:Box J) (l s v:ℕ):Prop where
 boX:af0 B l s v
 small:l≤22000
 auB:3∣l
 ordered:v≤ s
 first:188≤ s
 second:v=76∨v=84∨84≤v
 last:s≤630
def boO(f δ:ℕ):Prop:=
 118093*18002≤f∧75521*76061*(64013+380*δ)+250000*21000000≤250000*f∧δ≤330
def ajh(n w s v:ℕ):Prop:=
 n≤316∧w≤145∧2*(n-1)≤ s∧2*(w-3)+1≤v
/-- Geometric input for switching charts.  Each use of 'law' reconstructs
the graph and the curve bound on the full sample in the new chart. -/
structure dOD(k:Type) [Field k] [Algebra (Polynomial k) E]
  (G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (d:Derivation ℤ E E)(p:bon):Prop where
 dimension:dim G=2
 law:∀{B l s v f δ n w},Admissible B l s v→ boO f δ →
  boR k G n w→ajh n w s v→ boQ B G T j₀ l s v f δ d p
/-- The chart at a fallback speed is exactly 120 times that speed in
each direction. -/
theorem dPd(hs:188≤ s)(hu:s≤630)(hv:v=76∨v=84∨84≤v)
  (ht:v≤ s):
  ∃B:Box J,Admissible B 120 s v∧B.a=120*s∧B.b=120*v:=by
 let B:=aox (120*s) (20*v) (by omega) (by omega)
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
  (h:Bound B' G T j₀ l' f')(hd:dim G=2)(hs:af0 B l s v)
  (hs':af0 B' l' s' v')(ha:B'.a=l'*s')(hb:B'.b=l'*v')
  (hf:f'*s'^2≤f*s^2∧f'*v'^2≤f*v^2):Bound B G T j₀ l f:=
 af5 h (fun _=>le_rfl) (boP.scale hd hs hs' ha hb hf)
end aaa.boo.boP
end
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
section UnitQuinticCut
noncomputable section
namespace aaa.Trace
/-- The full graph fee before removing the exceptional curves. -/
def dOV(δ y:ℕ):ℚ:=
 (y:ℚ)*76081*(64013+380*(δ:ℚ))/250000
/-- Leave two curve units for the initial restriction to regular points. -/
def bpx(g:ℕ):ℚ:=(g:ℚ)-2*118093
theorem bpc{δ₁ g:ℕ}(h₁:118093*18002≤g)
  (h₂:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  {r:bon}{l:ℕ}(hc:r.c+1≤118093)(hmax:r.agK≤75541)
  (hshield:77000*r.agK+(r.c+1)*1510≤77000*75521+1510*100000):
  ((r.c+1:ℚ)/l)*(18000/l)≤bpx g/(l:ℚ)^2 ∧
  dOV δ₁ r.agK/(l:ℚ)^2+((r.c+1:ℚ)/l)*(161/l)≤bpx g/(l:ℚ)^2 ∧
  bpx g/(l:ℚ)^2+((r.c+1:ℚ)/l)*(2/l)≤(g:ℚ)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤118093:=by exact_mod_cast hc
 have hu:(118093:ℚ)*18002≤g:=by exact_mod_cast h₁
 have hv:(75521:ℚ)*76061*(64013+380*(δ₁:ℚ))+250000*21000000≤250000*g:=
  by exact_mod_cast h₂.1
 have hδ:(δ₁:ℚ)≤330:=by exact_mod_cast h₂.2
 have hy:(r.agK:ℚ)*76081*(64013+380*δ₁)+250000*(((r.c:ℚ)+1)*161+2*118093) ≤
   250000*g:=by
  have ht:(0:ℚ)≤76081*(64013+380*(δ₁:ℚ)):=by positivity
  by_cases hz:r.agK≤75521
  · have hy:(r.agK:ℚ)≤75521:=by exact_mod_cast hz
    linarith only[hh,hv,hδ,mul_le_mul_of_nonneg_right hy ht]
  · have hy:(r.agK:ℚ)≤75541:=by exact_mod_cast hmax
    have hw:r.c+1≤100000:=by omega
    have hh':(r.c:ℚ)+1≤100000:=by exact_mod_cast hw
    linarith only[hh',hv,hδ,mul_le_mul_of_nonneg_right hy ht]
 unfold dOV bpx
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 all_goals linarith only[hh,hu,hy]
end aaa.Trace
end
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
/-- Persistence on a curve forced by a cut on the derivative graph. -/
def bpn(δ₁:ℕ)(B₀:Box Coord)(j₀:K→ Coord→E)(l s v₀:ℕ)
  (d:Derivation ℤ E E)(b:f.bom)(ι:K →+* E)(u:E)(n:ℕ)(r:bon):Prop:=
 ∀(R:boo.boj E) (G:Ideal (MvPolynomial Coord E)) (T:Finset K),
  boo.Data R (s/2) ((v₀+1)/2) →
  G.IsPrime→dim G=2→ boo.sep R∉G →
  (∀Q,Q.IsPrime→ boo.base Q=G →
   boo.Room B₀ l Q (boo.sep R) (boo.num d R) (boo.last R)→ ∃q r,Nonempty (boo.boP.dOp B₀ l Q q r δ₁)) →
  (∀z∈T,j₀ z∈zeroLocus E G) →
  (∀z∈T,eval (j₀ z) (boo.sep R)≠0) →
  (∀z∈T,(boo.bos d R).Regular d (j₀ z)) →
  afR f ι u d j₀ T 3 n →
  (boo.bos d R).bpv d b ι u n r.x∉G →
  ¬ Cap (load G T j₀ (fun _=>1)) 2 (((Trace.dOV δ₁ r.agK)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2) →
  ∃D,G≤D∧Trace B₀ D (agn D T j₀) j₀ l s v₀ 37500 ∧
   af1 ((boo.bos d R).differential d) D (540*(r.x-18880))
    ((boo.bos d R).bpv d b ι u n r.x)
end aaa
end
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reduced. -/
noncomputable section
namespace aaa.boo
open MvPolynomial Finset Filter Module abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {D A F:Poly E}{R:boj E}{P Q:Ideal (Ext E)}{g:Ext E}
 {x:J→E}{s v e l i t n N:ℕ}{B:Box J}
 {T:Finset K}{j:K→J→E}{r:bon}
 {f:Family}{b:f.bom}{ι:K →+* E}{u:E}
theorem ayZ(he:eqn D A∈Q)(hd:∀z∈T,eval (j z) D≠0):
  load Q T (dO1 D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,dO5 he (hd z hz)]
theorem graph_inj(D A:Poly E)(hj:Set.InjOn j (T:Set K)):
  Set.InjOn (dO1 D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem dO2
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0)(ht:0<t)(hn:0<N)
  (hf:F∈afE x t)(A:Poly E):
  g∈Q⊔afE (dO1 D A x) (t*N):=by
 let y:=dO1 D A x
 let I:=Q⊔afE y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply dO0
  change F^N∈afE x (t*N)
  rw[anC,pow_mul]
  rw[anC] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,dOZ]
  exact pow_ne_zero _ hv
 refine dOS (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem dO3(hp:Q.IsPrime)(hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem dO4(he:eqn (sep R) (num d R)∈Q)
  (hs:af0 B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t)(hf:∀z∈T,F∈afE (j z) t):
  ∃g,(aeX B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔afE (dO1 (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=dPa B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>dO2 hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply dO3 (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
variable{S₀:ℕ}
theorem dOU{δ₁:ℕ}(hl:0<l){x y:ℚ}(hx:0≤x)(hy:y≤(64013+380*(δ₁:ℚ))*x):
  (76081/(500*l:ℚ))*(S₀/(500*l:ℚ))*y≤(Trace.dOV δ₁ S₀)/(l:ℚ)^2*x:=by
 unfold Trace.dOV
 field_simp
 linarith only[mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℚ) S₀)]
theorem dOT(hl:0<l){x y:ℚ}(hx:0≤x)(hy:251*x≤y):
  37500/(l:ℚ)*x≤76081/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem dO7(hl:0<l)(ht:n+1≤S₀*t):
  (76081/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((76081/(500*l:ℚ))*(S₀/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤S₀*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem dO6(hl:0<l)(ht:n+1≤76081*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(76081/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤76081*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem dOW{δ₁:ℕ}(hr:∃q r,Nonempty (boP.dOp B l Q q r δ₁))(hs:af0 B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (h:Room B l Q (sep R) (num d R) (last R))(hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2)(hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)(hne:F∉base Q)
  (ht:0<t)(ht':n+1≤S₀*t)(hf:∀z∈T,F∈afE (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   (((Trace.dOV δ₁ S₀)/(l:ℚ)^2)*coeff (B.aeX E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((76081/(500*l:ℚ))*coeff (aeX B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 obtain⟨q,r,⟨aMW⟩⟩:=hr
 have hu:aeR (aeX B hl R) Q T (dO1 (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (76081/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=dO4 he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (apf hg) hg' (by positivity) (dO7 hl ht')
 rw[ayZ he hD] at hc
 exact hex (af5 hc (fun _=>le_rfl) (dOU hl (amq hd.le) (boP.upper h aMW hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force(hs:af0 B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((76081/(500*l:ℚ))*coeff (aeX B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F)(ht:0<t)
  (ht':n+1≤76081*t)(hf:∀z∈T,F∈afE (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=dO4 he hs hs' hv hD hh ht hf
 have hc:=ao1 (v:=fun _=>t*(500*l)*1) (graph_inj _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (apf hg) (fun z hz=>by simpa using hg' z hz)
 rw[api (w:=fun _=>1)] at hc
 apply hex
 refine aoX hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (dO6 hl ht') (amq hd.le)
theorem dO9(hs:af0 B l s v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((76081/(500*l:ℚ))*coeff (aeX B hs.pos R) Q 1)):
  Trace B (base Q) (agn (base Q) T j) j l s v 37500:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:agn Q T (dO1 (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=agr.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,dOZ] at hv
   exact hv
  apply hex
  rw[←agp Q,hm]
  exact agq hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(dOX hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono ago,fun z hz=>(agr.mp hz).2,?_⟩
 rw[agp]
 intro hx
 apply hex
 rw[ayZ he hD]
 exact af5 hx (fun _=>le_rfl)
  (dOT hl (amq hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem bpd{δ₁:ℕ}(hs:af0 B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨84≤v)
  (hr:r.Valid b.d)(hmax:r.agK≤75541)(hn:2*r.x≤n):
  bpn δ₁ B j l s v d b ι u n r:=by
 intro R G T hdata hp hd hsep hrel _hsite hD hreg hj hcheck hex
 obtain⟨Q,hq,hbase,he⟩:=dOY hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(dOX hq he hsep).symm.trans hd
 have hh:=agE hs hs' hv hdata hsep he
 have ht:0<r.x-18880:=by
  obtain⟨_,hx,_⟩:=hr.aay
  omega
 have ad3:r.wt b.d+1≤r.agK*(r.x-18880):=hr.af7.1
 have hcost':=ad3.trans (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18880:ℕ)=δ at ht ad3 hcost' ⊢
 have hvan:=hj.bpv hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  dOW (hrel Q hq hbase hh) hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht ad3 hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,dO9 hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.dO8 d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.agM (hreg z hz).acz _).agJ (hvan z hz) _ i hi
end aaa.boo
end
end UnitQuinticCut
end
section
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Adapted from the 71.18 proof to the 71.19 graph and fee limits. -/
section UnitQuinticSurface
noncomputable section
namespace aaa.boo
open MvPolynomial abk.Geometry
theorem bpw{E:Type} [Field E](d:Derivation ℤ E E)(R:boj E):
  Normal d (bos d R):=by
 change deriv d R (sep R*sep R)=(sep R*sep R)*(vel d R (sep R)+vel d R (sep R))
 rw[aDU,Derivation.leibniz]
 simp only[smul_eq_mul]
 ring
end aaa.boo
end
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:aeH E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem afQ.dQv(h:afQ B P T j s v l a 18000)(hs:af0 B l s v)
  (hu:s≤630)(hM:M.Small B.S s)(hN:N.Small B.S 630)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.avy _) (t:=1) (by decide) ?_ ?_
  · have h₀:=acP (hN.denom.mul (hM.acz i))
    have h₁:=acP (hM.denom.mul (hN.acz i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[afF,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).acz,(hn z hz).acz,
   mul_left_comm,sub_self]
 intro A
 unfold aeH.differential
 rw[aeJ,aeJ,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end aaa
end
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.dPw[CharP E 2130706433]
  {δ₁ g:ℕ}(hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  (hbudget:boo.boP.aCO B₀ G T j₀ l s v₀ δ₁ d)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=62∨v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)(anE:v₀<76→s≤547)
  (modeFee:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨(315≤ s∧141≤v₀))
  (graph:bpn δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 18000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤316)(hw:w₀≤145)
  {A₀:boo.boj E}(hdata:boo.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(boo.bos d A₀).Small B₀.S s)(h₂:(boo.bos d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(boo.bos d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:abo Fin.val 235 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤316)(ha₁:w₁≤145)
  (hRk:aeU k R)(hUk:aeU k U∨U∣R)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.bpx g)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.anE;omega
 let M:=boo.bos d A₀
 have hM:Normal d M:=boo.bpw d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (boo.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (boo.sep A₀*boo.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(agF d R).Small B₀.S 630:=by
  rw[he.first];exact hLaw.first (by decide) (by omega)
 have hs₂:(agF d R).Small B₀.T 285:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.dQb he (p:=2130706433) (by decide) (by decide)
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.dQv he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.agd
  apply agq hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.agI y hy _ h')
 have hsG:(agF d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.agI y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:boo.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.agI y hy _ he')
 have hcheck:(agF d R).bpv d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:dP3 G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (fun I hI hi hgen _=>axv hU
    (bpy hI hi hgen hU' hR hR' hRk hUk) hV (hgen _ hmem hVk))
 obtain⟨hb₂,hx,_⟩:=hr.aay
 have hnc:M.bpv d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.bpp hh.prime (le_refl _) hmG hsG ht (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (aaa.agH d R)
   (show M.value=(agF d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.dQf hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hsv hs hb' hw (by omega) modeFee hV hVd hVw hU' hmem
 have hgd:affineDegree G≤170640:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:316*540≤170640)
 have extra (h:v₀<76):s≤547∧affineDegree G≤148500:=by
  refine⟨anE h,(bpu hh.dim_eq hU hU' hV hmem).trans ?_⟩
  have small:U.totalDegree≤275:=by have:=anE h;exact hu.agv.trans (by omega)
  exact_mod_cast (Nat.mul_le_mul small hVd).trans (by decide:275*540≤148500)
 have hpd:=aoT (hdeg.trans_lt (by decide:316<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (bpc (l:=l) hplain hcharge hc hmax hr.anl).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hrel:=hbudget A₀ hdata hm
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
  (fun z hz=>hh.agI z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.dP9 hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd extra
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end aaa
end
end UnitQuinticSurface
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Pay the entire sample set on one prime surface. The graph driver,
the scalar reconstruction polynomial and the distinguished prime factor
can be chosen independently. -/
theorem afR.dOK
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  (hoff:boo.boP.aai B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤316)(hw:w₀≤145)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:abo Fin.val 235 V)
  (hVm:V∈G)(hUk:aeU k U∨U∣R)(hVk:aeU k V)
  (modeFee:(2*(b₀-1)≤ s∧2*(w₀-3)+1≤v₀)∨(315≤ s∧141≤v₀))
  (hcur:aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l))
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤316)(ha₁:w₁≤145)(hRk:aeU k R)
  (hdata:boo.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(boo.bos d A₀).Small B₀.S s)(h₂:(boo.bos d A₀).Small B₀.T v₀)
  (hL:L∉G)(hcostL:af2 B₀ s v₀ L 2)
  (hreg:∀z∈T,eval (j₀ z) L≠0 →
   eval (j₀ z) (pderiv 3 R)≠0∧(boo.bos d A₀).Regular d (j₀ z)):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤118093:=by have:=hr.anE;omega
 obtain⟨ad3,_,hend⟩:=Trace.bpc (l:=l) hplain hcharge hc hmax hr.anl
 let C₀:=(r.c+1:ℚ)/l
 let A₁:=C₀*(18000/l)
 let M₀:=coeff (B₀.aeX E) G 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 let S₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆T:=filter_subset _ _
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load G S₀ j₀ (fun _=>1)) 2 (A₁*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hheavy:afQ B₀ G S₀ j₀ s v₀ l C₀ 18000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₁,M₀] using hex⟩
 exact Trace.dPw hplain hcharge (hoff S₀ hS hheavy) (hjet.sub hS (le_refl 3))
  he hι hd' hchar hr hn hn' hmax hl h3 ha hsv hs (Or.inr hv) hs' (by omega) modeFee
  (boo.bpd he (by omega) (Or.inr hv) hr hmax (by omega))
  hheavy hU hU' hi hu hb' hw hdata h₁ h₂
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hn=>by rw[←aeval_eq_eval];exact hz z (hS hn) V hVm) hR hR'
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hLaw hb₁ ha₁ hRk hUk hVk
end aaa
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
/-- A separable law provides the graph, the curve charge and the
reconstruction polynomial at once. -/
theorem afR.dPr
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  (hoff:boo.boP.aai B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤316)(hw:w₀≤145)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤540)(hVw:abo Fin.val 235 V)
  (hVm:V∈G)(hUk:aeU k U)(hVk:aeU k V)
  (hu':pderiv 3 U∉G)(hord:2*(b₀-1)≤ s)(hidx:2*(w₀-3)+1≤v₀):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc':=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcur:aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=
  (hjet.boq hu hi (by omega:b₀<2130706433) he hord hidx hr (by omega) (by omega)).restrict
   (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hU'))
 refine afR.dOK hplain hcharge hoff hjet he hι hd' hchar hr hn hn' hmax hl h3 ha hsv
  hs hv hs' hprime hdim hz hU hU' hi hu hb' hw hV hVd hVw hVm (Or.inl hUk) hVk (Or.inl ⟨hord,hidx⟩)
  hcur hU' hu' hu hb' hw hUk (boo.boE hu hord hidx (by omega) (Or.inr hv)) ?_ ?_
  hu' ⟨?_,?_⟩ ?_
 · rw[he.first,boo.boG];exact hu.first he.agv hord
 · rw[he.second,boo.boG];exact hu.second hidx
 · rw[he.first];exact((abo.acJ hu.agv).pd 3).mono (by omega)
 · rw[he.second];exact(hu.index.pd 3).mono (by omega)
 rw[boo.boG]
 exact fun z ht hx=>⟨hx,(hjet.aeW z ht).agj
   (by rw[←aeval_eq_eval];exact hz z ht U hU') hx⟩
end aaa
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Price the surface with an arbitrary separable short equation. Its
prime factor on the surface need not itself have a given height bound. -/
theorem afR.dOL
  (hplain:118093*18002≤g)
  (hcharge:75521*76061*(64013+380*δ₁)+250000*21000000≤250000*g∧δ₁≤330)
  (hoff:boo.boP.aai B₀ G T j₀ l s v₀ δ₁ d ((r.c+1:ℚ)/l))
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)(hl:l≤22000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hsv:v₀≤ s)(hs:188≤ s)(hv:v₀=76∨v₀=84∨84≤v₀)(hs':s≤630)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (haux:∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V)
  (hu:Law R 3 b₁ w₁)(hb':b₁≤316)(hw:w₁≤145)
  (hR:R∈G)(hRk:aeU k R)
  (hu':pderiv 3 R∉G)(hord:2*(b₁-1)≤ s)(hidx:2*(w₁-3)+1≤v₀):
  Cap (load G T j₀ (fun _=>1)) 2 (((g:ℚ)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 obtain⟨U,hU',hU,hdiv,_,hi,hshort⟩:=hu.boW hprime hR hu'
 obtain⟨V,hVm,hV,hVd,hVw,hVk⟩:=haux U hU
 have hc':=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hcur:aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=
  (hjet.boq hshort hi (by omega:b₁<2130706433) he hord hidx hr (by omega) (by omega)).restrict
   (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hU'))
 refine afR.dOK hplain hcharge hoff hjet he hι hd' hchar hr hn hn' hmax hl h3 ha hsv
  hs hv hs' hprime hdim hz hU hU' hi hshort hb' hw hV hVd hVw hVm (Or.inr hdiv) hVk
  (Or.inl ⟨hord,hidx⟩) hcur hR hu' hu hb' hw hRk
  (boo.boE hu hord hidx (by omega) (Or.inr hv)) ?_ ?_ hu' ⟨?_,?_⟩ ?_
 · rw[he.first,boo.boG];exact hu.first he.agv hord
 · rw[he.second,boo.boG];exact hu.second hidx
 · rw[he.first];exact((abo.acJ hu.agv).pd 3).mono (by omega)
 · rw[he.second];exact(hu.index.pd 3).mono (by omega)
 rw[boo.boG]
 exact fun z ht hx=>⟨hx,(hjet.aeW z ht).agj
   (by rw[←aeval_eq_eval];exact hz z ht R hR) hx⟩
end aaa
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
/-- Build the geometric input once for the initial chart and all later
fallback charts on the same prime surface. -/
theorem afR.dPc
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541)
  (hprime:G.IsPrime)(hdim:dim G=2)(hz:∀z∈T,j₀ z∈zeroLocus E G)
  (haux:∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V):
  boo.boP.dOD k G T j₀ d r:=by
 refine⟨hdim,?_⟩
 rintro B l s v g δ a w ⟨he,hl,h3,hvs,hs,hv,hu⟩ ⟨hplain,hcharge⟩
  ⟨R,hr',hR,hR',hk⟩ ⟨h₁,h₂,h₃,h₄⟩ hoff
 exact afR.dOL hplain hcharge hoff hjet he hι hd' hchar hr hn hn' hmax hl h3
  ((Nat.mul_le_mul_left l hvs).trans he.horizontal) hvs hs hv hu hprime hdim hz haux
  hr' h₁ h₂ hR hk hR' h₃ h₄
end aaa
end
end
end
