import ProximityPrize.SubmissionLower.BrCut18
import ProximityPrize.SubmissionLower.BMDegree18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.BM18
variable{x:Fin 4→E}{A W j n c:ℕ}
variable[Fact (Irreducible f)]{ψ:MvPolynomial (Fin 3) (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (RootBase E f)}
theorem limit_rows(hp:principal φ H)(hn:H≠0)(hφ:Fractions φ.toRingHom)
  (hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (ht:Transcendental E (AdjoinRoot.root f))
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (Plane.first φ i))
  (hF:F≠0)(hP:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤MvPolynomial.weightedTotalDegree Fin.val F):
  Limit H.totalDegree (idx H) d j m a w (rows φ (f^m) a w):=by
 intro A W hW hA
 obtain⟨z,hz,c,hz'⟩:=payDenom hφ f
 obtain⟨C,hC⟩:=growth hp hn A W (a+3) (w+3) hW hA
 obtain⟨D,hD⟩:=Plane.BM18.three hψ hF hP hd hj hW hA
 let Y₀:=slope H.totalDegree (idx H) A W (a+3) (w+3)
 let t:=c*m
 refine cubic_limit (C:=C*(t+2)^2)
  (D:=Y₀*(2*t+t^2)+C*(t+2)+m*D*2) ?_
 intro n hn'
 obtain⟨r,v,hv,hi,hr⟩:=hD n
 obtain⟨hu,hl⟩:=hC (n+t)
 have h₁:=stretchLoss (m:=m) (a:=a+3) (w:=w+3) hz hz' hW hA ht hv hi
 have h₂:=rows_mul (a:=a) (w:=w) (b:=6*A*(n+t)) (u:=6*W*(n+t)) (f:=f^m) hp hx hs
 exact scale_join hn' hu hl hr h₁ h₂
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.BM18 Pool Gauge Deck
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem wtLast{K:Type} [Field K](F:MvPolynomial (Fin 3) K):
  2*F.degreeOf 2≤MvPolynomial.weightedTotalDegree Fin.val F:=by
 rw[mul_comm,←Nat.le_div_iff_mul_le (by decide:0<2)]
 refine MvPolynomial.degreeOf_le_iff.mpr fun t ht=> ?_
 have h:Finsupp.weight Fin.val t≤MvPolynomial.weightedTotalDegree Fin.val F:=
  Finset.le_sup (f:=Finsupp.weight Fin.val) ht
 rw[(summary3 t).2] at h
 omega
theorem stationary[Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=2)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:17≤H.totalDegree)(hu:0< idx H)
  (hm:f.Monic)(hz:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤cut H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=RootBase E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=principal_exists hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (root_transcendental hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=wtLast F
 by_cases hg':F.degreeOf 2=1
 · have h₁:=degree_lower hp hf hn hd hg hm hz hi hτ hF hg'
   refine le_max_of_le_left (Limit.cost ?_ hu)
   exact limit_rows hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 refine le_max_of_le_right (Limit.cost ?_ hu)
 exact limit_rows hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
end Aster71.Banner.Brunn18
end
end
