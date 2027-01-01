import ProximityPrize.SubmissionLower.BrRCost18
import ProximityPrize.SubmissionLower.BrStation18
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial Banner Contact
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {f:Polynomial Φ} [Fact (Irreducible f)]
 {ψ:MvPolynomial (Fin 3) (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (RootBase E f)}
 {A W d j a w:ℕ}
private def inject3R(x:Shape3):Shape:=Finsupp.equivFunOnFinite.symm ![x 0,x 1,x 2,0]
private theorem image3R(hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))(x:Shape3):
  ψ (monomial x 1)=algebraMap Φ (AdjoinRoot f) (φ (monomial (inject3R x) 1)):=by
 rw[monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (fun i=>pow_zero _),
   Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]
 simp only[map_one,one_mul,map_prod,map_pow,hψ]
 simp only[Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
 change _=_*(_*(_*(_^0)))
 rw[pow_zero,mul_one]
 rfl
private theorem member3R{t:ℕ}(ht:w≤2*t){x:Shape3}(hx:x∈slab3 a w):
  φ (monomial (inject3R x) 1)∈Angle18.tailView φ a w (t+1):=by
 refine⟨monomial (inject3R x) 1,?_,rfl⟩
 apply(monomial_mem_restrictSupport _).mpr
 left
 apply Angle18.strip_mem.mpr
 rw[deg_eq,ord_eq,Angle18.tail_eq]
 obtain⟨hd,hw⟩:=slab3_iff.mp hx
 rw[(summary3 x).1] at hd
 rw[(summary3 x).2] at hw
 change x 0+x 1+x 2+0≤a∧x 1+2*x 2+3*0≤w∧x 2+2*0<t+1
 omega
theorem threeR{ν:ℕ}(ht:W<2*ν)
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0)(hp:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤weightedTotalDegree Fin.val F)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→Φ),
   (∀i,v i∈Angle18.tailView φ (6*A*n) (6*W*n) (6*ν*n+1)) ∧
   LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=slabGrowth hp hF hd hj hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=hC n
 refine⟨r,fun i=>φ (monomial (inject3R (v i)) 1),fun i=>member3R (by nlinarith) (hv i),?_,hr⟩
 simp only[image3R hψ] at hi
 exact hi
end Aster71.Plane.BM18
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
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
theorem vR_positive(hu:6≤u)(ha:45000≤A)(hp:15000<ν):
  0<volumeR b u A 30000 ν:=by
 let h:=2*30000-3*ν
 have hh:h≤15000:=by dsimp[h];omega
 have ht:(u-6)*(18*A-6*30000)+(3*b+18-4*u)*h≤u*(18*A)+(3*b)*15000:=
  Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) hh)
 have hl:=Nat.mul_le_mul (Nat.pow_le_pow_left hh 2) ht
 apply Nat.sub_pos_of_lt
 rw[volume,Nat.lt_sub_iff_add_lt]
 change h^2*_+_<_
 nlinarith only[hl,Nat.mul_le_mul_left u ha,hu,Nat.zero_le b]
theorem gain_cover(ha:45000≤A):gain 5 2 A 30000≤gain 2 4 A 30000:=by
 unfold gain
 omega
theorem costPointR(hu:6≤u)
  (h:LimitR b u 5 2 m a w t r∨LimitR b u 2 4 m a w t r)
  (hp:15000<ν)(hq:ν<20000):r≤ singleR b u a w t m ν:=by
 let A:=auxR b u a w t m ν
 have ha:45000≤A:=by dsimp[A,auxR];omega
 have hv:=vR_positive (b:=b) hu ha hp
 have h₀:216*r*volumeR b u A 30000 ν^2≤(dueR b u a w t m A 30000 ν)^3:=by
  rcases h with h | h
  · exact h A 30000 ν (by decide) (by omega) (by omega) (by omega)
  refine le_trans (h A 30000 ν (by decide) (by omega) (by omega) (by omega)) ?_
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left m (gain_cover ha)) _) _
 apply(Nat.le_div_iff_mul_le (show 0<216*volumeR b u A 30000 ν^2 by positivity)).mpr
 convert h₀ using 1
 ring
theorem costR(hu:6≤u)
  (h:LimitR b u 5 2 m a w t r∨LimitR b u 2 4 m a w t r):r≤cutR b u a w t m:=by
 unfold cutR
 repeat' apply le_min
 all_goals exact costPointR hu h (by decide) (by decide)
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
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
abbrev rowsR(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (f:Φ[X]) (a w t:ℕ):=
 finrank E (leader (faceR φ a w t) f)
theorem stretchPowR{z:Φ}(hz:z≠0)(hf:f≠0)(hB:Within (faceR φ d d d) (f*C z))
  (hS:Stretch (faceR φ a w t) f r)(m:ℕ):
  Stretch (faceR φ (d*m+a) (d*m+w) (d*m+t)) (f^m) (m*r):=by
 induction m with
 | zero=>
  refine⟨Fin 0,inferInstance,fun _=>0,by simp,?_,?_⟩
  · intro N c h i;exact Fin.elim0 i
  intro i;exact Fin.elim0 i
 | succ m ih=>
  obtain⟨ι,hι,P,hc,hp,hq⟩:=hS
  obtain⟨κ,hκ,G,hn,hg,hv⟩:=ih
  refine⟨ι ⊕ κ,inferInstance,_,?_,free_step hz hf hp hg,?_⟩
  · rw[Fintype.card_sum,hc,hn,Nat.succ_mul,add_comm]
  rintro (i|i)
  · intro j
    exact faceR_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hq i j)
  · change Within (faceR φ (d*(m+1)+a) (d*(m+1)+w) (d*(m+1)+t)) ((f*C z)*G i)
    rw[Nat.mul_succ,Nat.add_comm (d*m),Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    exact hB.mult (hv i) faceR_mult
open Plane.BM18
theorem stretchRootR[Fact (Irreducible f)]{v:Fin r→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)))
  (hv:∀i,v i∈faceR φ a w t):Stretch (faceR φ a w t) f r:=by
 refine⟨Fin r,inferInstance,_,Fintype.card_fin r,free_root ht hi,?_⟩
 intro i n
 rw[coeff_C]
 split
 · exact hv _
 exact Submodule.zero_mem _
theorem stretchLossR[hI:Fact (Irreducible f)]{z:Φ}(hz:z≠0)
  (hz':Within (face φ c c) (f*C z))(hW:0<W)(hA:W<A)(hν:0<ν)
  (ht:Transcendental E (AdjoinRoot.root f))
  {v:Fin r→Φ}(hv:∀i,v i∈faceR φ (6*A*n) (6*W*n) (6*ν*n))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  rowsR φ (f^m) (6*A*(n+c*m)+a) (6*W*(n+c*m)+w) (6*ν*(n+c*m)+t)+m*r ≤
   sizeR φ (6*A*(n+c*m)+a) (6*W*(n+c*m)+w) (6*ν*(n+c*m)+t):=by
 have hi':=stretchPowR hz hI.out.ne_zero (fun i=>face_inR (hz' i)) (stretchRootR ht hi hv) m
 exact(hi'.mono (faceR_mono (spaceShift (hW.trans hA) rfl) (spaceShift hW rfl) (spaceShift hν rfl))).bound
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
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
theorem rows_mulR(hp:principal φ H)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0):
  27*rowsR φ f a w t*sizeR φ b u v^2 ≤
   (rowsR φ f (b+(a+3)) (u+(w+3)) (v+(t+2))-sizeR φ b u v)^3:=by
 by_cases hz:leader (faceR φ a w t) f= ⊥
 · have hzero:rowsR φ f a w t=0:=by unfold rowsR;rw[hz,finrank_bot]
   rw[hzero,mul_zero,zero_mul]
   exact Nat.zero_le _
 apply three hp hx hs hz faceR_ne
 · intro y hy
   obtain⟨P,h,_⟩:=open_faceR (leader_le hy)
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=open_faceR hy
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=open_faceR (leader_le hy)
   exact⟨P,h⟩
 intro y hy z hz' P hd hw
 have h₁:=leader_product faceR_mult hy hz'
 have h₂:=leader_product faceR_mult h₁ (boxedR (φ:=φ) hd hw (small_width hw))
 rwa[Nat.add_comm a b,Nat.add_assoc,Nat.add_comm w u,Nat.add_assoc u,Nat.add_comm t v,Nat.add_assoc v] at h₂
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
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
def MassR(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(H:MvPolynomial (Fin 4) E):Prop:=
 ∀(A W R a w r:ℕ),0<W→ W<A→ W<2*R→3*R<2*W→w≤a→3*r≤2*w →
  ∃C:ℕ, ∀n:ℕ,
   volumeR H.totalDegree (idx H) A W R*n^3≤ sizeR φ (6*A*n) (6*W*n) (6*R*n)+C*(n+1)^2 ∧
   2*sizeR φ (6*A*n+a) (6*W*n+w) (6*R*n+r)≤2*sizeR φ (6*A*n) (6*W*n) (6*R*n) +
    slopeR H.totalDegree (idx H) A W R a w r*n^2+C*(n+1)
variable[Fact (Irreducible f)]{ψ:MvPolynomial (Fin 3) (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (RootBase E f)}
theorem limit_rowsR(hG:MassR φ H)(hw:w≤a)(hr:3*t≤2*w)
  (hp:principal φ H)(hn:H≠0)(hφ:Fractions φ.toRingHom)
  (hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (ht:Transcendental E (AdjoinRoot.root f))
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (Plane.first φ i))
  (hF:F≠0)(hP:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤MvPolynomial.weightedTotalDegree Fin.val F):
  LimitR H.totalDegree (idx H) d j m a w t (rowsR φ (f^m) a w t):=by
 intro A W ν hW hA hν hν'
 obtain⟨z,hz,c,hz'⟩:=payDenom hφ f
 obtain⟨C,hC⟩:=hG A W ν (a+3) (w+3) (t+2) hW hA hν hν' (by omega) (by omega)
 obtain⟨D,hD⟩:=Plane.BM18.threeR hν hψ hF hP hd hj hW hA
 let Y₀:=slopeR H.totalDegree (idx H) A W ν (a+3) (w+3) (t+2)
 let s:=c*m
 refine cubic_limit (C:=C*(s+2)^2)
  (D:=Y₀*(2*s+s^2)+C*(s+2)+m*D*2) ?_
 intro n hn'
 obtain⟨r,v,hv,hi,hr⟩:=hD n
 obtain⟨hu,hl⟩:=hC (n+s)
 have h₁:=stretchLossR (t:=t+2) (m:=m) (a:=a+3) (w:=w+3) hz hz' hW hA (by omega:0<ν) ht hv hi
 have h₂:=rows_mulR (t:=t) (v:=6*ν*(n+s)) (a:=a) (w:=w) (b:=6*A*(n+s)) (u:=6*W*(n+s)) (f:=f^m) hp hx hs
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
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
open Plane Pool Gauge Deck
variable{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem stationaryR[Fact (Irreducible f)]
  (hG:MassR φ H)(hw:w≤a)(hr:3*t≤2*w)
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=2)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:17≤H.totalDegree)(hu:6≤ idx H)
  (hm:f.Monic)(hz:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rowsR φ (f^m) a w t≤cutR H.totalDegree (idx H) a w t m:=by
 let τ:=MvPolynomial.aeval (R:=RootBase E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=principal_exists hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (root_transcendental hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=wtLast F
 apply costR hu
 by_cases hg':F.degreeOf 2=1
 · have h₁:=degree_lower hp hf hn hd hg hm hz hi hτ hF hg'
   left
   exact limit_rowsR hG hw hr hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 right
 exact limit_rowsR hG hw hr hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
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
variable{A t ν:ℕ}
def graphBound(b:ℕ):=min 5 ((b+3)/4)
def dueTall(b u a w t m A W ν:ℕ):=
 slopeR b u A W ν (a+3) (w+3) (t+2)-m*gain (graphBound b) 2 A W
def auxTall(b u a w t m ν:ℕ):=
 let W:=30000
 let v:=volumeR b u W W ν
 let p:=dueTall b u a w t m W W ν
 let Δv:=volumeR b u (2*W) W ν-v
 let Δp:=dueTall b u a w t m (2*W) W ν-p
 W+max 15000 ((if Δp=0 then 0xde0b6b3a7640000 else 2*W*p/Δp)-3*W*v/Δv)
def singleTall(b u a w t m ν:ℕ):=
 let A:=auxTall b u a w t m ν
 (dueTall b u a w t m A 30000 ν)^3/(216*volumeR b u A 30000 ν^2)
def cutTall(b u a w t m:ℕ):=
 min (singleTall b u a w t m 15001) (min (singleTall b u a w t m 15500)
  (min (singleTall b u a w t m 16000) (min (singleTall b u a w t m 16500) (singleTall b u a w t m 17000))))
def dueTallF (b u a w t m A W ν : ℕ) : ℕ :=
 Nat.sub (slopeRF b u A W ν (Nat.add a 3) (Nat.add w 3) (Nat.add t 2)) (Nat.mul m (gainF (graphBound b) 2 A W))
def auxTallF (b u a w t m ν : ℕ) : ℕ :=
 bAtom (volumeRF b u 30000 30000 ν) fun v =>
 bAtom (dueTallF b u a w t m 30000 30000 ν) fun p =>
 bAtom (volumeRF b u 60000 30000 ν - v) fun Δv =>
 bAtom (dueTallF b u a w t m 60000 30000 ν - p) fun Δp =>
 Nat.add 30000 (maxF 15000 (Nat.sub (bif Nat.beq Δp 0 then 0xde0b6b3a7640000 else Nat.div (Nat.mul 60000 p) Δp) (Nat.div (Nat.mul 90000 v) Δv)))
def singleTallF (b u a w t m ν : ℕ) : ℕ :=
 bAtom (auxTallF b u a w t m ν) fun A =>
 bAtom (dueTallF b u a w t m A 30000 ν) fun d =>
 bAtom (volumeRF b u A 30000 ν) fun vol =>
 Nat.div (Nat.mul (Nat.mul d d) d) (Nat.mul 216 (Nat.mul vol vol))
def cutTallF (b u a w t m : ℕ) : ℕ :=
 minF (singleTallF b u a w t m 15001) (minF (singleTallF b u a w t m 15500)
  (minF (singleTallF b u a w t m 16000) (minF (singleTallF b u a w t m 16500) (singleTallF b u a w t m 17000))))
theorem dueTallF_eq (b u a w t m A W ν : ℕ) : dueTallF b u a w t m A W ν = dueTall b u a w t m A W ν := by
 unfold dueTallF dueTall; rw [slopeRF_eq, gainF_eq]; rfl
theorem auxTallF_eq (b u a w t m ν : ℕ) : auxTallF b u a w t m ν = auxTall b u a w t m ν := by
 have h (W v v2 p p2 : ℕ) :
   W + max 15000 ((bif Nat.beq (p2 - p) 0 then 0xde0b6b3a7640000 else 2 * W * p / (p2 - p)) - 3 * W * v / (v2 - v)) =
   W + max 15000 ((if p2 - p = 0 then 0xde0b6b3a7640000 else 2 * W * p / (p2 - p)) - 3 * W * v / (v2 - v)) := by
  generalize p2 - p = dp
  by_cases hdp : dp = 0
  · rw [Nat.beq_eq.mpr hdp, if_pos hdp]; rfl
  · have hb : Nat.beq dp 0 = false := by rw [Bool.eq_false_iff]; intro hx; exact hdp (Nat.beq_eq.mp hx)
    rw [hb, if_neg hdp]; rfl
 unfold auxTallF auxTall; dsimp only; repeat rw [bAtom_eq]
 rw [maxF_eq]
 rw [volumeRF_eq, volumeRF_eq, dueTallF_eq, dueTallF_eq]
 have h60 : (60000 : ℕ) = 2 * 30000 := by decide +kernel
 have h90 : (90000 : ℕ) = 3 * 30000 := by decide +kernel
 rw [h60, h90]
 exact h 30000 _ _ _ _
theorem singleTallF_eq (b u a w t m ν : ℕ) : singleTallF b u a w t m ν = singleTall b u a w t m ν := by
 unfold singleTallF singleTall; dsimp only; repeat rw [bAtom_eq]
 rw [auxTallF_eq, dueTallF_eq, volumeRF_eq]
 generalize auxTall b u a w t m ν = A
 generalize dueTall b u a w t m A 30000 ν = d
 generalize volumeR b u A 30000 ν = vol
 change (d * d * d) / (216 * (vol * vol)) = d ^ 3 / (216 * vol ^ 2)
 congr 1
 · ring
 · ring
theorem cutTallF_eq (b u a w t m : ℕ) : cutTallF b u a w t m = cutTall b u a w t m := by
 unfold cutTallF cutTall; simp only [minF_eq, singleTallF_eq]
theorem gain_degree(ha:45000≤A):gain (graphBound b) 2 A 30000≤gain 2 4 A 30000:=by
 unfold gain graphBound
 omega
theorem costPointTall(hu:6≤u)
  (h:LimitR b u (graphBound b) 2 m a w t r∨LimitR b u 2 4 m a w t r)
  (hp:15000<ν)(hq:ν<20000):r≤ singleTall b u a w t m ν:=by
 let A:=auxTall b u a w t m ν
 have ha:45000≤A:=by dsimp[A,auxTall];omega
 have hv:=vR_positive (b:=b) hu ha hp
 have h₀:216*r*volumeR b u A 30000 ν^2≤(dueTall b u a w t m A 30000 ν)^3:=by
  rcases h with h | h
  · exact h A 30000 ν (by decide) (by omega) (by omega) (by omega)
  refine le_trans (h A 30000 ν (by decide) (by omega) (by omega) (by omega)) ?_
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left m ((gain_degree (b:=b) ha))) _) _
 apply(Nat.le_div_iff_mul_le (show 0<216*volumeR b u A 30000 ν^2 by positivity)).mpr
 convert h₀ using 1
 ring
theorem costTall(hu:6≤u)
  (h:LimitR b u (graphBound b) 2 m a w t r∨LimitR b u 2 4 m a w t r):r≤cutTall b u a w t m:=by
 unfold cutTall
 repeat' apply le_min
 all_goals exact costPointTall hu h (by decide) (by decide)
theorem stationaryTall[Fact (Irreducible f)]
  (hG:MassR φ H)(hw:w≤a)(hr:3*t≤2*w)
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=2)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hu:6≤ idx H)
  (hm:f.Monic)(hz:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rowsR φ (f^m) a w t≤cutTall H.totalDegree (idx H) a w t m:=by
 let τ:=MvPolynomial.aeval (R:=RootBase E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=principal_exists hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (root_transcendental hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=wtLast F
 apply costTall hu
 by_cases hg':F.degreeOf 2=1
 · have h₁:=degree_lower hp hf hn hd hg hm hz hi hτ hF hg'
   left
   unfold graphBound
   exact limit_rowsR hG hw hr hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
 have h₂:=MvPolynomial.degreeOf_le_totalDegree F 2
 right
 exact limit_rowsR hG hw hr hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem cut_boundTall[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=2)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤64)(hu:6≤ idx H)(hu':idx H≤18)
  (hug:idx H≤H.totalDegree)(hR:Angle18.width H=4)(hr:3*r≤2*w)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤Angle18.roof φ l a w (r+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.Guarded E δ P k):
  finrank E V≤(l-k)*cutTall H.totalDegree (idx H) a w r (k+1):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 have hv₁:V≤roof φ l a w (w+1):=hv.trans (palette_mono le_rfl face_fromR)
 have hG:MassR φ H:=growthR hp (fun h=>hn (by rw[h,map_zero,map_zero])) hu hug hu' hR
 have hl' (P) (hP:P∈V):natDegree P≤l:=(mem_palette.mp (hv hP)).1
 by_cases hv':∃P∈V,P≠0
 · obtain⟨P,hP,hz,hdiv⟩:=common hk (show l<2130706433 by omega) hl' hv'
   have hu':=hbad P hP hz
   unfold Guarded at hu'
   push Not at hu'
   obtain⟨f,hf',he,hm,i,hi⟩:=hu'
   obtain⟨hir,hm',_⟩:=good hz hf'
   letI:Fact (Irreducible f):=⟨hir⟩
   have hd':δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
   have ht':Transcendental (base φ 2) (f.coeff i):=fun ha'=>
    hi (constant_of_fixed hp hf hn hd (by omega:H.totalDegree<2130706433)
     (ribbon_total hf hz hf' (hv₁ hP) i) (copies_pos hf') (by nlinarith) ha' hd')
   have ht₂:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    have h₀:0<f.natDegree:=Irreducible.natDegree_pos hir
    nlinarith
   refine(leader_narrow (Q:=faceR φ a w r) ht₂ hl' (hdiv f hf' hm)
    (fun P hP=>(mem_palette.mp (hv hP)).2)).trans (Nat.mul_le_mul_left _ ?_)
   exact stationaryTall hG ha hr hp hf hn hd hg hx hs hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end Aster71.Banner.Brunn18
end
end
