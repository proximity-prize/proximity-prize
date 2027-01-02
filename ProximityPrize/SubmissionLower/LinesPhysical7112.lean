import ProximityPrize.SubmissionLower.RevisedNorth046
import ProximityPrize.SubmissionLower.FareBook2
import ProximityPrize.SubmissionLower.FareBook3
import ProximityPrize.SubmissionLower.AxisBook4
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace ahk.avW
open dRo.dTh (bdH)
theorem ghT{C:Ideal bdH}(h:ghP.aae.Core C):a6I.aae.Core C:=
 ⟨h.isPrime,h.myJ,h.myI,h.myK,h.deg_pos,h.myH⟩
end ahk.avW
end
/- IrisPhysicalHeight -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry a6I.aae
open dRo.dTh (dVZ bdH gdz)
open bd8.dTf (dTg geX gfy ggl)
open MvPolynomial (aeval restrictSupport)
open ahk.Height
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
local instance:Infinite dVZ:=
 Infinite.of_injective (algebraMap (Polynomial a6C.L) dVZ)
  (IsFractionRing.injective (Polynomial a6C.L) dVZ)
theorem m6z{I:Ideal bdH}{H:ℕ}(h:gfy I (1,0,0,0)≤H):
  m6b I 0 H:=by
 intro D hC
 rw[aj0.ggV hC (by unfold geX;decide) (by decide)] at h
 unfold aj0.weight aj0.pole at h
 rw[←gfh.mz1 hC m6j]
 exact_mod_cast h
theorem dcu.m6x(h:dcu Ω y S)(c:Chart J g y)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:amg V)(ht:y 0∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):m6b (curve y) 0 H:=by
 apply m6z
 apply LE.le.trans _ hle
 apply h.cap c (by unfold geX;decide) hv
 apply ghS
 rw[m6j]
 rintro d (rfl|hd)
 · simp only[MvPolynomial.monomial_zero',map_one]
   exact⟨1,hv.1,map_one g⟩
 · rw[Set.mem_singleton_iff] at hd
   rw[hd,←MvPolynomial.X,MvPolynomial.aeval_X]
   exact ht
end ahk.avW
end
/- IrisPhysicalPlaces -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule dRo.dTh a6I.aae
open a6C (L)
open ge2 ge3 ge0 gfs gfh
open geU (gft toPoly3Z_X_lt)
variable{C:Ideal bdH}{a d:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
abbrev m6a(hC:Witness C a):=ge4 L (ge1 C hC)
def m6R(hC:Witness C a):m6a hC ≃+* (Poly3Z ⧸ C.map toPoly3Z):=
 (toFX L (ge1 C hC)).symm.trans (ge1.ringEquivQuot C hC)
theorem m6S(hC:Witness C a)(r:dVZ):
  m6R hC (algebraMap (RatFunc L) (m6a hC) (gft r)) =
   algebraMap gdz (Poly3Z ⧸ C.map toPoly3Z) (algebraMap dVZ gdz r):=by
 rw[←mzv]
 change ge1.ringEquivQuot C hC (ge1.gfI C hC (MvPolynomial.C r))=_
 rw[ge1.mzA]
 rfl
theorem m6T(hC:Witness C a)(i:Fin 3):
  m6R hC (gfC hC (MvPolynomial.X i.castSucc)) =
   Ideal.Quotient.mk _ (MvPolynomial.X i):=by
 change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc))=_
 rw[toPoly3Z_X_lt]
variable{E:Type*} [Field E][Algebra gdz E][Algebra dVZ E]
variable[IsScalarTower dVZ gdz E]{y:Fin 3→E}
variable(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d)
def m6h:m6a hc ≃ₐ[RatFunc L] m6a hd where
 __:=((m6R hc).trans (m6N y).toRingEquiv).trans (m6R hd).symm
 commutes' r:=by
  obtain⟨u,rfl⟩:=gft.surjective r
  apply(m6R hd).injective
  change m6R hd ((m6R hd).symm (m6N y (m6R hc (algebraMap (RatFunc L) (m6a hc) (gft u)))))=_
  rw[RingEquiv.apply_symm_apply,m6S,m6S,AlgEquiv.commutes]
theorem m6i:
  m6h hc hd (gfC hc (MvPolynomial.X 1))=gfC hd (MvPolynomial.X 0):=by
 apply(m6R hd).injective
 change m6R hd ((m6R hd).symm (m6N y
  (m6R hc (gfC hc (MvPolynomial.X (Fin.castSucc 1)))))) =
   m6R hd (gfC hd (MvPolynomial.X (Fin.castSucc 0)))
 rw[RingEquiv.apply_symm_apply,m6T,m6T,m6O,
  MvPolynomial.rename_X]
 rfl
end ahk.avW
end
/- IrisPhysicalPole -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule dRo.dTh a6I.aae
open a6C (L)
open ge2 ge3 ge0 gfs gfh
variable{C:Ideal bdH}{a d:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
def m6K(hc:Witness C a)(i:Fin 4):=
 mzY hc ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
theorem m6L(hc:Witness C a)(i:Fin 4)(v:Place (RatFunc L) (m6a hc)):
  m6K hc i v =
   ((max 0 (-Place.ord (RatFunc L) (m6a hc) v (gfC hc (MvPolynomial.X i)))).toNat:ℤ):=by
 classical
 let S:=({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
 have hs:S.toFinite.toFinset={0,Finsupp.single i 1}:=by ext;simp[S]
 have ho:Place.ord (RatFunc L) (m6a hc) v 1=0:=by simp[Place.ord]
 unfold m6K
 rw[mz0,hs,Finset.sup_insert,Finset.sup_singleton]
 simp[MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable{E:Type*} [Field E][Algebra gdz E][Algebra dVZ E]
variable[IsScalarTower dVZ gdz E]{y:Fin 3→E}
theorem m6M(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d):
  Divisor.deg (RatFunc L) (m6a hd) (m6K hd 0) =
  Divisor.deg (RatFunc L) (m6a hc) (m6K hc 1):=by
 obtain⟨e,_,ho,he⟩:=lyd (m6h hc hd)
 have hv (P:Place (RatFunc L) (m6a hc)):m6K hd 0 (e P)=m6K hc 1 P:=by
  rw[m6L,m6L,←m6i hc hd,ho]
 have hs:(m6K hd 0).support=(m6K hc 1).support.map e.toEmbedding:=by
  ext Q
  simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine⟨e.symm Q,?_,e.apply_symm_apply Q⟩
    rwa[←hv,e.apply_symm_apply]
  · rintro ⟨P,hP,rfl⟩
    rwa[hv]
 unfold Divisor.deg
 rw[Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
 exact Finset.sum_congr rfl fun P _=>by simp only[Equiv.toEmbedding_apply,hv,he]
variable{Ω σ:Type*} [Field Ω][Finite σ][Infinite Ω]
variable[Algebra dVZ Ω][Algebra Ω E][IsScalarTower dVZ Ω E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
open baw.baA
theorem dcu.m6y(h:dcu Ω y S)(c:Chart J g y)
  (ht:Transcendental dVZ (y 1))
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:amg V)(hx:y 1∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):m6b (curve y) 1 H:=by
 have h':=h.flip ht
 obtain⟨d,hd⟩:=(ghT h'.core).witness
 have hp:=h'.m6x c.flip hv hx hle d hd
 intro a hc
 exact(m6M hc hd).symm.trans_le hp
end
section
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open dRo.dTh (dVZ bdH gdz bb9)
open bd8.dTf (dTg geX gfk ghQ ghX)
open bd8.bd9 (dTi ge9)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.Curve (ggT Admissible ggX)
open ghP.aae (Rectangle m6A)
open MvPolynomial (aeval)
variable{Ω E σ:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E][Normal dVZ Ω]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{W:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
variable[Algebra (ma3 Ω) E][IsScalarTower Ω (ma3 Ω) E]
variable[Algebra gdz (ma3 Ω)][IsScalarTower gdz (ma3 Ω) E][Module.Finite (ma3 Ω) E]
variable{r:I→K}{G F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Data.m6n{keep:ggT}{s:dTg}(c:Data J g y (ggX keep G) Γ)
  (h:a6I.Input r G t B V F a w)(hΓ:Γ⊆t){k:ℕ}(hFloor:B.natDegree-a≤k)(hTop:k≤5588)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (ma3 Ω) E<bb9)
  (h0:Transcendental dVZ (y 0))
  (hk:Admissible keep s)(hch:geX s)(hp:1≤ s.1)
  (heps:1000*dTi 178276 (131071+k) s<129*bb9)
  (hy:∀i,y i=0∨Finsupp.single i 1∈ghP.aae.Slice s)
  (hW:amg W)(hw:∀m∈ghP.aae.Slice s,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=ma3 Ω) y p∈space (ma3 Ω) y (ghP.aae.Slice s)):
  (10000:ℚ)*Γ.card≤(ge9 178276 (131071+k) s:ℚ)*mixed J [W]:=by
 rcases c.alternative hv hn h0 (ghX ..) (ghQ ..) hy hW hw hspan
  with hl|hr
 · have hmin:(89000:ℚ)≤ge9 178276 (131071+k) s:=by
    exact_mod_cast (le_max_left _ _:89000≤ge9 178276 (131071+k) s)
   have hh:=gdM (l:=[W]) (I:=J) (by simpa[hEW] using hW) c.small
   linarith only[hl,hh,mul_le_mul_of_nonneg_right hmin hh]
 · have he:=h.spanning hΓ (k:=k) hFloor hTop ⟨keep.first,keep.second⟩ hk hch hp heps (ghT hr.core) hr.gd1 c.evaluation
   push_cast at he
   refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
   apply ghS
   rw[←ghU]
   rintro _ ⟨m,hm,rfl⟩
   rw[ghV]
   exact hw _ hm
theorem Data.m6C{U T:Submodule Ω (MvPolynomial σ Ω)}{b:ℕ}
  (c:Data J g y (m6A G) Γ)(h:a6I.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (ma3 Ω) E<bb9)(hb:1≤b)
  (h0:Transcendental dVZ (y 0))(h1:Transcendental dVZ (y 1))(h2:y 2=0)
  (hU:amg U)(hu:y 0∈U.map g.toLinearMap)(hT:amg T)(ht:y 1∈T.map g.toLinearMap)
  (hspan:∀p,aeval (R:=ma3 Ω) y p∈space (ma3 Ω) y (Rectangle 1158 b)):
  (10000:ℚ)*Γ.card≤89000*(1158*mixed J [U]+b*mixed J [T]):=by
 obtain⟨M,hm,he,hw⟩:=m6F 1158 b c.small hU hu hT ht
 have hy (i:Fin 3):y i=0∨Finsupp.single i 1∈Rectangle 1158 b:=by
  fin_cases i
  · exact .inr (by simp[Rectangle])
  · exact .inr (by simp[Rectangle,hb])
  · exact .inl h2
 rcases c.alternative hv hn h0 (by simp[Rectangle]) (m6D 1158 b) hy hm hw hspan
  with hl|hr
 · rw[he] at hl
   norm_num at hl
   linarith only[hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
 · obtain⟨H,hH⟩:=m6v hU c.small
   obtain⟨n,hn⟩:=m6v hT c.small
   rw[hH,hn]
   exact_mod_cast h.rectangle hΓ (ghT hr.core) hr.gd1 (hr.m6x c.toChart hU hu hH.le)
    (hr.m6y c.toChart h1 hT ht hn.le) c.evaluation
end
end ahk.avW
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def gc8(g:a5j)(w:K)(t:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (B V:Polynomial K) (F:a5j) (a:ℕ),
  Chord r g t B V F a w∧(∀z∈t,178276≤(marks r (g z)).card)∧(a+891≤B.natDegree∧(1145≤B.natDegree+a∨a+1097≤B.natDegree))∧h≤B.natDegree+a∧B.natDegree≤a+h
variable{g:a5j}{w:K}{t:Finset K}{h:ℕ}
theorem gc8.input(p:gc8 g w t h)(hl:1097≤h)(hu:h≤5588):
  ∃r B V F a,a6I.Input r g t B V F a w∧B.natDegree-a≤h:=by
 obtain⟨r,B,V,F,a,hc,hh,he⟩:=p
 exact⟨r,B,V,F,a,⟨hc,hh,he.1,by omega⟩,by omega⟩
end
section
open Module baw.baA abk.Geometry ahk.avW ahk.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.Curve (ggT Admissible ggX)
open ghP.aae (Rectangle m6A)
open bd8.dTf (dTg geX gfk)
open bd8.bd9 (dTi ge9)
open a6J.a6M (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre.m6p(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G w J Γ)(p:gc8 G w t h)(hl:1097≤h)(hh:h≤5588)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){s:dTg}(hch:geX s)(hp:1≤ s.1)
  (heps:1000*dTi 178276 (131071+h) s<129*bb9)
  {W:System}(hW:amg W)
  (hw:∀m∈ghP.aae.Slice s,avW.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (ghP.aae.Slice s)):
  (10000:ℚ)*Γ.card≤(ge9 178276 (131071+h) s:ℚ)*mixed J [W]:=by
 obtain⟨r,B,V,F,a,hI,he⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply gd5 E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental dVZ (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective (gdC hf.acv hu)
 exact(hf.m6o hd hz hs (pick s)).m6n hI hΓ he hh hs (by exact_mod_cast hn) h0
  (gdP s) hch hp heps (gdO f hch hp) hW hw hspan
theorem Fibre.m6E(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (ht:gdy J 4)(hz:On G w J Γ)(p:gc8 G w t h)
  (hl:1097≤h)(hh:h≤5588)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){b:ℕ}(hb:1≤b)
  (hspan:∀q,aeval (R:=Generic 1) (pair f w) q ∈
   space (Generic 1) (pair f w) (Rectangle 1158 b)):
  (10000:ℚ)*Γ.card≤89000*(1158*mixed J [U]+b*hGL J):=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply gd5 E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental dVZ (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective (gdC hf.acv hu)
 have h1:Transcendental dVZ (conjugate f w):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective (m6e hf.acv ht w)
 exact(hf.m6B hd hz hs).m6C hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
  (m6V _) (gd3 f) (fyC ..) (m6d f w) hspan
theorem Fibre.m6g(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G w J Γ)(p:gc8 G w t h)(hl:1097≤h)(hh:h≤5588)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){s:dTg}(hch:geX s)(hp:1≤ s.1)
  (heps:1000*dTi 178276 (131071+h) s<129*bb9){q:ℕ}
  (hD:s.1≤q)(hW:88024*s.2.2.2≤28896*q)
  (hspan:∀p,aeval (R:=Generic 1) (jet f (pick s)) p ∈
   space (Generic 1) (jet f (pick s)) (ghP.aae.Slice s)):
  (10000:ℚ)*Γ.card≤(ge9 178276 (131071+h) s:ℚ)*(q*hGH J):=
 (hf.m6p hd hu hz p hl hh hΓ hn hch hp heps (gdo ..) (m6l f s) hspan).trans
  (mul_le_mul_of_nonneg_left (m6k hd hD hW) (Nat.cast_nonneg _))
end
section
open Module Submodule baw.baA abk.Geometry ahk.avW
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (geX gfk)
open bd8.bd9 (dTi ge9)
open Polynomial
variable{E D:Type} [Field E][Field D][Algebra D E][Module.Finite D E]
variable{J:Ideal R} [Algebra Ω E][Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
variable[Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre.m6I(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G w J Γ)(p:gc8 G w t h)(hl:1097≤h)(hh:h≤5588)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1159):
  (Γ.card:ℚ)≤(51531/5)*hGH J:=by
 obtain⟨he,hK⟩:=a6I.Curve.m6f
  ((a6I.Curve.m6q (T:=178276) (L0:=(1158,0,0,0))
   (show 131071+h≤136659 by omega)).trans (by decide))
 have hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1158,0,0,0))) q ∈
   space (Generic 1) (jet f (pick (1158,0,0,0))) (ghP.aae.Slice (1158,0,0,0)):=by
  have hy:jet f (pick (1158,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
  rw[hy]
  exact m6H (d:=1158) hs
 have h₀:0≤hGH J:=div_nonneg
  (gdM (l:=[«Y»]) (by simpa [hEW] using (show amg «Y» from fyC ..)) hd)
  (by norm_num)
 have h₁:=hf.m6g hd hu hz p hl hh hΓ hn (by unfold geX;decide) (by decide)
  he (q:=1158) le_rfl (by decide) hspan
 have hk:(ge9 178276 (131071+h) (1158,0,0,0):ℚ)≤89000:=by exact_mod_cast hK
 norm_num at h₁
 linarith only[h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
open ghP (awu seed a6N)
open ghP.Curve (toBase_point m6G ggX value)
open geU (gft)
open scoped Polynomial.Bivariate
variable{w:K}{G:a5j}{Γ t:Finset K}{h d u:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem gc8.m6U(p:gc8 G w t h)(hl:1097≤h)(hh:h≤5588)
  (hΓ:Γ⊆t){P:Polynomial (Polynomial Ω)}(hP:P≠0)(hg:ahk.lMK.aAv P d u)
  (hd:1≤d)(hu:1≤u)(ht:u≤448)
  (hv:∀z∈Γ,Polynomial.aevalAeval (label z) (point G w z 0) P=0):
  (Γ.card:ℚ)≤89/10*u*d+u:=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 obtain⟨c,hc,h⟩:=m6Q hP hg hv
 rcases eq_or_lt_of_le hu with he|he
 · subst u
   have hd':=(m6c c).1
   have hn:=hI.m6u hΓ hd ((m6m _ 1).trans hd')
    ((m6m _ 0).trans hd') (m6t hc)
    (fun z hz=>(m6s (c:=c) _ _).trans (h z hz))
   have h₁:(Γ.card:ℚ)<7*d:=by exact_mod_cast hn
   rw[Nat.cast_one]
   linarith only[h₁,show(0:ℚ)≤d from Nat.cast_nonneg _]
 · obtain⟨h₀,h₁,h₂,h₃⟩:=m6w c
   apply m6r he
   apply hI.m6J hΓ (a8w hc) h₁ h₂ h₀ h₃ he ht
   intro z hz
   rw[a8u]
   exact h z hz
end
end ahk.Geo
end
end
