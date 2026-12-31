import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryFresh
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{R:MvPolynomial Coord E}{c:ℚ}
theorem JetData.mid_toInvariant[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:Heavy B P T j s v l ((r.c+1:ℚ)/l) r.surface):
  MidInvariant P T basis ι u d j n r B l s v Q:=by
 have h₁:(scalarMotion d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.ordinary hb
 have h₂:(scalarMotion d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(scalarMotion d Q).Regular d (j z):=
  (h.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact ht.sites z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.implies_tangent hs hp hr.bounds.2.2.2.2.2.1
  hQ hb hw h.aligned ha hH hH' bmax hR hR' hR'' haux,
  ht.mid_singular hr hn h hv rfl h₁ h₂⟩
end
section
theorem MidRate.Valid.scalar_direct{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)≤7729500000/(l:ℚ)^2:=
 by
  have hk:0≤((r.c+1:ℚ)/l)*(1/l):=by positivity
  exact(le_add_of_nonneg_right hk).trans h.scalar_end
end
section
theorem JetData.mid_strong[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤251)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   MidInvariant P S basis ι u d j n r B l s v F→False):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (7729500000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=incident P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.surface:ℚ)/l)
 let M:=coeff (B.chart E) P 2
 have hm:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(mem_incident.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.mid_curve hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←load_incident]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_direct hm)
 have he:Heavy B P U j s v l C r.surface:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.surface:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aligned (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B P S j s v l C r.surface:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).mid_toInvariant hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.ordinary.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact cap_mono ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_end hm)
end
end
section
section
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
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀ b₀:ℕ}
 [Infinite E]

theorem JetData.mid_solid[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hs:Speeds B₀ l s v₀)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hQ:Law R 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)
  (hi:3∈R.vars)(bmax:b₀≤251)(hq:Prime R)
  (hR:PolyBox k h₀ R)(h₀':h₀≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7729500000/(l:ℚ)^2):=by
 obtain⟨F,hF,hF',hS,hFs⟩:=haux
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 refine h.mid_strong hs hr (by omega) (by omega) (by omega) (p:=2130706433)
  (by decide) hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
 intro P hP T' hT R' hder he
 have hmem:F∈P:=he.heavy.contains (hs.ordinary_charge F)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hFs _ (hT hz)))
 refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
  (hder.short hd hR h₀' (hQ.ordinary.trans bmax))
  (chart_two hP (hR.short h₀' (hQ.ordinary.trans bmax)) hq hF hmem (Or.inl hS))
 · intro i
   rwa[hs.first,mul_one]
end

section
open Finset Koala73.Geometry Koala73.Protocol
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
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
include h

theorem mid_solid(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hR:PolyBox k m R)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7729500000/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hp.inclusion
 have hn:=hp.length
 have hx:=hr.bounds.2.2.1
 exact hj.mid_solid h.speed hι hp.deriv hp.char hr
  (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
  h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux
end Band
end Census
end
end
end Aster71
end
