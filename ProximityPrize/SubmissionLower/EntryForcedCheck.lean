import ProximityPrize.SubmissionLower.EntryForced
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {d:Derivation ℤ E E}{P:Ideal (MvPolynomial Coord E)}
 {T:Finset K}{y:K→ Coord→E}{B:Box Coord}{b w v l:ℕ}{c:ℚ}
 {H Q R:MvPolynomial Coord E}{x:Coord→E}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {κ₀:K →+* k}{ι:K →+* E}{f:Family}{b₀:f.MidBasis}
 {r:MidRate}{n m:ℕ}
local notation "ν" => algebraMap (Polynomial k) E
theorem Heavy.retain(h:Heavy B P T y 291 v l ((r.c+1:ℚ)/l) 49000)
  (he:Speeds B l 291 v)(hc:r.c+1≤117768)
  (hx:¬Cap (load P T y (fun _=>1)) 2
   ((6102441394/(l:ℚ)^2)*coeff (B.chart E) P 2))
  (hd:Q.totalDegree≤292)(hw:WeightCap Fin.val (v+2) Q)
  (h₃:pderiv 3 Q∉P):
  Heavy B P (T.filter fun z=>eval (y z) (pderiv 3 Q)≠0) y
   291 v l ((r.c+1:ℚ)/l) 49000:=by
 let S:=T.filter fun z=>eval (y z) (pderiv 3 Q)≠0
 have hS:S⊆T:=filter_subset _ _
 have ha:Allowed (B.chart E) (pderiv 3 Q) (1/(l:ℚ)):=by
  have hl':=he.pos
  refine⟨l,1,hl',B.power (a:=291) (b:=v) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact(WeightCap.of_total hd).pd 3
  · rw[he.second,one_mul]
    exact(hw.pd 3).mono (by change v+2-3≤v;omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 refine⟨h.prime,h.dim_eq,fun z hz=>h.sites z (hS hz),he.pos,he.horizontal,he.vertical,
  h.pos,h.curves.sub hS,?_⟩
 intro hbad
 apply hx
 have hcost:((r.c+1:ℚ)/l)*(49000/l)+((r.c+1:ℚ)/l)*(1/l)≤6102441394/(l:ℚ)^2:=by
  have hc':(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
  rw[pow_two,div_mul_div_comm,div_mul_div_comm,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only[hc']
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right hcost (coeff_nonneg h.dim_eq.le))
 exact h.curves.discard (d:=2) h.pos (by decide) le_rfl h.prime h.dim_eq h₃ ha hbad

theorem Heavy.forced_check(h:Heavy B P T y 291 v l ((r.c+1:ℚ)/l) 49000)
  (he:Speeds B l 291 v)(hv:v=126∨v=93)
  (hx:¬Cap (load P T y (fun _=>1)) 2
   ((6102441394/(l:ℚ)^2)*coeff (B.chart E) P 2))
  (hj:JetData f ι (ν Polynomial.X) d y T 3 n)
  (hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b₀.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v≤B.a)
  (hs:Jammed d y T v)(hH:H∈P)(hp:Prime H)
  (hL:Law H 3 b w)(hi:3∈H.vars)(hb:b≤292)(hw:w≤v+2)
  (hU:PolyBox k m H)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (y z) F=0):
  ∃Q a,Law Q 3 b a∧a-3≤w-3∧Derived d H Q∧Q∈P ∧
   pderiv 3 Q∉P∧pderiv 3 (pderiv 3 Q)∉P ∧
   Tangent ((Stationary.fast d Q).differential d) P ∧
   Tangent ((scalarMotion d Q).differential d) P ∧
   (scalarMotion d Q).mid_check d b₀ ι (ν Polynomial.X) n r.x∉P:=by
 obtain⟨V,hV,hVd,hVk,hVz⟩:=haux
 obtain⟨Q,a,hQ,ha',hd,hq,hD,h₂,ht,ht'⟩:=
  h.forced he hj.aligned hs hH hp hL hi hb hw ⟨V,hV,hVd,hVz⟩
 refine⟨Q,a,hQ,ha',hd,hq,hD,h₂,ht,ht',?_⟩
 intro hcheck
 have hw':WeightCap Fin.val (v+2) Q:=hQ.index.mono (by omega)
 let S:=T.filter fun z=>eval (y z) (pderiv 3 Q)≠0
 have hS:S⊆T:=filter_subset _ _
 have hh:=h.retain he (by have:=hr.tight;omega) hx (hQ.ordinary.trans hb) hw' hD
 have hreg (z:K) (hz:z∈S):(scalarMotion d Q).Regular d (y z):=
  (hj.aligned z (hS hz)).full_regular
   (by rw[←aeval_eq_eval];exact h.sites z (hS hz) _ hq) (mem_filter.mp hz).2
 have hs₂:(scalarMotion d Q).Small B.T 251:=by
  rw[he.second]
  exact hQ.second (by omega)
 have hvP:V∈P:=h.contains (he.ordinary_charge V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hstable:CoupledStable P S b₀ ι (ν Polynomial.X) d y n r B l 291 v Q 49000:=
  ⟨hh,hj.sub hS (le_refl 3),hq,hD,hreg,hs₂,ht',hcheck⟩
 have hsh:=hd.coupled_short hd' hU hm (hL.ordinary.trans hb)
 have hUk:=hU.coupled_short hm (hL.ordinary.trans hb)
 rcases hv with hv | hv
 · exact hstable.closed (by decide) hι hd' hchar hr hn hn' hv hl h3 he.second
    (by intro i;rwa[he.first,mul_one]) he.vertical hsh
    (chart_two hH hUk hp hV hvP (Or.inl hVk))
 exact hstable.swift_closed (by decide) hι hd' hchar hr hn hn' hv hl h3 he.second
  (by intro i;rwa[he.first,mul_one]) he.vertical hsh
  (chart_two hH hUk hp hV hvP (Or.inl hVk))

end Aster71
end
#print axioms Aster71.Heavy.forced_check
