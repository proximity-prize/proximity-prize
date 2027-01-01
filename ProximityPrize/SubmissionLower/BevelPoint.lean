import ProximityPrize.SubmissionLower.SurfacePersist
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.PlaneCurve
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Arc014
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace
theorem costs{r:Rate}{l:ℕ}(hc:r.c+1≤117717)(hm:r.surface≤75318)
  (hprod:79000*r.surface+(r.c+1)*1380≤6083200000):
  ((r.c+1:ℚ)/l)*(50000/l)≤6110766388/(l:ℚ)^2 ∧
  (79366/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(1380/l)≤6110766388/(l:ℚ)^2 ∧
  6110766388/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6110884105/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117717:=by exact_mod_cast hc
 have hv:(r.surface:ℚ)≤75318:=by exact_mod_cast hm
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · exact_mod_cast (show 79366*r.surface+(r.c+1)*1380≤6110766388 by omega)
 · linarith only[hh]
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 50000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤209)(hw:w₀≤90)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6110766388/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have h₁:(scalarMotion d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.ordinary hb
 have h₂:(scalarMotion d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.implies_tangent he (p:=2130706433) (by decide) (by decide)
  hLaw hb hw' hjet.aligned hreg hR hR' (by omega) hU' hU (by omega) ⟨V,hV,hVd,hVz⟩
 have hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed (by decide) hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.separate hh.prime hh.dim_eq hR hR' ht he hs hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hU' hmem
 have hgd:affineDegree G≤1610000:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:209*7652≤1610000)
 have hpd:=active_partial (hdeg.trans_lt (by decide:209<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (costs (l:=l) hc hmax hr.joint_price).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ s v₀ l (79366/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)
end Aster71
end
set_option linter.all false
set_option Elab.async false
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem JetData.reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤209)(hw':w₀≤90)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6110884105/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.costs (l:=l) hc hmax hr.joint_price
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(50000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6110766388/(l:ℚ)^2≤6110884105/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 50000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ s v₀ l C₀ 50000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.short hd' hU hu' (hu.ordinary.trans (by omega)))
  (hU.short hu' (hu.ordinary.trans (by omega))) hVk
end Aster71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterOccupancy71 -/
section
/-! Occupancy is nonincreasing and convex in the width of the new equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
open Census
def terms(a w c:ℕ):= ∑g∈range (w/3+1),
 ∑k∈range ((w-3*g)/2+1), ∑j∈range (w-3*g-2*k+1),
  (a+1-(c+(1*g+k+j)))
theorem debit_eq(a w c d:ℕ):
  debit a w c d=if d≤w then terms a (w-d) c else 0:=by
 unfold debit terms
 by_cases hd:d≤w
 · rw[if_pos hd]
   by_cases hc:c≤a
   · rw[if_pos ⟨hc,hd⟩,count_raw (standardS flat_standard) (standardT flat_standard)
      (show 0<3 by decide)]
     unfold raw
     refine sum_congr rfl fun g _=>sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
     omega
   rw[if_neg (by simp[hc])]
   symm
   refine sum_eq_zero fun g _=>sum_eq_zero fun k _=>sum_eq_zero fun j _=> ?_
   omega
 simp[hd]
theorem debit_width{c c':ℕ}(h:c≤c')(a w d:ℕ):
  debit a w c' d≤debit a w c d:=by
 rw[debit_eq,debit_eq]
 split_ifs
 · exact sum_le_sum fun _ _=>sum_le_sum fun _ _=>
    sum_le_sum fun _ _=>Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
 exact le_rfl
theorem occupancy_width{b b':ℕ}(h:b≤b')(a w u r t z N:ℕ):
  occupancy a w b' u r t z N≤occupancy a w b u r t z N:=
 sum_le_sum fun j _=>debit_width (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _
theorem sub_blend{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a:ℕ):
  ((a-c:ℕ):ℚ)≤p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ):=by
 by_cases h:c≤a
 · rw[Nat.cast_sub h,hb]
   have h₁:(a:ℚ)≤l+((a-l:ℕ):ℚ):=by
    exact_mod_cast (show a≤l+(a-l) by omega)
   have h₂:(a:ℚ)≤v+((a-v:ℕ):ℚ):=by
    exact_mod_cast (show a≤v+(a-v) by omega)
   linarith only[mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
    congrArg (fun y=>y*(a:ℚ)) hs]
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
 positivity
theorem debit_blend{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a w d:ℕ):
  (debit a w c d:ℚ)≤p*debit a w l d+q*debit a w v d:=by
 rw[debit_eq,debit_eq,debit_eq]
 split_ifs
 · unfold terms
   simp only[Nat.cast_sum]
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun g _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun k _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun j _=>sub_blend hp hq hs ?_ _
   simp only[Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
   linarith only[congrArg (fun y=>y*((g:ℚ)+k+j)) hs]
 simp
theorem occupancy_blend{b l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(b:ℚ)=p*l+q*v)(a w u r t z N:ℕ):
  (occupancy a w b u r t z N:ℚ) ≤
   p*occupancy a w l u r t z N+q*occupancy a w v u r t z N:=by
 unfold occupancy roomAt
 simp only[Nat.cast_sum]
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun j _=>debit_blend hp hq hs ?_ _ _ _
 simp only[Nat.cast_add,Nat.cast_mul,hb]
 linarith only[congrArg (fun y=>y*((j+1-z:ℕ):ℚ)*r) hs]
end Aster71.Layers
end
end
/- AsterRateBlend71 -/
section
/-! The normalized costs depend affinely on the jet degree and the slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{v l:ℕ}{p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
theorem blend_pos(hh:0<h₁)(hg:0<h₂)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (eh:h=p₀*h₁+q₀*h₂):0<h:=by
 rw[eh]
 rcases hp.eq_or_lt with h₀|h₀
 · subst p₀
   simp only[zero_add] at hs
   simpa[hs] using hg
 positivity
theorem blend_le(h₀:h₁≤k₁)(h₃:h₂≤k₂)
  (hp:0≤p₀)(hq:0≤q₀)
  (eh:h=p₀*h₁+q₀*h₂)(ek:k=p₀*k₁+q₀*k₂):h≤k:=by
 rw[eh,ek]
 exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)
include hs in
theorem blend_const(a:ℚ):a=p₀*a+q₀*a:=by rw[←add_mul,hs,one_mul]
include hs hb he
theorem costH_blend(u:ℕ):
  costH b u s=p₀*costH l u s₁+q₀*costH v u s₂:=by
 unfold costH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(vRate u:ℚ)^3*hs.symm
theorem costM_blend(u a w:ℕ):
  costM b u s a w=p₀*costM l u s₁ a w+q₀*costM v u s₂ a w:=by
 unfold costM
 rw[hb,he]
 linear_combination 20*(vRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem self_blend(u:ℕ):
  costM b u s b u=p₀*costM l u s₁ l u+q₀*costM v u s₂ v u:=by
 unfold costM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(vRate u:ℚ)^2*hs.symm
theorem center_blend(u a w r t z:ℕ)(ε:ℚ):
  costM b u s (a+3) (w+3)+ε+z*costM b u s r t =
   p₀*(costM l u s₁ (a+3) (w+3)+ε+z*costM l u s₁ r t)+
   q₀*(costM v u s₂ (a+3) (w+3)+ε+z*costM v u s₂ r t):=by
 rw[costM_blend hs hb he,costM_blend hs hb he]
 linear_combination ε*hs.symm
end Aster71.Layers
end
end
/- AsterGate71 -/
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure Gate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(vRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<costH b u s
 cap:costM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*vRate u
 margin:117717*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (costH b u s) (costM b u s b u) (costM b u s r t)
  (costM b u s (a+3) (w+3)+ε+z*costM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500
namespace Gate
theorem blend(h₁:Gate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:Gate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  Gate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=costH_blend hs hb he u
 have hk:=self_blend hs hb he u
 have hm:=costM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:Gate a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 apply gauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:Gauge B b u l s)(ht:0≤τ)(hε:0<ε):
  Margin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin
end Gate
end Aster71.Layers
end
end
/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def Licensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧Gauge B b u l s∧Gate a w b u r t z n m L₀ s f κ ε τ σ
theorem bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤251):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤251∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩
theorem Licensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:Gate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:Gate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  Licensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=Gate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
theorem origin_gauge(hu:3≤u)(hb:b≤251):
  ∃B:Box Coord,∃l,Gauge B b u l (originRate b u):=by
 have h₁:33*vRate u≤originRate b u:=le_max_left ..
 have h₂:40*(b-1)≤originRate b u:=le_max_right ..
 exact gauge (l:=1) hu hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  Dp Dp (j:=originRate b u) (by simp)
end Aster71.Layers
end
end
/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided layer bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem Gate.deny{L₀:ℕ}(h:Gate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:Gauge B b u l s)
  (ht:Tested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁
theorem Licensed.deny(h:Licensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},Band B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117717/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:Tested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end Aster71.Layers
end
end
/- AsterShortPartial71 -/
section
/-! Take an ordinary partial directly on the undivided auxiliary equation. This preserves contact on singular as well as regular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 {R:MvPolynomial Coord (Polynomial k)}{p:ℕ}
theorem sheet_partial(h:Sheet Fin.val n m R):
  Sheet Fin.val n m (pderiv 3 R):=by
 have hs (x) (hx:x∈(pderiv 3 R).support):
   x+Finsupp.single 3 1∈R.support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv] at hx
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
 constructor
 · intro x hx
   have hd:=h.1 _ (hs _ hx)
   rw[map_add Finsupp.degree,Finsupp.degree_single] at hd
   rw[coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
   exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
    rw[Polynomial.natDegree_natCast];omega)
 intro x hx
 have h₂:=h.2 _ (hs _ hx)
 rw[map_add,map_add,Finsupp.degree_single] at h₂
 omega
theorem short_partial(h:ShortEq k F):ShortEq k (pderiv 3 F):=by
 obtain⟨R,n,m,hs,hn,rfl⟩:=h
 exact⟨_,n,m,sheet_partial hs,hn,pderiv_map⟩
theorem drop_power[CharP E p](h:Prime H)(hd:pderiv 3 H≠0)
  (hj:0<j)(hp:j<p)
  (hF:¬H^(j+1)∣F)(hj':H^j∣F):
  ¬ H^j∣pderiv 3 F:=by
 obtain⟨G,rfl⟩:=hj'
 have hG:¬H∣G:=by
  intro h₀
  exact hF (by rw[pow_succ];exact mul_dvd_mul_left _ h₀)
 have h₀:(j:E)≠0:=
  fun hz=>Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
 have h₁:¬ H∣(j:MvPolynomial Coord E):=by
  intro he
  have hu:IsUnit (j:MvPolynomial Coord E):=by
   rw[←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
   exact(isUnit_iff_ne_zero.mpr h₀).map _
  exact h.not_isUnit (isUnit_of_dvd_unit he hu)
 intro hx
 rw[pderiv_mul,pderiv_pow] at hx
 have hy:=(dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
 have hz:H^(j-1)*H∣H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G):=by
  rw[←pow_succ,Nat.sub_add_cancel hj]
  convert hy using 1
  ring
 have hw:=(mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
 have hs:=(h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
 exact partial_out hd (Ideal.mem_span_singleton.mpr hs)
end Aster71.Layers
end
end
/- AsterAuxiliary71 -/
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def brief(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧WeightCap Fin.val 3284 F∧ShortEq k F∧ ∀x∈T,F∈thick (y x) j
def aux(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧WeightCap Fin.val 3284 F∧ShortEq k F∧ ∀x∈T,eval (y x) F=0
theorem brief.lower(h:brief k T y a (j+1) F):brief k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem brief.diff(h:brief k T y a (j+1) F):brief k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx=>partial_thick 3 (h.2.2.2 x hx)⟩
 exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))
theorem brief.extract(h:brief k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  aux k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←thick_one]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem Supply.auxiliary(h:Supply T y a w a (brief k T y a) σ)
  (hp:Prior D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(occupancy a w b u r t z a:ℚ)<σ):
  aux k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
theorem aux.subset(h:aux k T y a H)(hS:S⊆T):
  aux k S y a H:=by
 obtain⟨F,hF,h₁,h₂,h₂',h₃⟩:=h
 exact⟨F,hF,h₁,h₂,h₂',fun x hx=>h₃ x (hS hx)⟩
end Aster71.Layers
end
end
/- AsterLowerCount71 -/
section
/-! A single upper bound for both projected indices, with
room to charge the worst allowed first degree in the test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def projectedCost(b u:ℚ)(s v:ℕ):=
 (planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4
theorem TypeCap.lower_count
  (hc:TypeCap R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(h₀:ShortEq k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)
  (hb:b₀≤y)(hdeg:y≤251)(hs:2*(y-1)≤ s)
  (hv:2*u₀-1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤projectedCost y u₀ s v₀:=by
 obtain⟨i,hi,ha⟩:=hc.active_last
 have hi':=hc.variable_pos hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 let B₀:=scalarBox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:Speeds B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 have hl:=(hc.model hR).thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
 refine hl.trans ?_
 change ((planeFee s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3≤_
 unfold mixed projectedCost
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 linarith only[mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (planeFee s v₀):(0:ℚ)≤_)]
end Census
end Aster71
end
end
/- AsterSetup71 -/
section
/-! The general setup works after extension of scalars. The physical setup retains both scales and the constant subfield. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def longSum:ℚ:=42457520162049006948398016/46292
def shortSum:ℚ:=16116338473829753210/46292
structure Setup(f:Family) (y:K→ Coord→E) where
 basis:f.Basis
 rate:Rate
 rates:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:JetData f ι base d y f.labels 3 2130706433
 supply:Supply f.labels y 144500 63000 144500 (fun _ _=>True) longSum
structure Concrete(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends Setup f y where
 base_eq:base=algebraMap (Polynomial k) E Polynomial.X
 properties:PhysicalBase k d ι 2130706433
 supply':Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum
structure Incidence(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop extends TypeCap H b u where
 inside:S⊆f.labels
 nonempty:S.Nonempty
 vanishes:∀z∈S,eval (y z) H=0
structure Full(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop
  extends Incidence f y H b u S where
 active:3∈H.vars
 small:b≤251
theorem Incidence.restrict(h:Incidence f y H b u T)(hS:S⊆T)(hne:S.Nonempty):
  Incidence f y H b u S:=
 ⟨h.toTypeCap,hS.trans h.inside,hne,fun z hz=>h.vanishes z (hS hz)⟩
theorem Concrete.jets_at(g:Concrete k f y)(hS:S⊆f.labels):
  JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.base_eq]
 exact g.jets.sub hS le_rfl
theorem Incidence.projected(h:Incidence f y H b u T)(g:Concrete k f y)
  (hpoly:PolyBox k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(hb:b≤ m)(hm:m≤251)
  (hw:2*u-1<2*(m-1)):
  (T.card:ℚ)≤projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)):=
 h.toTypeCap.lower_count (g.jets_at h.inside) g.rates g.properties
  (hpoly.short hq (h.degree.le.trans (hb.trans hm)))
  h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw
namespace Full
variable(h:Full f y H b u T)
include h
theorem restrict(hS:S⊆T)(hne:S.Nonempty):Full f y H b u S:=
 ⟨h.toIncidence.restrict hS hne,h.active,h.small⟩
theorem low:3≤u:=h.mem_index h.active
theorem derivative:pderiv 3 H≠0:=
 active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide:251<2130706433))) h.active
theorem unit(g:Setup f y)(hg:Gauge B b u l s):
  B.Scene H T y (fun _=>1) (117717^2/(l:ℚ)^2) (117717/(l:ℚ)):=
 (hg.band h.toTypeCap h.active).unit g.rates Dp
  (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty
end Full
end Aster71.Layers
end
end
/- AsterCuts71 -/
section
/-! Uniform cut, mandatory power, and graph estimates in the original slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def slice(b u a w:ℕ):ℚ:=
 (117717^2/720)*costM b u (originRate b u) a w
def discard(b u:ℕ):ℚ:=slice b u b u
theorem Gauge.convert(h:Gauge B b u l (originRate b u))(a w:ℕ):
  (117717^2/(l:ℚ)^2)*mixed B.a B.b b u a w=slice b u a w:=by
 rw[slice,←h.mixed_eq,←renormalize h.speed.pos]
 ring
theorem slice_pos(hu:3≤u)(hb:b≤251)(a w:ℕ):0≤ slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge hu hb
 rw[slice,←hg.mixed_eq]
 exact mul_nonneg (by positivity) (charge_nonneg hg.toRoom ..)
namespace Full
variable(h:Full f y H b u T)
include h
theorem singular(g:Setup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤discard b u:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 exact((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
  (hg.convert ..)
theorem intersection(g:Setup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[←cap_eq hg.toStandard] at hG
 have he:=(h.model hg.toRoom).portion_bound (h.unit g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,hg.convert] at he
 exact he
theorem prior(g:Setup f y)
  (hh:slice b u a w<((z:ℚ)+1)*((T.card:ℚ)-discard b u)):
  Prior H f.labels y a w b u z:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
 rw[hg.convert,hg.convert]
 exact hh
theorem graph_count(g:Concrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤19)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→secondCost m v≤A):
  (T.card:ℚ)≤569250000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).graph_count g.properties (g.jets_at h.inside)
  g.rates (h.unit g.toSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end Aster71.Layers
end
end
/- AsterAfford71 -/
section
/-! Connection from checked width intervals to the actual size of a factor, using either one or two physical scales. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def Plain(b u r t z n:ℕ):=
 Licensed 144500 63000 b u r t z n (117717^2) longSum
def tierFee(u:ℕ):ℕ:=
 if 15≤u∧u≤98 then max (Trace.price (vRate u)) 6102549800 else 7724500000
theorem tier_pos(u:ℕ):0<(tierFee u:ℚ):=by
 unfold tierFee
 split
 · unfold Trace.price Trace.buffer
   positivity
 norm_num
def Afford(b u r t z n:ℕ):=
 Plain b u r t z n ∨
  ((occupancy 7619 3284 b u r t z 7619:ℚ)<shortSum ∧
   Licensed 144500 63000 b u r t z n (if b≤229 then tierFee u else 7724500000) longSum)
theorem Incidence.coprime(h:Incidence f y H b u T)
  (hd:∀z∈T,eval (y z) D≠0):IsRelPrime D H:=by
 apply IsRelPrime.symm
 apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
 rintro ⟨G,rfl⟩
 obtain⟨z,hz⟩:=h.nonempty
 exact hd z hz (by rw[map_mul,h.vanishes z hz,zero_mul])
namespace Full
variable(h:Full f y H b u T)
include h
theorem plain(g:Setup f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:Plain b u r t z n):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.scene g.rates Dp hj ho hw (by positivity)
  (hb.ordinary g.rates Dp hj)
theorem afford(g:Concrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:Afford b u r t z n):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.plain g.toSetup hp hd ha h₀ he
 let cost:ℚ:=if b≤229 then tierFee u else 7724500000
 have hc:0<(cost:ℚ):=by
  unfold cost
  split
  · exact tier_pos u
  · norm_num
 have hx:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  hc (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.scene g.rates Dp hj ho hw hc.le ?_
 split
 · rename_i hcap
   unfold tierFee
   split
   · rename_i hu
     obtain⟨κ₀,hι⟩:=g.properties.inclusion
     have hn':=g.properties.length
     have hx':=g.rates.bounds.2.2.1
     have hs':=hcap
     refine(hj.wide_reduced (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans Dp,hfw,(by simp),hsf,hv⟩).mono ?_
     exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Trace.fresh_le _ _).trans (le_max_left _ _))) (by positivity)
   exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
 · exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end Aster71.Layers
end
end
/- AsterPaired71 -/
section
/-! The two degrees of a foreign prime together cost at most half of the original pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
theorem mapped_degree(ι:E →+* L)(H:MvPolynomial Coord E):
  (MvPolynomial.map ι H).totalDegree=H.totalDegree:=by
 rw[totalDegree,totalDegree,support_map_of_injective _ ι.injective]
theorem mapped_index(ι:E →+* L)(H:MvPolynomial Coord E):
  idx (MvPolynomial.map ι H)=idx H:=by
 unfold idx weightedTotalDegree
 rw[support_map_of_injective _ ι.injective]
theorem paired(h:TypeCap H b u)(hp:TypeCap P n m)
  (hd:P∣ρ H)(hn:¬Prime (ρ H)):
  2*n≤b∧2*m≤u ∧
   ∃Q:MvPolynomial Coord L,TypeCap Q n m∧Q∣ρ H∧ ¬P∣Q:=by
 obtain⟨g,hg⟩:=moved h.prime hp.prime hd hn
 have hq:Prime (twist g P):=(MulEquiv.prime_iff _).mpr hp.prime
 have ht:TypeCap (twist g P) n m:=⟨hq,
  (mapped_degree g.toRingEquiv.toRingHom P).trans hp.degree,
  (mapped_index g.toRingEquiv.toRingHom P).trans hp.index⟩
 have h₀:=Covers.base hd g
 have hc:=hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
 have hr:=hc.mul_dvd hd h₀
 obtain⟨W,hw⟩:=hr
 have hl:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hw':W≠0:=right_ne_zero_of_mul (hw ▸ hl)
 have hp':=mul_ne_zero hp.prime.ne_zero hq.ne_zero
 have h₁:=(mapped_degree (algebraMap E L) H).trans h.degree
 have h₂:=(mapped_index (algebraMap E L) H).trans h.index
 rw[hw,totalDegree_mul_of_isDomain hp' hw',
  totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
 rw[hw,idx,weight_mul _ hp' hw',weight_mul _ hp.prime.ne_zero hq.ne_zero,
  ←idx,←idx,hp.index,ht.index] at h₂
 exact⟨by omega,by omega,_,ht,h₀,hg⟩
theorem first_factor(h:TypeCap H b u):
  ∃P:MvPolynomial Coord L,Prime P∧P∣ρ H:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
  h.prime.ne_zero
 have hu:¬IsUnit (ρ H):=by
  intro hu
  exact h.degree_pos.ne' <| ((mapped_degree (algebraMap E L) H).trans h.degree).symm.trans
   (isUnit_iff_totalDegree_of_isReduced.mp hu).2
 obtain⟨Q,hQ,hd⟩:=WfDvdMonoid.exists_irreducible_factor hu hn
 exact⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩
end Aster71.Factors
end
end
/- AsterExtendJets71 -/
section
/-! Extend the diagonal sample jets through a separable algebraic extension using the existing formally smooth lifting lemma. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Koala73.Protocol Layers
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {ι:K →+* E}{w:E}{d:Derivation ℤ E E}
def extended(L:Type)[Field L][Algebra E L](y:K→ Coord→E):=
 fun z=>extPoint L (y z)
variable(L) in
theorem extend_jets(h:JetData f ι w d y T 3 n):
  ∃D:Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
   (algebraMap E L w) D (extended L y) T 3 n:=by
 have:=Algebra.FormallyEtale.of_isSeparable E L
 obtain⟨D,hD⟩:=Koala73.Polar.prolong L d
 let j:=algebraMap E L
 refine⟨D,fun c=> ?_,?_,fun i hi=> ?_,fun a=> ?_,h.inside,?_,fun z hz=> ?_,
  fun z hz i hi=> ?_⟩
 · rw[RingHom.comp_apply,hD,h.constant,map_zero]
 · rw[hD,h.unit,map_one]
 · simpa only[map_add,map_natCast,map_one] using
    ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
 · simpa only[nodeAt,RingHom.comp_apply,map_sub] using
    ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
 · intro x hx z hz he
   exact h.values hx hz (j.injective he)
 · change algebraMap E L (y z 0)=_
   rw[h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
    Polynomial.map_map]
 change D (algebraMap E L (y z i))=algebraMap E L (y z _)
 rw[hD,h.aligned z hz i hi]
end Aster71.Factors
end
end
/- AsterLiftSupply71 -/
section
/-! All ambient contact orders and the sum of ranks survive extension of the coefficient field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Koala73.Protocol Layers Module
variable{f:Family}{y:K→ Coord→E}{T:Finset K}
 {V:Submodule E (MvPolynomial Coord E)}{j w:ℕ}
theorem map_around(x:Coord→E)(H:MvPolynomial Coord E):
  around (extPoint L x) (ρ H)=ρ (around x H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add H F ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X H i ih=>rw[map_mul,map_mul,ih,map_mul,map_mul];simp[around,extPoint]
theorem map_contact(h:H∈thick x j):ρ H∈thick (extPoint L x) j:=by
 refine in_thick.mpr fun i hi=> ?_
 rw[map_around,coeff_map,in_thick.mp h i hi,map_zero]
def liftSpace(L:Type)[Field L][Algebra E L](V:Submodule E (MvPolynomial Coord E)):=
 Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V:Set (MvPolynomial Coord E)))
theorem lift_stage(h:Stage T y b w j V):
  Stage T (extended L y) b w j (liftSpace L V):=by
 refine⟨Submodule.span_le.mpr ?_,fun F hF z hz=> ?_⟩
 · rintro _ ⟨G,hG,rfl⟩
   exact Extension.frame _ (h.cap hG)
 have he:liftSpace L V≤(thick (extended L y z) j).restrictScalars L:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨G,hG,rfl⟩
  exact map_contact (h.contact _ hG z hz)
 exact he hF
theorem full_rank(V:Submodule E (MvPolynomial Coord E)):
  Box.imageDim ⊥ V=finrank E V:=by
 apply(Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
 intro x y h
 exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
  ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
   (sub_eq_zero.mpr h))))
theorem lift_rank(L:Type)[Field L][Algebra E L](h:Stage T y b w j V):
  finrank E V≤finrank L (liftSpace L V):=by
 let _:=Submodule.finiteDimensional_of_le h.cap
 let _:=Submodule.finiteDimensional_of_le (lift_stage (L:=L) h).cap
 rw[←full_rank,←full_rank]
 exact Extension.rank bot_le (fun F hF=>Submodule.subset_span ⟨_,hF,rfl⟩)
def long_lift(L:Type)[Field L][Algebra E L]{σ:ℚ}(h:Supply T y b w n (fun _ _=>True) σ):
  Supply T (extended L y) b w n (fun _ _=>True) σ where
 spaces j:=liftSpace L (h.spaces j)
 proper j hj:=lift_stage (h.proper j hj)
 rows _ _:=fun F _=>Submodule.subset_span (show True from trivial)
 lower:=h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=>
  lift_rank L (h.proper j (mem_range.mp hj))))
theorem setup_lift(L:Type)[Field L][Algebra E L][IsGalois E L](g:Setup f y):
  Nonempty (Setup f (extended L y)):=by
 obtain⟨D,hD⟩:=extend_jets L g.jets
 exact⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
end Aster71.Factors
end
end
/- AsterLiftPrior71 -/
section
/-! The prescribed factors survive extension of scalars. Coefficientwise linear projections commute with translation and detect ideal membership. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Extension Layers Koala73.Protocol
variable{c:L}{ℓ:L →ₗ[E] E}
 {I:Ideal (MvPolynomial Coord E)}{r t z w j:ℕ}
 {y:K→ Coord→E}{T:Finset K}
theorem project_C(ℓ:L →ₗ[E] E)(c:L):
  project ℓ (MvPolynomial.C c)=MvPolynomial.C (ℓ c):=by
 ext a
 rw[project_coeff,coeff_C,coeff_C]
 split_ifs<;>simp
theorem project_shift(ℓ:L →ₗ[E] E)(x:Coord→E)(F:MvPolynomial Coord L):
  project ℓ (around (extPoint L x) F)=around x (project ℓ F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[around,project_C]
 | add F G ih ih'=>rw[map_add,map_add,ih,ih',map_add,map_add]
 | mul_X F i ih=>
  have he:MvPolynomial.X i=ρ (MvPolynomial.X i):=(map_X ..).symm
  rw[map_mul,he,project_mul,map_mul (around x),map_around,project_mul,ih]
theorem project_contact(h:F∈thick (extPoint L x) j):
  project ℓ F∈thick x j:=by
 refine in_thick.mpr fun i hi=> ?_
 rw[←project_shift,project_coeff,in_thick.mp h i hi,map_zero]
theorem support_project(ℓ:L →ₗ[E] E)(F:MvPolynomial Coord L):
  (project ℓ F).support⊆F.support:=by
 intro i hi
 rw[mem_support_iff,project_coeff] at hi
 exact mem_support_iff.mpr (fun h=>hi (by rw[h,map_zero]))
theorem projected(h:∀ℓ:L →ₗ[E] E,project ℓ F∈I):F∈I.map ρ:=by
 induction F using WellFounded.induction (measure (fun g:MvPolynomial Coord L=>
  g.support.card)).wf with
 | h F ih=>
  by_cases hF:F=0
  · rw[hF];exact Ideal.zero_mem _
  obtain⟨a,ha⟩:=support_nonempty.mpr hF
  obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
  let U:=F.coeff a•ρ (project ℓ F)
  have hu:U∈I.map ρ:=
   ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
  have hs:(F-U).support⊂F.support:=by
   constructor
   · intro i hi
     by_contra hn
     apply mem_support_iff.mp hi
     unfold U
     rw[coeff_sub,coeff_smul,coeff_map,project_coeff,
      notMem_support_iff.mp hn]
     simp
   intro he
   apply mem_support_iff.mp (he ha)
   unfold U
   rw[coeff_sub,coeff_smul,coeff_map,project_coeff,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
  have hh:F-U∈I.map ρ:=by
   refine ih _ (Finset.card_lt_card hs) ?_
   intro d
   unfold U
   rw[map_sub,project_smul]
   exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
  exact(sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu
theorem lift_prior[IsGalois E L](h:Prior D T y b w r t z):
  Prior (ρ D) T (extended L y) b w r t z:=by
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
 refine⟨hn,h.degree.trans_eq (mapped_degree _ _).symm,h.index.trans_eq
  (mapped_index _ _).symm,fun {j F} hF hc=> ?_⟩
 rw[←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
 apply projected
 intro ℓ
 apply Ideal.mem_span_singleton.mpr
 obtain⟨h₁,h₂⟩:=flat.mem_frame.mp hF
 exact h.divides (flat.mem_frame.mpr
  ⟨h₁.via (support_project ℓ F),h₂.via (support_project ℓ F)⟩)
  (fun x hx=>project_contact (hc x hx))
end Aster71.Factors
end
end
/- AsterForeign71 -/
section
/-! Transfer of the active partial and the two simultaneous equations for an irreducible factor over a separable closure. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L][IsGalois E L]
 {H D:MvPolynomial Coord E}
 {F G P Q:MvPolynomial Coord L}{x:Coord→E}
 {a:Coord →₀ ℕ}{b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Layers Koala73.Protocol
variable[Infinite E][Infinite L][IsSepClosed L][CharP L 2130706433][CharP E 2130706433]
 {f:Family}{y:K→ Coord→E}{T:Finset K}
theorem active(hH:Prime H)(hp:Prime P)(hd:P∣ρ H)
  (hx:pderiv 3 H≠0):3∈P.vars:=by
 have hm:pderiv 3 (ρ H)≠0:=by
  rw[pderiv_map]
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
 by_contra hn
 have hv:=pderiv_eq_zero_of_notMem_vars hn
 apply partial_out hm
 apply Ideal.mem_span_singleton.mpr
 apply all_conjugates hH hp hd
 intro g
 obtain⟨R,hr⟩:=Covers.base hd g
 have he:pderiv 3 (twist g P)=0:=by
  rw[twist,mapEquiv_apply,pderiv_map,hv,map_zero]
 rw[hr,pderiv_mul,he,zero_mul,zero_add]
 exact dvd_mul_right ..
theorem accessible(hp:Prime P)(hd:pderiv 3 P≠0):
  Accessible (Ideal.span {P}):=by
 obtain⟨x,hx⟩:=Projection.simple_point hp hd
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
  inferInstance,inferInstance,x,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap L L) P=P:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact hx
theorem full(h:Full f y H b u T)(hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b):
  Full f (extended L y) P n m T:=by
 have h₀:=h.small
 exact⟨⟨hp,h.inside,h.nonempty,fun x hx=>through h.prime hp.prime hd (h.vanishes x hx)⟩,
  active h.prime hp.prime hd h.derivative,by omega⟩
theorem two_cost(h:Full f y H b u T)(g:Setup f y)
  (hp:TypeCap P n m)(hd:P∣ρ H)
  (hl:2*n≤b)(hq:TypeCap Q n m)(hq':Q∣ρ H)(he:¬P∣Q):
  (T.card:ℚ)≤discard n m:=by
 obtain⟨g'⟩:=setup_lift L g
 exact(full h hp hd hl).intersection g' (flat_mem.mpr ⟨hq.degree.le,hq.index.le⟩) he
  (fun z hz=>through h.prime hq.prime hq' (h.vanishes z hz))
end Aster71.Factors
end
end
/- AsterTrial71 -/
section
/-! Numerical requirements on an entire test. The width limits specify exactly where a further argument may be needed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
structure Trial where
 c:ℕ
 r:ℕ
 t:ℕ
 z:ℕ
 limits:List ℕ
deriving DecidableEq
namespace Trial
variable{W:Trial}
def price(W:Trial)(u:ℕ):=W.c*u*1000000000000
def limit(W:Trial)(u:ℕ):=W.limits[u-3]?.getD 0
def width(W:Trial):=251-W.r
def Conditions(W:Trial)(b u:ℕ):=
 3≤u∧u≤3*b∧b+W.r≤251∧u+W.t≤109
structure Checked(W:Trial):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤109 →
  2*u-1<2*(W.width-1) ∧
  projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u
 localPrice:∀b u,W.Conditions b u→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)
 foreign:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109 →
  discard b u<W.price (2*u)∨Plain b u W.r W.t W.z (W.price (2*u))
theorem price_mono(W:Trial)(hu:u≤v):W.price u≤W.price v:=
 Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
theorem price_add(W:Trial)(u v:ℕ):W.price (u+v)=W.price u+W.price v:=by
 unfold price
 ring
theorem Checked.positive(h:Checked W)(hu:0<u):0<W.price u:=by
 have:=h.rate
 unfold price
 positivity
theorem Checked.full(h:Checked W)(g:Concrete k f y)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card):
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 obtain⟨h₁,h₂⟩:=h.project u hu hw
 exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
  (show b≤W.width by unfold width;omega) (Nat.sub_le ..) h₁))
end Trial
end Aster71.Layers
end
end
/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
namespace Trial.Checked
variable{W:Trial}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
theorem descent(h:W.Checked)(g:Setup f y)(hh:Full f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=first_factor (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=paired hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.price_mono hu').trans hx
 rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=setup_lift L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,eval_base]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.Checked)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hx:W.price u≤T.card):
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hf:=h.full g hF hm hh hu hb hw hx
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.descent (L:=L) g.toSetup hf hp hd hb hw hx
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
  (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))
end Trial.Checked
end Aster71.Layers
end
end
/- AsterLocalPrime71 -/
section
/-! A physical prime of positive jet degree remains prime over the rational function field. Its divisibility also contracts. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den(k:Type) [Field k]:=
 (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem base_inj:Function.Injective toE:=
 MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem base_ne(h:H≠0):toE H≠0:=(map_ne_zero_iff _ base_inj).mpr h
theorem base_support(H:MvPolynomial Coord (Polynomial k)):
  (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem base_degree(H:MvPolynomial Coord (Polynomial k)):
  (toE H).totalDegree=H.totalDegree:=by rw[totalDegree,totalDegree,base_support]
def index(H:MvPolynomial Coord (Polynomial k)):=weightedTotalDegree Fin.val H
theorem base_index(H:MvPolynomial Coord (Polynomial k)):
  idx (toE H)=index H:=by
 unfold idx index weightedTotalDegree
 rw[base_support]
theorem disjoint(h:0<H.totalDegree):
  Disjoint (den k:Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}):=by
 apply Set.disjoint_left.mpr
 rintro _ ⟨p,hp,rfl⟩ hh
 have hn:MvPolynomial.C p≠(0:MvPolynomial Coord (Polynomial k)):=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
 obtain⟨F,hF⟩:=Ideal.mem_span_singleton.mp hh
 have h':H*F≠0:=hF ▸ hn
 have he:=congrArg MvPolynomial.totalDegree hF
 rw[totalDegree_C,totalDegree_mul_of_isDomain
  (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
 omega
theorem local_prime(h:Prime H)(hd:0<H.totalDegree):Prime (toE H):=by
 have hp:=IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
 exact(Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp
theorem local_dvd(h:Prime H)(hd:0<H.totalDegree):
  toE H∣toE F↔H∣F:=by
 have hc:=IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
  (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
 rw[Ideal.map_span,Set.image_singleton] at hc
 rw[←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
 rfl
end Aster71.Raw
end
end
/- AsterWide71 -/
section
/-! Introduce the physical variable as an additional monomial coordinate. This makes the exact weighted physical height a weighted total degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def flip:MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k):=
 eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=>Polynomial.C (MvPolynomial.X i))
theorem flip_C(p:Polynomial k):
  flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
 eval₂Hom_C ..
theorem flip_X(i:Coord):
  flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
   Polynomial.C (MvPolynomial.X i):=
 by rw[flip,MvPolynomial.eval₂Hom_X']
theorem flip_coeff(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
 induction F using MvPolynomial.induction_on generalizing a with
 | C p=>
  rw[flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
  split<;>simp
 | add F G ih ih'=>
  rw[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
 | mul_X F i ih=>
  rw[map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
  split<;>simp[ih]
def wide:MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k:=
 (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip
theorem wide_coeff(F:MvPolynomial Coord (Polynomial k))(n:ℕ)(a:Coord →₀ ℕ):
  (wide F).coeff (a.optionElim n)=(F.coeff a).coeff n:=by
 rw[←optionEquivLeft_coeff_coeff,←flip_coeff]
 change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a=_
 rw[AlgEquiv.apply_symm_apply]
theorem wide_ne(h:F≠0):wide F≠0:=by
 intro he
 apply h
 ext a n
 rw[←wide_coeff,he]
 simp
def weight(d:ℕ)(i:Option Coord):=i.elim 1 (fun _=>d)
theorem weight_eq(d n:ℕ)(a:Coord →₀ ℕ):
  Finsupp.weight (weight d) (a.optionElim n)=n+d*a.degree:=by
 rw[Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
  Finsupp.weight_eq_sum]
 simp only[weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
  Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
 exact congrArg (n+·) (sum_congr rfl (fun i _=>Nat.mul_comm ..))
end Aster71.Raw
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
/- Residue-specific polynomial evaluations. Below nine full periods the
original truncated convolution applies. Each longer sum is definitionally
equal to the corresponding finite list of rising factorials. -/
def na1J(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nb5S(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*23+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3484+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*19509+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1544+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4588+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20718+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1053+0))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*107+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5887+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21597+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*692+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*197+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7372+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22102+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9892+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*437+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*338+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9023+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22203+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*8173+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*263+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,338),(0,9023),(0,22203),(0,8173),(0,263)]] i
def nb5T(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*383+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*56907+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338617+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*290577+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*33452+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*64+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*582+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*65704+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*350964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*274664+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*28054+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*32+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*857+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*75351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*362091+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*258351+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1226+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*85861+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*371856+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*241806+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19246+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1713+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*97224+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*380149+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*225179+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15734+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2342+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*109432+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*386852+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*208632+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12742+0))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3144+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*122449+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*391889+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*192299+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10219+0))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4151+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*136236+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*395186+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*176316+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8111+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5401+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*150731+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*396701+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*160801+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6366+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],[(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]] i
def nes0(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3772+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*131587+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*181537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8797+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1080+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*82264+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*368819+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*247259+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20569+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1523+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*93351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*377606+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*230646+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16871+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2100+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*105286+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*384841+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*214061+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13711+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2839+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*118044+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*390434+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*197644+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11039+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],[(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]] i
def nes1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5213+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12663+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*853+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]] i
def nes2(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*80+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+0)))))))
  | 1=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))))
  | 2=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*60+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*60+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))))
  | 3=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*75+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i
def evalTail0(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (na1J ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nb5S ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nb5T ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nes0 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nes1 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nes2 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nCD7(n i:ℕ):na1J n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nCD8(n i:ℕ):nb5S n i=toneAt 5 n [[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,338),(0,9023),(0,22203),(0,8173),(0,263)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCD9(n i:ℕ):nb5T n i=toneAt 5 n [[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],[(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE0(n i:ℕ):nes0 n i=toneAt 5 n [[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],[(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE1(n i:ℕ):nes1 n i=toneAt 5 n [[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE2(n i:ℕ):nes2 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail0_eq(n m:ℕ):evalTail0 n m=applyChannels n m tailLane0:=by
 unfold evalTail0
 simp only[nCD7,nCD8,nCD9,nCE0,nCE1,nCE2]
 rfl
def nb5U(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nb5V(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*78+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5213+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21193+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*853+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*149+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6604+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21894+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*10804+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*549+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*263+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8173+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22203+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9023+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*338+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,263),(0,8173),(0,22203),(0,9023),(0,338)]] i
def nb5W(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*660+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*68821+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*354851+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*269221+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*26421+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*963+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78759+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*365534+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*252814+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21919+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1368+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*89557+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*374817+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*236227+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18027+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1898+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*101209+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*382584+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*219614+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14694+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2581+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*113691+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*388741+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*203121+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11866+0))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3446+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*126976+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*393196+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*186896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9486+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4529+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*141009+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*395899+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*171059+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7504+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],[(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]] i
def nes3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2581+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*113691+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*203121+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11866+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3446+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*126976+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*186896+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9486+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4529+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*141009+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*171059+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*7504+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*660+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*68821+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*354851+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*269221+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*26421+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*963+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78759+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*365534+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*252814+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21919+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1368+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*89557+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*374817+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*236227+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18027+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1898+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*101209+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*382584+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*219614+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14694+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],[(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]] i
def nes4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3484+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15439+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1544+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*53+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1053+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*107+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5887+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11717+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*692+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]] i
def nes5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*60+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*4+0))))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 2=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*80+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+0)))))))
  | 3=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i
def evalTail1(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nb5U ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nb5V ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nb5W ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nes3 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nes4 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nes5 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nCE3(n i:ℕ):nb5U n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nCE4(n i:ℕ):nb5V n i=toneAt 5 n [[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,263),(0,8173),(0,22203),(0,9023),(0,338)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE5(n i:ℕ):nb5W n i=toneAt 5 n [[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],[(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE6(n i:ℕ):nes3 n i=toneAt 5 n [[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],[(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE7(n i:ℕ):nes4 n i=toneAt 5 n [[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCE8(n i:ℕ):nes5 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail1_eq(n m:ℕ):evalTail1 n m=applyChannels n m tailLane1:=by
 unfold evalTail1
 simp only[nCE3,nCE4,nCE5,nCE6,nCE7,nCE8]
 rfl
def nb5X(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nb5Y(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*23+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3484+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*19509+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1544+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4588+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20718+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1053+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*107+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5887+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21597+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*692+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*197+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7372+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*22102+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9892+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*437+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)]] i
def nb5Z(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1080+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*82264+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*368819+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*247259+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20569+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1523+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*93351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*377606+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*230646+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16871+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2100+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*105286+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*384841+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*214061+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13711+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2839+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*118044+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*390434+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*197644+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11039+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3772+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*131587+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*394307+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*181537+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8797+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],[(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]] i
def nes6(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1713+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*97224+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*225179+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15734+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2342+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*109432+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*208632+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*12742+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3144+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*122449+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*192299+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*10219+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*136236+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*176316+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8111+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5401+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*150731+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*160801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6366+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*383+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*56907+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338617+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*290577+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*33452+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*64+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*582+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*65704+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*350964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*274664+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*28054+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*32+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*857+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*75351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*362091+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*258351+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1226+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*85861+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*371856+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*241806+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19246+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],[(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]] i
def nes7(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2188+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18028+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2573+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*8+0))))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3007+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16347+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1842+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*2+0))))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4012+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14532+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1277+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5213+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12663+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*853+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]] i
def nes8(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*80+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*24+0))))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*11+0))))))))
  | 2=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*60+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*4+0))))))))
  | 3=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i
def evalTail2(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nb5X ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nb5Y ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nb5Z ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nes6 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nes7 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nes8 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nCE9(n i:ℕ):nb5X n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nCF0(n i:ℕ):nb5Y n i=toneAt 5 n [[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF1(n i:ℕ):nb5Z n i=toneAt 5 n [[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],[(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF2(n i:ℕ):nes6 n i=toneAt 5 n [[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],[(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF3(n i:ℕ):nes7 n i=toneAt 5 n [[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF4(n i:ℕ):nes8 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail2_eq(n m:ℕ):evalTail2 n m=applyChannels n m tailLane2:=by
 unfold evalTail2
 simp only[nCE9,nCF0,nCF1,nCF2,nCF3,nCF4]
 rfl
end Aster71.Biv
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
/- Residue-specific polynomial evaluations. Below nine full periods the
original truncated convolution applies. Each longer sum is definitionally
equal to the corresponding finite list of rising factorials. -/
def nb50(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nb51(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*78+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5213+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21193+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*853+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*149+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6604+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21894+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*10804+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*549+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)]] i
def nb52(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*136236+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*176316+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8111+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5401+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*150731+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*160801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6366+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*383+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*56907+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338617+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*290577+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*33452+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*64+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*582+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*65704+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*350964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*274664+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*28054+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*32+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*857+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*75351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*362091+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*258351+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1226+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*85861+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*371856+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*241806+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19246+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1713+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*97224+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*380149+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*225179+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15734+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2342+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*109432+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*386852+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*208632+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12742+0))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3144+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*122449+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*391889+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*192299+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10219+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]] i
def nes9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1080+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*82264+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*247259+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*20569+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*9+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1523+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*93351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*230646+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*16871+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*3+0))))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2100+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*105286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*214061+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*13711+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2839+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*118044+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*197644+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11039+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3772+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*131587+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*181537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8797+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))))
  | 8=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))))
  | 9=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))))
  | 10=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]] i
def neu0(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1277+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20142+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4012+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*37+0))))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1842+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18787+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3007+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*15+0))))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2573+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*17198+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2188+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*5+0))))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3484+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15439+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1544+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*53+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1053+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*107+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5887+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11717+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*692+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))),0)
  | 9=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]] i
def neu1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*60+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*4+0)))))))))
  | 1=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*41+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*1+0)))))))))
  | 2=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*80+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*24+0))))))))
  | 3=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*11+0))))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i
def evalTail3(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nb50 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nb51 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nb52 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nes9 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (neu0 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (neu1 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nCF5(n i:ℕ):nb50 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nCF6(n i:ℕ):nb51 n i=toneAt 5 n [[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF7(n i:ℕ):nb52 n i=toneAt 5 n [[(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF8(n i:ℕ):nes9 n i=toneAt 5 n [[(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCF9(n i:ℕ):neu0 n i=toneAt 5 n [[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCG0(n i:ℕ):neu1 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail3_eq(n m:ℕ):evalTail3 n m=applyChannels n m tailLane3:=by
 unfold evalTail3
 simp only[nCF5,nCF6,nCF7,nCF8,nCF9,nCG0]
 rfl
def nb53(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nb54(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*338+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9023+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*8173+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*263+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*549+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*10804+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6604+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*149+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*12663+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5213+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*78+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1277+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*14532+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4012+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*37+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1842+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*16347+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3007+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2573+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18028+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2188+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*23+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3484+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*19509+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1544+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4588+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20718+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1053+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*107+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5887+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21597+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*692+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)]] i
def nb55(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3446+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*126976+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*186896+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9486+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4529+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*141009+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*171059+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*7504+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))),0)
  | 6=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*660+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*68821+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*354851+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*269221+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*26421+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*963+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78759+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*365534+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*252814+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21919+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1368+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*89557+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*374817+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*236227+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18027+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1898+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*101209+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*382584+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*219614+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14694+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2581+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*113691+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*388741+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*203121+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11866+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]] i
def neu2(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*660+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*68821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*269221+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*26421+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*26+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*963+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*78759+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*252814+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21919+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*11+0))))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1368+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*89557+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*236227+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*18027+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*4+0))))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1898+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*101209+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*219614+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*14694+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2581+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*113691+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*203121+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11866+0)))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3446+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*126976+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*186896+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9486+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4529+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*141009+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*171059+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*7504+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5867+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*155732+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396802+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*155732+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5867+0)))))))
  | 8=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*7504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*171059+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395899+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*141009+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4529+0)))))))
  | 9=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*9486+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*186896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*393196+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*126976+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3446+0)))))))
  | 10=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11866+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*203121+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*388741+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*113691+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2581+0)))))))
  | 11=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*14694+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*219614+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*382584+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*101209+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1898+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*18027+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*236227+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*374817+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*89557+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1368+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*11+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*21919+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*252814+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*365534+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*78759+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*963+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*26+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*26421+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*269221+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*354851+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*68821+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*660+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*53+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*31586+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*285286+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*342896+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*59741+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*438+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*99+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37459+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*300849+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*329809+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*51504+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*280+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*171+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*44087+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*315742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*315742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*44087+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*171+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*280+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*51504+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*329809+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*300849+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37459+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*99+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*438+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*59741+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*342896+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*285286+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*31586+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]] i
def neu3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*692+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11717+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21597+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5887+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*107+0))))))),0)
  | 1=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1053+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*13588+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20718+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4588+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*53+0))))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1544+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*15439+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19509+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3484+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*23+0))))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2188+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*17198+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18028+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2573+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*8+0))))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3007+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16347+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1842+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*2+0))))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4012+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20142+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*14532+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1277+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*78+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5213+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21193+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12663+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*853+0)))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))),0)
  | 9=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]] i
def neu4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*80+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*24+0)))))))))
  | 1=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*75+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*11+0)))))))))
  | 2=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*60+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*60+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*4+0)))))))))
  | 3=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*75+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*41+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*1+0)))))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i
def evalTail4(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nb53 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nb54 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nb55 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (neu2 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (neu3 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (neu4 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nCG1(n i:ℕ):nb53 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nCG2(n i:ℕ):nb54 n i=toneAt 5 n [[(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCG3(n i:ℕ):nb55 n i=toneAt 5 n [[(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCG4(n i:ℕ):neu2 n i=toneAt 5 n [[(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCG5(n i:ℕ):neu3 n i=toneAt 5 n [[(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCG6(n i:ℕ):neu4 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail4_eq(n m:ℕ):evalTail4 n m=applyChannels n m tailLane4:=by
 unfold evalTail4
 simp only[nCG1,nCG2,nCG3,nCG4,nCG5,nCG6]
 rfl
def nb56(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nb57(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*149+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6604+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21894+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10804+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*549+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*263+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*8173+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22203+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9023+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*338+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*437+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*9892+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*7372+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*197+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*692+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*11717+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5887+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*107+0)))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1053+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*13588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*53+0)))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1544+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*15439+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3484+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23+0)))))))
  | 6=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2188+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*17198+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2573+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 7=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*15+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3007+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*18787+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1842+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 8=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*37+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4012+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*20142+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1277+0))))))
  | 9=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*78+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5213+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*21193+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*853+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)]] i
def nb58(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2839+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*118044+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*197644+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11039+0)))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3772+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*131587+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*181537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8797+0)))))),0)
  | 2=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*145864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*165864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6934+0)))))),0)
  | 3=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6366+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*160801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*150731+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5401+0)))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8111+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*176316+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*136236+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4151+0)))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*10219+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*192299+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*122449+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3144+0)))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12742+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*208632+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*109432+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2342+0)))))),0)
  | 7=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15734+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*225179+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*97224+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1713+0)))))),0)
  | 8=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*19246+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*241806+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*85861+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1226+0)))))),0)
  | 9=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*14+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23336+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*258351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*75351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*857+0)))))),0)
  | 10=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*32+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*28054+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*274664+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*65704+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*582+0)))))),0)
  | 11=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*64+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*33452+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*290577+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*56907+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*383+0)))))),0)
  | 12=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*117+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*39574+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*305934+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*325184+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*48949+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*242+0)))))),0)
  | 13=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*200+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*46461+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*320571+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*310821+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*41801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*146+0)))))),0)
  | 14=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*323+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*54151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*334326+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*295686+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*35431+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*83+0)))))),0)
  | 15=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*500+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*62669+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*347049+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*279939+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29799+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*44+0)))))),0)
  | 16=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*746+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72037+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*358592+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*263742+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*24862+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*21+0)))))),0)
  | 17=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1080+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*82264+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*368819+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*247259+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20569+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*9+0)))))),0)
  | 18=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1523+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*93351+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*377606+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*230646+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*16871+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3+0)))))),0)
  | 19=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2100+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*105286+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*384841+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*214061+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13711+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]] i
def neu5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*383+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*56907+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*338617+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*290577+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*33452+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*64+0))))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*582+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*65704+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*350964+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*274664+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*28054+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*32+0))))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*857+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75351+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*362091+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*258351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*23336+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*14+0))))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1226+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*85861+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*371856+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*241806+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*19246+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*5+0))))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1713+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*97224+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*380149+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*225179+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15734+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))))
  | 5=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2342+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*109432+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*386852+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*208632+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*12742+0)))))))
  | 6=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3144+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*122449+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*391889+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*192299+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*10219+0)))))))
  | 7=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4151+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*136236+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*395186+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*176316+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8111+0)))))))
  | 8=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*5401+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*150731+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396701+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*160801+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6366+0)))))))
  | 9=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6934+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*165864+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*396404+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145864+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4934+0)))))))
  | 10=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8797+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*181537+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*394307+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*131587+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3772+0)))))))
  | 11=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11039+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*197644+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*390434+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*118044+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2839+0)))))))
  | 12=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*13711+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*214061+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*384841+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*105286+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2100+0)))))))
  | 13=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16871+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*230646+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*377606+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*93351+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1523+0)))))))
  | 14=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*9+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*20569+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*247259+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*368819+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*82264+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1080+0)))))))
  | 15=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*21+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24862+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*263742+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*358592+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72037+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*746+0)))))))
  | 16=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*44+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*29799+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*279939+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*347049+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*62669+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*500+0)))))))
  | 17=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*83+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*35431+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*295686+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*334326+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*54151+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*323+0)))))))
  | 18=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*146+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41801+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*310821+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*320571+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46461+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*200+0)))))))
  | 19=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*242+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*48949+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*325184+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*305934+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*39574+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*117+0)))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]] i
def neu6(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*338+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*9023+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*22203+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8173+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*263+0))))))),0)
  | 1=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*549+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*10804+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21894+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6604+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*149+0))))))),0)
  | 2=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*853+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*12663+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*21193+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*5213+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*78+0))))))),0)
  | 3=>((0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1277+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*14532+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*20142+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4012+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*37+0))))))),0)
  | 4=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1842+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16347+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18787+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*3007+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*15+0))))))),0)
  | 5=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*8+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2573+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*18028+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*17198+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2188+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*5+0))))))),0)
  | 6=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*3484+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*19509+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*15439+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1544+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*1+0))))))),0)
  | 7=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*53+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4588+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*20718+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*13588+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1053+0)))))),0)
  | 8=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*107+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*5887+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*21597+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*11717+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*692+0)))))),0)
  | 9=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*197+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*7372+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*22102+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*9892+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*437+0)))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]] i
def neu7(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*60+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*60+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*4+0))))))))))
  | 1=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*11+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*75+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*41+(((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120)*1+0))))))))))
  | 2=>(0,(0+(0+(0+(0+(0+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*24+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*80+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*24+0)))))))))
  | 3=>(0,(0+(0+(0+(0+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*41+(((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120)*75+(((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120)*11+0)))))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i
def evalTail5(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nb56 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nb57 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nb58 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (neu5 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (neu6 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (neu7 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nCG7(n i:ℕ):nb56 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nCG8(n i:ℕ):nb57 n i=toneAt 5 n [[(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCG9(n i:ℕ):nb58 n i=toneAt 5 n [[(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCH0(n i:ℕ):neu5 n i=toneAt 5 n [[(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCH1(n i:ℕ):neu6 n i=toneAt 5 n [[(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nCH2(n i:ℕ):neu7 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail5_eq(n m:ℕ):evalTail5 n m=applyChannels n m tailLane5:=by
 unfold evalTail5
 simp only[nCG7,nCG8,nCG9,nCH0,nCH1,nCH2]
 rfl
end Aster71.Biv
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
/- Residue-specific polynomial evaluations. Below nine full periods the
original truncated convolution applies. Each longer sum is definitionally
equal to the corresponding finite list of rising factorials. -/
def nbz1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nbz2(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*22+(((q+9)*(q+10)*(q+11)*(q+12)/24)*656+(((q+8)*(q+9)*(q+10)*(q+11)/24)*914+0))))
  | 1=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*48+(((q+9)*(q+10)*(q+11)*(q+12)/24)*850+(((q+8)*(q+9)*(q+10)*(q+11)/24)*712+0))))
  | 2=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*30+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*104+(((q+9)*(q+10)*(q+11)*(q+12)/24)*998+(((q+8)*(q+9)*(q+10)*(q+11)/24)*512+0))))
  | 3=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*24+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*194+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1088+(((q+8)*(q+9)*(q+10)*(q+11)/24)*326+0))))
  | 4=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*16+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*326+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1096+(((q+8)*(q+9)*(q+10)*(q+11)/24)*178+0))))
  | 5=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*10+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*504+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1010+(((q+8)*(q+9)*(q+10)*(q+11)/24)*80+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,22),(0,656),(0,914),(8,0)],[(0,48),(0,850),(0,712),(26,0)],[(0,104),(0,998),(0,512),(30,0)],[(0,194),(0,1088),(0,326),(24,0)],[(0,326),(0,1096),(0,178),(16,0)],[(0,504),(0,1010),(0,80),(10,0)]] i
def nbz3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*6+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*567+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2558+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1589+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*104+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*17+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*855+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2698+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1205+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*49+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*46+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1198+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2699+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*862+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*19+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*101+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1580+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2561+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*576+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*199+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1959+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2308+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*357+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*352+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2303+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1964+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*205+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(6,0),(567,0),(2558,0),(1589,0),(104,0)],[(17,0),(855,0),(2698,0),(1205,0),(49,0)],[(46,0),(1198,0),(2699,0),(862,0),(19,0)],[(101,0),(1580,0),(2561,0),(576,0),(6,0)],[(199,0),(1959,0),(2308,0),(357,0),(1,0)],[(352,0),(2303,0),(1964,0),(205,0)]] i
def neq8(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*20+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*2+(((q+9)*(q+10)*(q+11)*(q+12)/24)*34+(((q+8)*(q+9)*(q+10)*(q+11)/24)*34+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*8+(((q+9)*(q+10)*(q+11)*(q+12)/24)*44+(((q+8)*(q+9)*(q+10)*(q+11)/24)*20+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,20),(0,44),(0,8)],[(0,2),(0,34),(0,34),(0,2)],[(0,8),(0,44),(0,20)]] i
def neq9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4+0)),(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*37+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*52+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5+0))))))
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+0),(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*56+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*33+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))))
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+0),(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*61+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16+0)))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(4,0),(0,37),(0,52),(0,5)],[(1,0),(0,1),(0,56),(0,33),(0,1)],[(3,0),(0,16),(0,61),(0,16)]] i
def ner0(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*3+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+0)))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,1),(0,4),(0,3)],[(0,0),(0,3),(0,4),(0,1)]] i
def evalMain0(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nbz1 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nbz2 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nbz3 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (neq8 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (neq9 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (ner0 ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem nCB3(n i:ℕ):nbz1 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCB4(n i:ℕ):nbz2 n i=toneAt 4 n [[(0,22),(0,656),(0,914),(8,0)],[(0,48),(0,850),(0,712),(26,0)],[(0,104),(0,998),(0,512),(30,0)],[(0,194),(0,1088),(0,326),(24,0)],[(0,326),(0,1096),(0,178),(16,0)],[(0,504),(0,1010),(0,80),(10,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCB5(n i:ℕ):nbz3 n i=toneAt 5 n [[(6,0),(567,0),(2558,0),(1589,0),(104,0)],[(17,0),(855,0),(2698,0),(1205,0),(49,0)],[(46,0),(1198,0),(2699,0),(862,0),(19,0)],[(101,0),(1580,0),(2561,0),(576,0),(6,0)],[(199,0),(1959,0),(2308,0),(357,0),(1,0)],[(352,0),(2303,0),(1964,0),(205,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCB6(n i:ℕ):neq8 n i=toneAt 4 n [[(0,0),(0,20),(0,44),(0,8)],[(0,2),(0,34),(0,34),(0,2)],[(0,8),(0,44),(0,20)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nCB7(n i:ℕ):neq9 n i=toneAt 5 n [[(0,0),(4,0),(0,37),(0,52),(0,5)],[(1,0),(0,1),(0,56),(0,33),(0,1)],[(3,0),(0,16),(0,61),(0,16)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nCB8(n i:ℕ):ner0 n i=toneAt 5 n [[(0,0),(0,1),(0,4),(0,3)],[(0,0),(0,3),(0,4),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem evalMain0_eq(n m:ℕ):evalMain0 n m=applyChannels n m mainLane0:=by
 unfold evalMain0
 simp only[nCB3,nCB4,nCB5,nCB6,nCB7,nCB8]
 rfl
def nbz4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nbz5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*18+(((q+9)*(q+10)*(q+11)*(q+12)/24)*584+(((q+8)*(q+9)*(q+10)*(q+11)/24)*926+(((q+7)*(q+8)*(q+9)*(q+10)/24)*56+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*40+(((q+9)*(q+10)*(q+11)*(q+12)/24)*766+(((q+8)*(q+9)*(q+10)*(q+11)/24)*760+(((q+7)*(q+8)*(q+9)*(q+10)/24)*18+0)))))
  | 2=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*88+(((q+9)*(q+10)*(q+11)*(q+12)/24)*914+(((q+8)*(q+9)*(q+10)*(q+11)/24)*584+0))))
  | 3=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*166+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1016+(((q+8)*(q+9)*(q+10)*(q+11)/24)*410+0))))
  | 4=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*282+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1048+(((q+8)*(q+9)*(q+10)*(q+11)/24)*262+0))))
  | 5=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*6+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*440+(((q+9)*(q+10)*(q+11)*(q+12)/24)*998+(((q+8)*(q+9)*(q+10)*(q+11)/24)*152+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,18),(0,584),(0,926),(0,56)],[(0,40),(0,766),(0,760),(0,18)],[(0,88),(0,914),(0,584),(2,0)],[(0,166),(0,1016),(0,410),(8,0)],[(0,282),(0,1048),(0,262),(8,0)],[(0,440),(0,998),(0,152),(6,0)]] i
def nbz6(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*451+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2441+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1787+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*142+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*10+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*702+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2650+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1392+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*70+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*30+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1017+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2723+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1025+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*29+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*70+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1384+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2654+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*706+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*145+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1769+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2455+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*453+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*266+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*2144+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2144+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*270+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(3,0),(451,0),(2441,0),(1787,0),(142,0)],[(10,0),(702,0),(2650,0),(1392,0),(70,0)],[(30,0),(1017,0),(2723,0),(1025,0),(29,0)],[(70,0),(1384,0),(2654,0),(706,0),(10,0)],[(145,0),(1769,0),(2455,0),(453,0),(2,0)],[(266,0),(2144,0),(2144,0),(270,0)]] i
def ner1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*8+(((q+8)*(q+9)*(q+10)*(q+11)/24)*50+(((q+7)*(q+8)*(q+9)*(q+10)/24)*14+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*22+(((q+8)*(q+9)*(q+10)*(q+11)/24)*46+(((q+7)*(q+8)*(q+9)*(q+10)/24)*4+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*2+(((q+9)*(q+10)*(q+11)*(q+12)/24)*38+(((q+8)*(q+9)*(q+10)*(q+11)/24)*32+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,8),(0,50),(0,14)],[(0,0),(0,22),(0,46),(0,4)],[(0,2),(0,38),(0,32)]] i
def ner2(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*32+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*744+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1616+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*480+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*8+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*67+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*977+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1519+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*315+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*2+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*128+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1208+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1352+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*192+0))))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*225+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1403+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1147+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*104+0))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*360+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1552+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*912+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*52+0))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*12+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*537+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1625+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*683+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*23+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],[(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],[(0,0),(0,128),(0,1208),(0,1352),(0,192)],[(0,1),(0,225),(0,1403),(0,1147),(0,104)],[(0,4),(0,360),(0,1552),(0,912),(0,52)],[(0,12),(0,537),(0,1625),(0,683),(0,23)]] i
def ner3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*6+0)))))
  | 1=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2+0)))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,6),(0,2)]] i
def evalMain1(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nbz4 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nbz5 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nbz6 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (ner1 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (ner2 ((m-3*n)/6) ((m-3*n)%6)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (ner3 ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem nCB9(n i:ℕ):nbz4 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC0(n i:ℕ):nbz5 n i=toneAt 4 n [[(0,18),(0,584),(0,926),(0,56)],[(0,40),(0,766),(0,760),(0,18)],[(0,88),(0,914),(0,584),(2,0)],[(0,166),(0,1016),(0,410),(8,0)],[(0,282),(0,1048),(0,262),(8,0)],[(0,440),(0,998),(0,152),(6,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC1(n i:ℕ):nbz6 n i=toneAt 5 n [[(3,0),(451,0),(2441,0),(1787,0),(142,0)],[(10,0),(702,0),(2650,0),(1392,0),(70,0)],[(30,0),(1017,0),(2723,0),(1025,0),(29,0)],[(70,0),(1384,0),(2654,0),(706,0),(10,0)],[(145,0),(1769,0),(2455,0),(453,0),(2,0)],[(266,0),(2144,0),(2144,0),(270,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC2(n i:ℕ):ner1 n i=toneAt 4 n [[(0,0),(0,8),(0,50),(0,14)],[(0,0),(0,22),(0,46),(0,4)],[(0,2),(0,38),(0,32)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nCC3(n i:ℕ):ner2 n i=toneAt 5 n [[(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],[(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],[(0,0),(0,128),(0,1208),(0,1352),(0,192)],[(0,1),(0,225),(0,1403),(0,1147),(0,104)],[(0,4),(0,360),(0,1552),(0,912),(0,52)],[(0,12),(0,537),(0,1625),(0,683),(0,23)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC4(n i:ℕ):ner3 n i=toneAt 5 n [[(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,6),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem evalMain1_eq(n m:ℕ):evalMain1 n m=applyChannels n m mainLane1:=by
 unfold evalMain1
 simp only[nCB9,nCC0,nCC1,nCC2,nCC3,nCC4]
 rfl
def nbz7(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nbz8(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*14+(((q+9)*(q+10)*(q+11)*(q+12)/24)*512+(((q+8)*(q+9)*(q+10)*(q+11)/24)*938+(((q+7)*(q+8)*(q+9)*(q+10)/24)*120+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*32+(((q+9)*(q+10)*(q+11)*(q+12)/24)*682+(((q+8)*(q+9)*(q+10)*(q+11)/24)*808+(((q+7)*(q+8)*(q+9)*(q+10)/24)*62+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*72+(((q+9)*(q+10)*(q+11)*(q+12)/24)*830+(((q+8)*(q+9)*(q+10)*(q+11)/24)*656+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*138+(((q+9)*(q+10)*(q+11)*(q+12)/24)*944+(((q+8)*(q+9)*(q+10)*(q+11)/24)*494+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*238+(((q+9)*(q+10)*(q+11)*(q+12)/24)*1000+(((q+8)*(q+9)*(q+10)*(q+11)/24)*346+0))))
  | 5=>((0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))),(((q+10)*(q+11)*(q+12)*(q+13)/24)*376+(((q+9)*(q+10)*(q+11)*(q+12)/24)*986+(((q+8)*(q+9)*(q+10)*(q+11)/24)*224+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,14),(0,512),(0,938),(0,120)],[(0,32),(0,682),(0,808),(0,62)],[(0,72),(0,830),(0,656),(0,26)],[(0,138),(0,944),(0,494),(0,8)],[(0,238),(0,1000),(0,346)],[(0,376),(0,986),(0,224),(2,0)]] i
def nbz9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*352+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2303+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1972+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*196+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*5+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*568+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2569+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1580+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*102+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*18+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*853+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2708+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1199+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*46+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*46+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1199+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2708+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*853+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*18+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*102+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1580+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2569+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*568+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*196+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1972+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2303+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*352+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(1,0),(352,0),(2303,0),(1972,0),(196,0)],[(5,0),(568,0),(2569,0),(1580,0),(102,0)],[(18,0),(853,0),(2708,0),(1199,0),(46,0)],[(46,0),(1199,0),(2708,0),(853,0),(18,0)],[(102,0),(1580,0),(2569,0),(568,0),(5,0)],[(196,0),(1972,0),(2303,0),(352,0),(1,0)]] i
def ner4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*2+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*10+(((q+8)*(q+9)*(q+10)*(q+11)/24)*52+(((q+7)*(q+8)*(q+9)*(q+10)/24)*10+0)))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*26+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,2),(0,44),(0,26)],[(0,0),(0,10),(0,52),(0,10)],[(0,0),(0,26),(0,44),(0,2)]] i
def ner5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*25+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*52+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12+0))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*41+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+0))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*52+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*25+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,1),(0,25),(0,52),(0,12)],[(0,0),(0,4),(0,41),(0,41),(0,4)],[(0,0),(0,12),(0,52),(0,25),(0,1)]] i
def ner6(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*6+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*336+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1107+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*480+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*15+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*15+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*480+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1107+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*336+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*6+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*37+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*635+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1050+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*221+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*72+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*801+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*936+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*135+0))))))
  | 4=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*135+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*936+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*801+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*72+0))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*221+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1050+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*635+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*37+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],[(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],[(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],[(0,0),(0,72),(0,801),(0,936),(0,135)],[(0,0),(0,135),(0,936),(0,801),(0,72)],[(0,1),(0,221),(0,1050),(0,635),(0,37)]] i
def evalMain2(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nbz7 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nbz8 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nbz9 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (ner4 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (ner5 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (ner6 ((m-4*n)/6) ((m-4*n)%6)) else quiet) quiet))))))
theorem nCC5(n i:ℕ):nbz7 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC6(n i:ℕ):nbz8 n i=toneAt 4 n [[(0,14),(0,512),(0,938),(0,120)],[(0,32),(0,682),(0,808),(0,62)],[(0,72),(0,830),(0,656),(0,26)],[(0,138),(0,944),(0,494),(0,8)],[(0,238),(0,1000),(0,346)],[(0,376),(0,986),(0,224),(2,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC7(n i:ℕ):nbz9 n i=toneAt 5 n [[(1,0),(352,0),(2303,0),(1972,0),(196,0)],[(5,0),(568,0),(2569,0),(1580,0),(102,0)],[(18,0),(853,0),(2708,0),(1199,0),(46,0)],[(46,0),(1199,0),(2708,0),(853,0),(18,0)],[(102,0),(1580,0),(2569,0),(568,0),(5,0)],[(196,0),(1972,0),(2303,0),(352,0),(1,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCC8(n i:ℕ):ner4 n i=toneAt 4 n [[(0,0),(0,2),(0,44),(0,26)],[(0,0),(0,10),(0,52),(0,10)],[(0,0),(0,26),(0,44),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nCC9(n i:ℕ):ner5 n i=toneAt 5 n [[(0,0),(0,1),(0,25),(0,52),(0,12)],[(0,0),(0,4),(0,41),(0,41),(0,4)],[(0,0),(0,12),(0,52),(0,25),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nCD0(n i:ℕ):ner6 n i=toneAt 5 n [[(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],[(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],[(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],[(0,0),(0,72),(0,801),(0,936),(0,135)],[(0,0),(0,135),(0,936),(0,801),(0,72)],[(0,1),(0,221),(0,1050),(0,635),(0,37)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem evalMain2_eq(n m:ℕ):evalMain2 n m=applyChannels n m mainLane2:=by
 unfold evalMain2
 simp only[nCC5,nCC6,nCC7,nCC8,nCC9,nCD0]
 rfl
def nbA0(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((((q+10)*(q+11)*(q+12)/6)*16+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*256+0))),0)
  | 1=>((((q+10)*(q+11)*(q+12)/6)*32+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*176+0))),0)
  | 2=>((((q+10)*(q+11)*(q+12)/6)*64+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*112+0))),0)
  | 3=>((((q+10)*(q+11)*(q+12)/6)*112+(((q+9)*(q+10)*(q+11)/6)*400+(((q+8)*(q+9)*(q+10)/6)*64+0))),0)
  | 4=>((((q+10)*(q+11)*(q+12)/6)*176+(((q+9)*(q+10)*(q+11)/6)*368+(((q+8)*(q+9)*(q+10)/6)*32+0))),0)
  | 5=>((((q+10)*(q+11)*(q+12)/6)*256+(((q+9)*(q+10)*(q+11)/6)*304+(((q+8)*(q+9)*(q+10)/6)*16+0))),0)
  | _=>quiet
 | _=>toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i
def nbA1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*10+(((q+9)*(q+10)*(q+11)*(q+12)/24)*440+(((q+8)*(q+9)*(q+10)*(q+11)/24)*950+(((q+7)*(q+8)*(q+9)*(q+10)/24)*184+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*24+(((q+9)*(q+10)*(q+11)*(q+12)/24)*598+(((q+8)*(q+9)*(q+10)*(q+11)/24)*856+(((q+7)*(q+8)*(q+9)*(q+10)/24)*106+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*56+(((q+9)*(q+10)*(q+11)*(q+12)/24)*746+(((q+8)*(q+9)*(q+10)*(q+11)/24)*728+(((q+7)*(q+8)*(q+9)*(q+10)/24)*54+0)))))
  | 3=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*110+(((q+9)*(q+10)*(q+11)*(q+12)/24)*872+(((q+8)*(q+9)*(q+10)*(q+11)/24)*578+(((q+7)*(q+8)*(q+9)*(q+10)/24)*24+0)))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*194+(((q+9)*(q+10)*(q+11)*(q+12)/24)*952+(((q+8)*(q+9)*(q+10)*(q+11)/24)*430+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*312+(((q+9)*(q+10)*(q+11)*(q+12)/24)*974+(((q+8)*(q+9)*(q+10)*(q+11)/24)*296+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,10),(0,440),(0,950),(0,184)],[(0,24),(0,598),(0,856),(0,106)],[(0,56),(0,746),(0,728),(0,54)],[(0,110),(0,872),(0,578),(0,24)],[(0,194),(0,952),(0,430),(0,8)],[(0,312),(0,974),(0,296),(0,2)]] i
def nbA2(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*270+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2144+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2144+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*266+0))))),0)
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*453+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2455+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1769+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*145+0))))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*10+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*706+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2654+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1384+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*70+0))))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*29+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1025+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2723+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1017+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*30+0))))),0)
  | 4=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*70+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1392+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2650+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*702+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*10+0))))),0)
  | 5=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*142+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1787+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2441+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*451+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*3+0))))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(270,0),(2144,0),(2144,0),(266,0)],[(2,0),(453,0),(2455,0),(1769,0),(145,0)],[(10,0),(706,0),(2654,0),(1384,0),(70,0)],[(29,0),(1025,0),(2723,0),(1017,0),(30,0)],[(70,0),(1392,0),(2650,0),(702,0),(10,0)],[(142,0),(1787,0),(2441,0),(451,0),(3,0)]] i
def ner7(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)/24)*32+(((q+7)*(q+8)*(q+9)*(q+10)/24)*38+(((q+6)*(q+7)*(q+8)*(q+9)/24)*2+0))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*4+(((q+8)*(q+9)*(q+10)*(q+11)/24)*46+(((q+7)*(q+8)*(q+9)*(q+10)/24)*22+0)))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*14+(((q+8)*(q+9)*(q+10)*(q+11)/24)*50+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,0),(0,32),(0,38),(0,2)],[(0,0),(0,4),(0,46),(0,22)],[(0,0),(0,14),(0,50),(0,8)]] i
def ner8(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*23+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*683+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1625+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*537+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*12+0)))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*52+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*912+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1552+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*360+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*4+0)))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*104+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1147+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1403+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*225+(((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120)*1+0)))))))
  | 3=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*192+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1352+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1208+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*128+0))))))
  | 4=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*2+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*315+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1519+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*977+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*67+0))))))
  | 5=>(0,(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*8+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*480+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*1616+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*744+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*32+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],[(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],[(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],[(0,0),(0,192),(0,1352),(0,1208),(0,128)],[(0,2),(0,315),(0,1519),(0,977),(0,67)],[(0,8),(0,480),(0,1616),(0,744),(0,32)]] i
def ner9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6+0))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*6+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,0),(0,6),(0,2)]] i
def evalMain3(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nbA0 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nbA1 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nbA2 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (ner7 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (ner8 ((m-3*n)/6) ((m-3*n)%6)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (ner9 ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem nCD1(n i:ℕ):nbA0 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCD2(n i:ℕ):nbA1 n i=toneAt 4 n [[(0,10),(0,440),(0,950),(0,184)],[(0,24),(0,598),(0,856),(0,106)],[(0,56),(0,746),(0,728),(0,54)],[(0,110),(0,872),(0,578),(0,24)],[(0,194),(0,952),(0,430),(0,8)],[(0,312),(0,974),(0,296),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCD3(n i:ℕ):nbA2 n i=toneAt 5 n [[(0,0),(270,0),(2144,0),(2144,0),(266,0)],[(2,0),(453,0),(2455,0),(1769,0),(145,0)],[(10,0),(706,0),(2654,0),(1384,0),(70,0)],[(29,0),(1025,0),(2723,0),(1017,0),(30,0)],[(70,0),(1392,0),(2650,0),(702,0),(10,0)],[(142,0),(1787,0),(2441,0),(451,0),(3,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCD4(n i:ℕ):ner7 n i=toneAt 4 n [[(0,0),(0,0),(0,32),(0,38),(0,2)],[(0,0),(0,4),(0,46),(0,22)],[(0,0),(0,14),(0,50),(0,8)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nCD5(n i:ℕ):ner8 n i=toneAt 5 n [[(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],[(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],[(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],[(0,0),(0,192),(0,1352),(0,1208),(0,128)],[(0,2),(0,315),(0,1519),(0,977),(0,67)],[(0,8),(0,480),(0,1616),(0,744),(0,32)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nCD6(n i:ℕ):ner9 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,0),(0,6),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem evalMain3_eq(n m:ℕ):evalMain3 n m=applyChannels n m mainLane3:=by
 unfold evalMain3
 simp only[nCD1,nCD2,nCD3,nCD4,nCD5,nCD6]
 rfl
end Aster71.Biv
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
def evalMain(x m:ℕ):=
 match x%4 with
 | 0=>evalMain0 (x/4) m
 | 1=>evalMain1 (x/4) m
 | 2=>evalMain2 (x/4) m
 | 3=>evalMain3 (x/4) m
 | _=>quiet
theorem evalMain_eq(x m:ℕ):evalMain x m=report 4 mainNet x m:=by
 unfold evalMain report
 have h:=Nat.mod_lt x (by decide:0<4)
 generalize x%4=i at *
 interval_cases i
 · exact evalMain0_eq _ _
 · exact evalMain1_eq _ _
 · exact evalMain2_eq _ _
 · exact evalMain3_eq _ _
def evalTail(x m:ℕ):=
 match x%6 with
 | 0=>evalTail0 (x/6) m
 | 1=>evalTail1 (x/6) m
 | 2=>evalTail2 (x/6) m
 | 3=>evalTail3 (x/6) m
 | 4=>evalTail4 (x/6) m
 | 5=>evalTail5 (x/6) m
 | _=>quiet
theorem evalTail_eq(x m:ℕ):evalTail x m=report 6 tailNet x m:=by
 unfold evalTail report
 have h:=Nat.mod_lt x (by decide:0<6)
 generalize x%6=i at *
 interval_cases i
 · exact evalTail0_eq _ _
 · exact evalTail1_eq _ _
 · exact evalTail2_eq _ _
 · exact evalTail3_eq _ _
 · exact evalTail4_eq _ _
 · exact evalTail5_eq _ _
end Aster71.Biv
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterAltitude71 -/
section
/-! Exact physical heights, with the sharp lower bound supplied by a highest jet monomial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def altitude(d:ℕ)(F:MvPolynomial Coord (Polynomial k)):=
 weightedTotalDegree (weight d) (wide F)
theorem altitude_iff:
  altitude d F≤ m↔Height d m F:=by
 rw[altitude,cap_equiv]
 constructor
 · intro h a ha
   have hp:F.coeff a≠0:=mem_support_iff.mp ha
   have hi:a.optionElim (F.coeff a).natDegree∈(wide F).support:=by
    rw[mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
   simpa only[weight_eq] using h _ hi
 intro h a ha
 have hx:=mem_support_iff.mp ha
 conv at hx=>lhs;rw[←Finsupp.optionElim_some a,wide_coeff]
 have hn:F.coeff a.some≠0:=by
  intro hz
  exact hx (by rw[hz,Polynomial.coeff_zero])
 have hn':=h _ (mem_support_iff.mpr hn)
 rw[←Finsupp.optionElim_some a,weight_eq]
 exact(Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'
theorem ceiling(d:ℕ)(F:MvPolynomial Coord (Polynomial k)):
  Height d (altitude d F) F:=
 altitude_iff.mp le_rfl
theorem altitude_mul(hF:F≠0)(hG:G≠0)(d:ℕ):
  altitude d (F*G)=altitude d F+altitude d G:=by
 unfold altitude
 rw[map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]
theorem altitude_mono(hd:d≤n)(F:MvPolynomial Coord (Polynomial k)):
  altitude d F≤altitude n F:=by
 apply altitude_iff.mpr
 intro i hi
 exact(Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (ceiling n F i hi)
theorem altitude_degree(d:ℕ)(hF:F≠0):
  d*F.totalDegree≤altitude d F:=by
 obtain⟨i,hi,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
  (fun x=>x.sum fun _ a=>a)
 rw[totalDegree,he]
 have h₀:=ceiling d F i hi
 exact(Nat.le_add_left _ _).trans h₀
theorem altitude_factors(d:ℕ)(hF:F≠0)(hH:H∣F):
  altitude d H≤altitude d F:=by
 obtain⟨G,rfl⟩:=hH
 rw[altitude_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
 exact Nat.le_add_right ..
end Aster71.Raw
end
end
/- AsterSeed71 -/
section
/-! A short physical polynomial and its factors over the polynomial ring, with both jet degrees and exact physical heights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
theorem index_mul(hf:F≠0)(hg:G≠0):index (F*G)=index F+index G:=by
 let L:=FractionRing (Polynomial k)
 rw[←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (base_index F) (base_index G)
theorem index_le_degree(F:MvPolynomial Coord (Polynomial k)):
  index F≤3*F.totalDegree:=by
 let L:=FractionRing (Polynomial k)
 rw[←base_index (E:=L),←base_degree (E:=L) F]
 exact idx_le _
theorem degree_factor(hr:R≠0)(h:H∣R):H.totalDegree≤R.totalDegree:=by
 obtain⟨G,rfl⟩:=h
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
 exact Nat.le_add_right ..
theorem index_factor(hr:R≠0)(h:H∣R):index H≤ index R:=by
 obtain⟨G,rfl⟩:=h
 rw[index_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
 exact Nat.le_add_right ..
structure Seed(f:Family) (y:K→ Coord→E)
  (R:MvPolynomial Coord (Polynomial k)):Prop where
 ne:R≠0
 degree:R.totalDegree≤251
 order:index R≤109
 height:altitude 131994 R<186*178286
 vanishes:∀z∈f.labels,eval (y z) (toE R)=0
 count:264940000000000000=f.labels.card
structure Atom(R H:MvPolynomial Coord (Polynomial k)):Prop where
 prime:Prime H
 divides:H∣R
 positive:0< index H
namespace Atom
variable(h:Atom R H)
include h
theorem degree_pos:0<H.totalDegree:=by
 have:=index_le_degree H
 have:=h.positive
 omega
theorem typeCap:TypeCap (toE H) H.totalDegree (index H):=
 ⟨local_prime h.prime h.degree_pos,base_degree _,base_index _⟩
theorem short_height(hr:Seed f y R):altitude 131994 H<186*178286:=
 (altitude_factors _ hr.ne h.divides).trans_lt hr.height
theorem box(hr:Seed f y R):PolyBox k (186*178286) (toE H):=
 polyBox_map (altitude_iff.mp (h.short_height hr).le)
theorem degree(hr:Seed f y R):H.totalDegree≤251:=
 (degree_factor hr.ne h.divides).trans hr.degree
theorem bound(hr:Seed f y R):index H≤109:=
 (index_factor hr.ne h.divides).trans hr.order
theorem short(hr:Seed f y R):ShortEq k (toE H):=
 (h.box hr).short Dp ((base_degree H).le.trans (h.degree hr))
end Atom
end Aster71.Raw
end
end
/- AsterContactBox71 -/
section
/-! Physical polynomials in ordinary jet coordinates, with an optional cap on the third exponent. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
abbrev Shape:=Coord →₀ ℕ
abbrev Form(k:Type) [Field k]:=MvPolynomial Coord (Polynomial k)
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def ord(x:Shape):=Finsupp.weight Fin.val x
theorem ord_eq(x:Shape):ord x=x 1+2*x 2+3*x 3:=by
 rw[ord,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul]
 omega
theorem deg_eq(x:Shape):x.degree=x 0+x 1+x 2+x 3:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,add_assoc]
def entries(a w l:ℕ):Finset Shape:=
 (flat.region a w).toFinset.filter (fun x=>x 3≤l)
theorem entry:x∈entries a w l↔x.degree≤a∧ord x≤w∧x 3≤l:=by
 rw[entries,mem_filter,Set.mem_toFinset]
 unfold Box.region
 rw[Set.mem_ofPred_eq,flat_standard.first,flat_standard.second,←Finsupp.degree_eq_weight_one]
 unfold ord
 tauto
def box(k:Type)[Field k](a w l:ℕ):Submodule k (Form k):=
 (restrictSupport (Polynomial k) (↑(entries a w l):Set Shape)).restrictScalars k
theorem mem_box:F∈box k a w l↔ ∀x∈F.support,x∈entries a w l:=
 mem_restrictSupport_iff (Polynomial k)
theorem box_mono{a' w' l':ℕ}(ha:a≤a')(hw:w≤w')(hl:l≤l'):
  box k a w l≤box k a' w' l':=by
 intro F hF
 refine mem_box.mpr fun x hx=> ?_
 obtain⟨hb,hi,hj⟩:=entry.mp (mem_box.mp hF x hx)
 exact entry.mpr ⟨hb.trans ha,hi.trans hw,hj.trans hl⟩
theorem full_box:F∈box k a w w↔F.totalDegree≤a∧Raw.index F≤w:=by
 rw[mem_box,totalDegree,Raw.index,weightedTotalDegree,Finset.sup_le_iff,Finset.sup_le_iff]
 constructor
 · intro h
   exact⟨fun x hx=>(entry.mp (h x hx)).1,fun x hx=>(entry.mp (h x hx)).2.1⟩
 rintro ⟨ha,hw⟩ x hx
 have hi:ord x≤w:=hw _ hx
 exact entry.mpr ⟨ha _ hx,hi,by rw[ord_eq] at hi;omega⟩
end Aster71.Contact
end
end
/- AsterContactTube71 -/
section
/-! Local contact in ordinary derivative coordinates. The four output variables encode V, −W/2, R/6 and the remainder. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def localX(α:k):=Polynomial.X-Polynomial.C α
def lineX(α:k):Form k:=cc (localX α)
theorem lineX_ne(α:k):lineX α≠0:=
 (map_ne_zero_iff _ (C_injective _ _)).mpr (Polynomial.X_sub_C_ne_zero α)
def lead(α:k):Form k:=
 lineX α*xx 0+lineX α^2*xx 1+lineX α^3*xx 2+lineX α^4*xx 3
def unitJet(α:k):Jet (Form k):=
 ⟨lineX α,lead α,xx 0,-xx 1,xx 2⟩
theorem contact(α:k):(unitJet α).Hit:=by
 constructor
 · refine⟨xx 0+lineX α*xx 1+lineX α^2*xx 2+lineX α^3*xx 3,?_⟩
   simp only[unitJet,lead]
   ring
 · refine⟨xx 1+lineX α*xx 2+lineX α^2*xx 3,?_⟩
   simp only[Jet.L,unitJet,lead]
   ring
 · refine⟨xx 2+lineX α*xx 3,?_⟩
   simp only[Jet.M,Jet.L,unitJet,lead]
   ring
 · refine⟨xx 3,?_⟩
   simp only[Jet.N,Jet.M,Jet.L,unitJet,lead]
   ring
def tube(α β:k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2]
theorem tube_C(α β:k)(P:Polynomial k):tube α β (cc P)=cc P:=
 algHom_C _ _
theorem tube_X(α β:k)(i:Coord):tube α β (xx i) =
  ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2] i:=
 aeval_X _ _
def transfer(α β:k):Form k →ₗ[k] Form k:=
 (tube α β).toLinearMap.restrictScalars k
theorem transfer_eq(α β:k)(F:Form k):transfer α β F=tube α β F:=rfl
def closed(α:k)(m:ℕ):Ideal (Form k):=
 Ideal.span {lineX α^m}
def channel(α β:k)(m:ℕ):Form k →ₗ[k] (Form k ⧸ closed α m):=
 (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap.comp (transfer α β)
theorem channel_ker:
  F∈LinearMap.ker (channel α β m)↔lineX α^m∣tube α β F:=by
 rw[LinearMap.mem_ker]
 change Ideal.Quotient.mk (closed α m) (tube α β F)=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]
end Aster71.Contact
end
end
/- AsterColumns71 -/
section
/-! Count the selected low contact columns; the later-column elimination will show they span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def loss(w l m:ℕ)(x:Shape):=
 Tickets.fee w l m (x 0) (x 1) (x 2) (x 3)
def shifted(a w l m:ℕ):=
 (entries a w l).sigma (fun x=>range (loss w l m x))
def cost(a w l m:ℕ):=
 ∑x∈entries a w l,loss w l m x
theorem card_shifted(a w l m:ℕ):(shifted a w l m).card=cost a w l m:=by
 simp[shifted,card_sigma,cost]
abbrev Image(α:k) (m:ℕ):=Form k ⧸ closed α m
def project(α:k)(m:ℕ):Form k →ₗ[k] Image α m:=
 (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap
theorem project_zero:project α m F=0↔lineX α^m∣F:=by
 change Ideal.Quotient.mk (closed α m) F=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]
def col(α:k)(m:ℕ)(x:Shape)(i:ℕ):Image α m:=
 project α m ((unitJet α).raw i (x 0) (x 1) (x 2) (x 3))
def selected(α:k)(a w l m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(shifted a w l m)=>col α m j.val.1 j.val.2)
instance finite_selected:Module.Finite k (selected α a w l m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem selected_bound(α:k)(a w l m:ℕ):
  finrank k (selected α a w l m)≤cost a w l m:=by
 rw[selected,←card_shifted,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem col_mem(hx:x∈entries a w l)(hi:i<loss w l m x)(α:k):
  col α m x i∈selected α a w l m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
end Aster71.Contact
end
end
/- AsterColumnSpan71 -/
section
/-! Projection onto the required homogeneous part enforces the first cap throughout ticket elimination. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Koala73.Geometry.Halyard71
theorem line_hom(α:k)(n:ℕ):IsHomogeneous (lineX α^n) 0:=by
 simpa only[zero_mul,lineX] using (isHomogeneous_C (σ:=Coord) (localX α)).pow n
theorem lead_hom(α:k):IsHomogeneous (lead α) 1:=by
 have h₀:IsHomogeneous (lineX α) 0:=isHomogeneous_C Coord _
 unfold lead
 exact(((h₀.mul (isHomogeneous_X (Polynomial k) _)).add
  ((line_hom α 2).mul (isHomogeneous_X (Polynomial k) _))).add
   ((line_hom α 3).mul (isHomogeneous_X (Polynomial k) _))).add ((line_hom α 4).mul (isHomogeneous_X (Polynomial k) _))
theorem raw_hom(α:k)(h a b c d:ℕ):
  IsHomogeneous ((unitJet α).raw h a b c d) (a+b+c+d):=by
 have hv:IsHomogeneous ((unitJet α).v) 1:=isHomogeneous_X (Polynomial k) _
 have hw:IsHomogeneous ((unitJet α).w) 1:=(isHomogeneous_X (Polynomial k) _).neg
 have hz:IsHomogeneous ((unitJet α).z) 1:=isHomogeneous_X (Polynomial k) _
 simpa only[Jet.raw,unitJet,one_mul,zero_add] using
  ((((line_hom α h).mul ((lead_hom α).pow a)).mul (hv.pow b)).mul (hw.pow c)).mul (hz.pow d)
theorem raw_mem(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l):project α m ((unitJet α).raw h a b c d)∈selected α n w l m:=by
 let q:=a+b+c+d
 let U:=(selected α n w l m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 have hz:∀v,(unitJet α).t^m∣v→v∈V:=by
  intro v hv
  change project α m (homogeneousComponent q v)∈selected α n w l m
  have hh:project α m (homogeneousComponent q v)=0:=by
   rw[project_zero]
   change lineX α^m∣v at hv
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
   intro i
   rw[coeff_homogeneousComponent]
   split
   · exact hv i
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→h<Tickets.fee w l m a b c d →
   (unitJet α).raw h a b c d∈V:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈selected α n w l m
  rw[homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    exact col_mem (x:=vec a b c d) (entry.mpr
     ⟨by rw[deg_eq];exact he ▸ ha,by rw[ord_eq];exact hw,hd⟩) hh α
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.reduce (h:=h) (a:=a) (contact α) hz hs hw hd
 change project α m (homogeneousComponent q ((unitJet α).raw h a b c d))∈selected α n w l m at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
end Aster71.Contact
end
end
/- AsterColumnLift71 -/
section
/-! Scalar multiples, translation in the zeroth jet, and arbitrary physical polynomial coefficients. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem inner_smul(β:k)(F:Form k):
  β•F=cc (Polynomial.C β)*F:=by
 rw[Algebra.smul_def]
 rfl
theorem raw_succ(α:k)(h a b c d:ℕ):
  (unitJet α).raw (h+1) a b c d=lineX α*(unitJet α).raw h a b c d:=by
 simp only[unitJet,Jet.raw,pow_succ]
 ring
theorem raw_multiple(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈selected α n w l m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_mem α h m ha hw hd)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_multiple(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   selected α n w l m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_multiple α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
end Aster71.Contact
end
end
/- AsterLocalUpper71 -/
section
/-! The local map on the full polynomial box has rank at most the ticket fee. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem mono_eq(x:Shape)(P:Polynomial k):monomial x P =
  cc P*xx 0^(x 0)*xx 1^(x 1)*xx 2^(x 2)*xx 3^(x 3):=by
 rw[monomial_eq,x.prod_fintype _ (fun _=>pow_zero _)]
 simp[Fin.prod_univ_succ,mul_assoc]
theorem mono_mem(α β:k)(m:ℕ)(hx:x∈entries a w l)(P:Polynomial k):
  channel α β m (monomial x P)∈selected α a w l m:=by
 obtain⟨ha,hw,hl⟩:=entry.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
  Matrix.head_cons,Matrix.tail_cons]
 have ht:=shifted_multiple α β m ha hw hl (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def rangeAt(α β:k)(a w l m:ℕ):Submodule k (Image α m):=
 (box k a w l).map (channel α β m)
theorem upper(α β:k)(a w l m:ℕ):
  rangeAt α β a w l m≤ selected α a w l m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_mem α β m (mem_box.mp hF x hx) _
instance finite_rangeAt:Module.Finite k (rangeAt α β a w l m):=
 Module.Finite.of_injective (Submodule.inclusion (upper ..))
  (Submodule.inclusion_injective _)
theorem upper_dim(α β:k)(a w l m:ℕ):
  finrank k (rangeAt α β a w l m)≤cost a w l m:=
 (Submodule.finrank_mono (upper ..)).trans (selected_bound ..)
end Aster71.Contact
end
end
/- AsterTape71 -/
section
/-! A polynomial coefficient space with independent finite lengths in the physical variable. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{S:Finset Shape}{g:Shape→ℕ}
abbrev Tape(k:Type) [Field k] (S:Finset Shape) (g:Shape→ℕ):=
 (x:S)→ Polynomial.degreeLT k (g x.val)
def pack(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Tape k S g →ₗ[k] Form k where
 toFun v:= ∑x:S,monomial x.val (v x).val
 map_add' v w:=by
  simp only[Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
 map_smul' c v:=by
  simp only[Pi.smul_apply,SetLike.mk_smul_mk,Submodule.coe_smul_of_tower,
   RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem pack_coeff(v:Tape k S g)(x:S):
  (pack k S g v).coeff x.val=(v x).val:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
 simp
theorem pack_out(v:Tape k S g)(hx:x∉S):
  (pack k S g v).coeff x=0:=by
 simp only[pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
 refine sum_eq_zero fun y _=> ?_
 split
 · next he=>exact False.elim (hx (he ▸ y.property))
 rfl
theorem pack_inj(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  Function.Injective (pack k S g):=by
 intro x y he
 ext i:1
 exact Subtype.ext (by rw[←pack_coeff,he,pack_coeff])
def seriesSpace(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):=
 LinearMap.range (pack k S g)
instance tape_finite:Module.Finite k (Tape k S g):=by
 have(x:S):Module.Finite k (Polynomial.degreeLT k (g x.val)):=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
   (Polynomial.degreeLTEquiv k (g x.val)).injective
 unfold Tape
 infer_instance
instance space_finite:Module.Finite k (seriesSpace k S g):=by
 unfold seriesSpace
 infer_instance
theorem tape_dim(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  finrank k (Tape k S g)= ∑x∈S,g x:=by
 unfold Tape
 rw[Module.finrank_pi_fintype]
 simp only[(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
 exact Finset.sum_attach _ _
theorem series_dim(k:Type)[Field k](S:Finset Shape)(g:Shape→ℕ):
  finrank k (seriesSpace k S g)= ∑x∈S,g x:=by
 rw[seriesSpace,LinearMap.finrank_range_of_inj (pack_inj ..),tape_dim]
end Aster71.Contact
end
end
/- AsterPhysicalSpace71 -/
section
/-! An exact support description and dimension formula for a physical height cutoff. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{S:Finset Shape}{g:Shape→ℕ}
theorem series_mem:F∈seriesSpace k S g↔
  ∀x∈F.support,x∈S∧(F.coeff x).natDegree<g x:=by
 constructor
 · rintro ⟨v,rfl⟩ x hx
   have he:=mem_support_iff.mp hx
   have hs:x∈S:=by
    by_contra hh
    exact he (pack_out v hh)
   refine⟨hs,?_⟩
   rw[Polynomial.natDegree_lt_iff_degree_lt he,←Polynomial.mem_degreeLT]
   have ht:=pack_coeff v ⟨x,hs⟩
   exact ht.symm ▸ (v ⟨x,hs⟩).property
 intro h
 have hc (x:S):F.coeff x∈Polynomial.degreeLT k (g x):=by
  by_cases hx:x.val∈F.support
  · rw[Polynomial.mem_degreeLT,←Polynomial.natDegree_lt_iff_degree_lt (mem_support_iff.mp hx)]
    exact(h _ hx).2
  rw[notMem_support_iff.mp hx]
  exact Submodule.zero_mem _
 let v:Tape k S g:=fun x=>⟨_,hc x⟩
 refine⟨v,?_⟩
 ext x:1
 by_cases hx:x∈S
 · exact pack_coeff v ⟨x,hx⟩
 rw[pack_out v hx]
 exact(notMem_support_iff.mp (fun he=>hx (h _ he).1)).symm
def physical(k:Type)[Field k](a w l d n:ℕ):=
 seriesSpace k (entries a w l) (fun x=>n-d*x.degree)
def columns(a w l d n:ℕ):=
 ∑x∈entries a w l,(n-d*x.degree)
instance physical_finite:Module.Finite k (physical k a w l d n):=space_finite
theorem physical_dim(k:Type)[Field k](a w l d n:ℕ):
  finrank k (physical k a w l d n)=columns a w l d n:=series_dim ..
theorem phys_mem:F∈physical k a w l d n↔
  ∀x∈F.support,x∈entries a w l∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[physical,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem phys_le:physical k a w l d n≤box k a w l:=
 fun _ hF=>mem_box.mpr fun x hx=>(phys_mem.mp hF x hx).1
theorem physical_iff(hn:0<n):
  F∈physical k a w l d n↔F∈box k a w l∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨phys_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(phys_mem.mp h _ hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact phys_mem.mpr fun x hx=>⟨mem_box.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
end Aster71.Contact
end
end
/- AsterConstraint71 -/
section
/-! Rank inequalities for a simultaneous collection of constraints with varying codomains. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M N I:Type} [AddCommGroup M][Module k M][AddCommGroup N][Module k N]
 {V W:Submodule k M} [Module.Finite k V][Module.Finite k W]
 {P:I→Type} [∀i,AddCommGroup (P i)] [∀i,Module k (P i)][Fintype I]
theorem cut_dim(g:M →ₗ[k] N)(h:∀x∈V,g x=0→x∈W):
  finrank k V≤finrank k (V.map g)+finrank k W:=by
 let f:=g.domRestrict V
 let b:=V.subtype.comp (LinearMap.ker f).subtype
 have hb:Function.Injective b:=
  (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
 have hf:LinearMap.range b≤W:=by
  rintro _ ⟨x,rfl⟩
  exact h x.val x.val.property (LinearMap.mem_ker.mp x.property)
 have hr:=Submodule.finrank_mono hf
 rw[LinearMap.finrank_range_of_inj hb] at hr
 rw[←LinearMap.range_domRestrict,←f.finrank_range_add_finrank_ker]
 exact Nat.add_le_add_left hr _
theorem pi_dim(g:∀i,M →ₗ[k] P i)(V:Submodule k M)[Module.Finite k V]:
  finrank k (V.map (LinearMap.pi g))≤ ∑i,finrank k (V.map (g i)):=by
 let f (i:I):=(g i).domRestrict V
 let F:=LinearMap.pi fun i=>(f i).rangeRestrict
 let G:(∀i,LinearMap.range (f i)) →ₗ[k] (∀i,P i):=
  LinearMap.pi fun i=>(LinearMap.range (f i)).subtype.comp (LinearMap.proj i)
 have hh:V.map (LinearMap.pi g)≤LinearMap.range G:=by
  rintro _ ⟨x,hx,rfl⟩
  exact⟨F ⟨x,hx⟩,rfl⟩
 have hr:=(Submodule.finrank_mono hh).trans G.finrank_range_le
 rw[Module.finrank_pi_fintype] at hr
 refine hr.trans_eq (sum_congr rfl fun i _=> ?_)
 rw[←LinearMap.range_domRestrict]
theorem simultaneous(g:∀i,M →ₗ[k] P i)(h:∀x∈V,(∀i,g i x=0)→x∈W):
  finrank k V≤(∑i,finrank k (V.map (g i)))+finrank k W:=
 (cut_dim (LinearMap.pi g) (fun x hx he=>h x hx (fun i=>congrFun he i))).trans
  (Nat.add_le_add_right (pi_dim g V) _)
end Aster71.Contact
end
end
/- AsterVault71 -/
section
/-! Filter the simultaneous physical kernel by height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
def accepts(pin msg:ι→k)(m:ℕ)(F:Form k):=
 ∀i,lineX (pin i)^m∣tube (pin i) (msg i) F
def vault(pin msg:ι→k)(m a w l d n:ℕ):=
 physical k a w l d n⊓LinearMap.ker (LinearMap.pi fun i=>channel (pin i) (msg i) m)
theorem mem_vault:
  F∈vault pin msg m a w l d n↔F∈physical k a w l d n∧accepts pin msg m F:=by
 rw[vault,Submodule.mem_inf,LinearMap.mem_ker]
 exact and_congr_right' (show _↔_ from
  ⟨fun he i=>channel_ker.mp (LinearMap.mem_ker.mpr (congrFun he i)),
   fun hx=>funext fun i=>LinearMap.mem_ker.mp (channel_ker.mpr (hx i))⟩)
instance vault_finite:Module.Finite k (vault pin msg m a w l d n):=by
 let h:IsNoetherian k (physical k a w l d n):=isNoetherian_of_isNoetherianRing_of_finite k (physical k a w l d n)
 exact Module.Finite.of_injective (Submodule.inclusion (inf_le_left:
  vault pin msg m a w l d n≤physical k a w l d n))
  (Submodule.inclusion_injective _)
theorem vault_zero(pin msg:ι→k)(m a w l d:ℕ):
  vault pin msg m a w l d 0= ⊥ := by
 apply eq_bot_iff.mpr
 intro F hF
 obtain⟨hp,_⟩:=mem_vault.mp hF
 rw[Submodule.mem_bot]
 by_contra he
 obtain⟨x,hx⟩:=support_nonempty.mpr he
 exact Nat.not_lt_zero _ (phys_mem.mp hp _ hx).2
theorem vault_bound[Fintype ι](pin msg:ι→k)(m a w l d n:ℕ):
  columns a w l d n≤Fintype.card ι*cost a w l m+finrank k (vault pin msg m a w l d n):=by
 rw[←physical_dim k]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=physical k a w l d n)
  (W:=vault pin msg m a w l d n) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>mem_vault.mpr
   ⟨hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (show _≤rangeAt (pin i) (msg i) a w l m from Submodule.map_mono phys_le)).trans (upper_dim ..)
theorem pick[Fintype ι](pin msg:ι→k)
  (hh:Fintype.card ι*cost a w l m<columns a w l d n):
  ∃F∈vault pin msg m a w l d n,F≠0:=by
 by_contra! he
 have hz:vault pin msg m a w l d n= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 have ht:=vault_bound pin msg m a w l d n
 rw[hz,finrank_bot,Nat.add_zero] at ht
 exact hh.not_ge ht
end Aster71.Contact
end
end
/- AsterRowLoop71 -/
section
/-! A common row order for the physical source, local fee and auxiliary moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Koala73.Geometry.Halyard71
def loop(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>loop f n+f n
theorem loop_eq(f:ℕ→ℕ)(n:ℕ):loop f n= ∑x∈range n,f x:=by
 induction n with
 | zero=>simp[loop]
 | succ n ih=>rw[loop,ih,sum_range_succ]
def rows(w l:ℕ)(g:ℕ→ℕ→ℕ→ℕ):=
 loop (fun d=>if d≤l then
  loop (fun c=>loop (fun b=>g b c d) (w-3*d-2*c+1)) ((w-3*d)/2+1) else 0)
  (w/3+1)
theorem rows_eq{g:ℕ→ℕ→ℕ→ℕ}{f:Shape→ℕ}
  (he:∀b c d,b+2*c+3*d≤w→d≤l →
   g b c d= ∑i∈range (a+1-(b+c+d)),f (vec i b c d)):
  rows w l g= ∑x∈entries a w l,f x:=by
 rw[entries,sum_filter,sum_subtype _ (p:=fun x=>x∈flat.region a w)
  (fun _=>Set.mem_toFinset)]
 rw[region_sum (standardS flat_standard) (standardT flat_standard) Dp a w (fun x=>if x 3≤l then f x else 0)]
 simp only[rows,loop_eq,weights,one_mul]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 split
 · rename_i hh
   refine sum_congr rfl fun c hc=>sum_congr rfl fun b hb=> ?_
   rw[mem_range] at hc hb
   rw[he _ _ _ (by omega) hh,show b+c+d=d+c+b by omega]
   refine sum_congr rfl fun i _=> ?_
   rw[ite_eq_left (show vec i b c d 3≤l from hh)]
 rename_i hh
 symm
 refine sum_eq_zero fun c _=>sum_eq_zero fun b _=>sum_eq_zero fun i _=> ?_
 exact ite_eq_right (show ¬vec i b c d 3≤l from hh)
end Aster71.Contact
end
end
/- AsterSheetRows71 -/
section
/-! Identify the generated width faces with the physical row loops. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Koala73.Pivot7101
def stack(w:ℕ):=(range (w/3+1)).sigma fun d=>
 (range ((w-3*d)/2+1)).sigma fun c=>range (w-3*d-2*c+1)
theorem rows_eq_stack(w:ℕ)(f:ℕ→ℕ→ℕ→ℕ):
  Contact.rows w w f =
   ∑x∈stack w,f x.2.2 x.2.1 x.1:=by
 simp only[stack,sum_sigma,Contact.rows,loop_eq]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[ite_eq_left (by omega)]
theorem to_sheet(w:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(F:Cell→ℤ)
  (h:∀b c d s,b+2*c+3*d+s=w→(f b c d:ℤ)=F (b,c,d,s)):
  (Contact.rows w w f:ℤ)= ∑x∈sheets w,F x:=by
 rw[rows_eq_stack,Nat.cast_sum]
 symm
 refine sum_nbij' (fun x=>⟨x.2.2.1,x.2.1,x.1⟩)
  (fun x=>(x.2.2,x.2.1,x.1,w-(x.2.2+2*x.2.1+3*x.1))) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨b,c,d,s⟩ hx
   rw[sheet_mem] at hx
   simp only[stack,mem_sigma,mem_range]
   omega
 · rintro ⟨d,c,b⟩ hx
   simp only[stack,mem_sigma,mem_range] at hx
   rw[sheet_mem]
   change b+2*c+3*d+(w-(b+2*c+3*d))=w
   omega
 · rintro ⟨b,c,d,s⟩ hx
   rw[sheet_mem] at hx
   simp only[Prod.mk.injEq,true_and]
   omega
 · rintro ⟨d,c,b⟩ _
   rfl
 rintro ⟨b,c,d,s⟩ hx
 exact(h b c d s (sheet_mem.mp hx)).symm
theorem cost_series(ha:w≤a)(m:ℕ):
  (cost a w w m:ℤ)=pick w m mainCap-pick w (w+m-a) tailCap:=by
 rw[←fee_eq ha]
 let f b c d:= ∑i∈range (a+1-(b+c+d)),Tickets.fee w w m i b c d
 have he:Contact.rows w w f=cost a w w m:=by
  refine rows_eq fun _ _ _ _ _=>rfl
 rw[←he]
 refine to_sheet _ _ _ fun b c d s hx=> ?_
 simp only[f,charge,Nat.cast_sum,Tickets.fee,Tickets.unbounded (by omega:b+2*c+3*d≤w),
  discount,gap,show w-(b+2*c+3*d)=s by omega]
end Aster71.Biv
end
end
/- AsterCostFast71 -/
section
/-! Closed constant-size rank formula for every box with total degree at least its width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def asNat(x:Note):=x.1-x.2
theorem asNat_eq{x:Note}(h:tone x=(n:ℤ)):asNat x=n:=by
 unfold asNat
 unfold tone at h
 omega
def costFast(a w m:ℕ):=
 asNat (blend (evalMain m w) (invert (evalTail w (w+m-a))))
theorem cost_fast(ha:w≤a)(m:ℕ):
  Contact.cost a w w m=costFast a w m:=by
 have hg:pick w m mainCap=tone (report 4 mainNet m w):=
  Frame.read main_valid main_passed m w
 have hy:pick w (w+m-a) tailCap=tone (report 6 tailNet w (w+m-a)):=
  Frame.read tail_valid tail_passed w (w+m-a)
 symm
 apply asNat_eq
 rw[tone_blend,tone_invert,evalMain_eq,evalTail_eq,cost_series ha,hg,hy,sub_eq_add_neg]
theorem primary_cost:Contact.cost 7619 3284 3284 5684=9479105921458166:=by
 rewrite [cost_fast Dp]
 decide+kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem reserve_cost:Contact.cost 144500 63000 63000 107530=23712371000258606425945:=by
 rewrite [cost_fast Dp]
 decide+kernel
end Aster71.Biv
end
end
/- AsterTotals71 -/
section
/-! Transfer physical box counts and degree weights to the width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Koala73.Geometry.Halyard71
theorem prefix_le{x:Cell}(hx:x∈sheets w):prefixDegree x≤w:=by
 rcases x with ⟨b,c,d,s⟩
 rw[sheet_mem] at hx
 change b+c+d≤w
 omega
theorem sheet_transfer(a w:ℕ)(f:Shape→ℕ)(F:Cell→ℕ)
  (h:∀b c d s,b+2*c+3*d+s=w →
   ∑i∈range (a+1-(b+c+d)),f (vec i b c d)=F (b,c,d,s)):
  ∑x∈Contact.entries a w w,f x= ∑x∈sheets w,F x:=by
 let g b c d:= ∑i∈range (a+1-(b+c+d)),f (vec i b c d)
 have he:Contact.rows w w g= ∑x∈Contact.entries a w w,f x:=rows_eq fun _ _ _ _ _=>rfl
 rw[←he]
 apply Nat.cast_injective (R:=ℤ)
 rw[Nat.cast_sum]
 exact to_sheet _ _ (fun x=>(F x:ℤ)) fun b c d s hx=>congrArg Nat.cast (h b c d s hx)
def sizeBox(a w:ℕ):=(Contact.entries a w w).card
def degBox(a w:ℕ):= ∑x∈Contact.entries a w w,x.degree
def derBox(a w:ℕ):= ∑x∈Contact.entries a w w,(x 1+x 2+x 3)
def poleBox(a w:ℕ):= ∑x∈sheets w,(a-prefixDegree x+2).choose 3
theorem size_sheet(a w:ℕ):
  sizeBox a w= ∑x∈sheets w,(a+1-prefixDegree x):=by
 have hh:sizeBox a w=∑_∈Contact.entries a w w,(1:ℕ):=by simp[sizeBox]
 rw[hh]
 refine sheet_transfer _ _ _ _ fun b c d s _=> ?_
 rw[sum_const,card_range,smul_eq_mul,mul_one]
 rfl
theorem deg_sheet(a w:ℕ):
  degBox a w= ∑x∈sheets w,∑i∈range (a+1-prefixDegree x),(i+prefixDegree x):=by
 refine sheet_transfer _ _ _ _ fun b c d s _=> ?_
 refine sum_congr rfl fun i _=> ?_
 rw[deg_eq]
 change i+b+c+d=i+(b+c+d)
 omega
theorem der_sheet(a w:ℕ):
  derBox a w= ∑x∈sheets w,(a+1-prefixDegree x)*prefixDegree x:=by
 refine sheet_transfer _ _ _ _ fun b c d s _=> ?_
 change ∑_∈range (a+1-(b+c+d)),(b+c+d)=(a+1-(b+c+d))*(b+c+d)
 rw[sum_const,card_range,smul_eq_mul]
end Aster71.Biv
end
end
/- AsterRowTotals71 -/
section
/-! Telescoping first and cubic sums on the pure-variable fiber. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem deg_tally(hp:p≤a):
  2*(∑i∈range (a+1-p),(i+p))+p^2=a*(a+1)+p:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hp
 rw[show p+k+1-p=k+1 by omega,sum_add_distrib,sum_const,card_range,smul_eq_mul,
  Nat.mul_add 2,mul_comm 2 (∑i∈range (k+1),i),sum_range_id_mul_two,Nat.add_sub_cancel]
 ring
theorem choose_tally(k:ℕ):6*(k+2).choose 3=k*(k+1)*(k+2):=by
 have hh:=Nat.descFactorial_eq_factorial_mul_choose (k+2) 3
 rw[show Nat.factorial 3=6 from rfl] at hh
 rw[←hh,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_zero,show k+2-2=k by omega,show k+2-1=k+1 by omega,Nat.sub_zero]
 ring
theorem pole_tally(hp:p≤a):
  6*(a-p+2).choose 3+(3*a^2+6*a+2)*p+p^3=a*(a+1)*(a+2)+(3*a+3)*p^2:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hp
 rw[Nat.add_sub_cancel_left,choose_tally]
 ring
def massFast(a w:ℕ):=(a+1)*momentN 0 w-momentN 1 w
def degFast(a w:ℕ):=(a*(a+1)*momentN 0 w+momentN 1 w-momentN 2 w)/2
def derFast(a w:ℕ):=(a+1)*momentN 1 w-momentN 2 w
def poleFast(a w:ℕ):=
 (a*(a+1)*(a+2)*momentN 0 w+(3*a+3)*momentN 2 w -
  ((3*a^2+6*a+2)*momentN 1 w+momentN 3 w))/6
theorem mass_fast(ha:w≤a):sizeBox a w=massFast a w:=by
 have he:sizeBox a w+momentN 1 w=(a+1)*momentN 0 w:=by
  rw[size_sheet,←moment_eq Dp,←moment_eq Dp,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(prefix_le hx).trans ha
  rw[pow_one,pow_zero,mul_one]
  omega
 rw[massFast,←he,Nat.add_sub_cancel]
theorem deg_fast(ha:w≤a):degBox a w=degFast a w:=by
 have he:2*degBox a w+momentN 2 w=a*(a+1)*momentN 0 w+momentN 1 w:=by
  rw[deg_sheet,←moment_eq Dp,←moment_eq Dp,←moment_eq Dp,
   mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  rw[pow_zero,mul_one,pow_one]
  exact deg_tally ((prefix_le hx).trans ha)
 rw[degFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]
end Aster71.Biv
end
end
/- AsterGeneralTotals71 -/
section
/-! Physical source costs, pole weights and the linear bound for positive-part columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem der_fast(ha:w≤a):derBox a w=derFast a w:=by
 have he:derBox a w+momentN 2 w=(a+1)*momentN 1 w:=by
  rw[der_sheet,←moment_eq Dp,←moment_eq Dp,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(prefix_le hx).trans ha
  rw[pow_one,sq,←add_mul,Nat.sub_add_cancel (by omega)]
 rw[derFast,←he,Nat.add_sub_cancel]
theorem pole_fast(ha:w≤a):poleBox a w=poleFast a w:=by
 have he:6*poleBox a w+((3*a^2+6*a+2)*momentN 1 w+momentN 3 w)=
   a*(a+1)*(a+2)*momentN 0 w+(3*a+3)*momentN 2 w:=by
  simp only[poleBox,←moment_eq (by decide:0≤3),←moment_eq (by decide:1≤3),
   ←moment_eq (by decide:2≤3),←moment_eq (by decide:3≤3),mul_sum,←sum_add_distrib,
   pow_zero,mul_one,pow_one]
  refine sum_congr rfl fun x hx=> ?_
  rw[←add_assoc,pole_tally ((prefix_le hx).trans ha)]
 rw[poleFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]
theorem linear_lower(a w d n:ℕ):
  n*sizeBox a w≤Contact.columns a w w d n+d*degBox a w:=by
 rw[sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem linear_exact(hn:d*a≤n)(w:ℕ):
  n*sizeBox a w=Contact.columns a w w d n+d*degBox a w:=by
 rw[sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm
theorem linear_fast(ha:w≤a)(hn:d*a≤n):
  Contact.columns a w w d n=n*massFast a w-d*degFast a w:=by
 rw[←mass_fast ha,←deg_fast ha,linear_exact hn,Nat.add_sub_cancel]
end Aster71.Biv
end
end
/- AsterBannerBase71 -/
section
/-! Adjoin a label variable of prescribed degree to any linear coefficient space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R][Algebra k R]{V W:Submodule k R}{P Q:Polynomial R}
def collect(l:ℕ)(V:Submodule k R):(Fin (l+1)→V) →ₗ[k] Polynomial R where
 toFun f:=Polynomial.ofFn (l+1) fun i=>(f i).val
 map_add' f g:=by
  change Polynomial.ofFn (l+1) ((fun i=>(f i).val)+(fun i=>(g i).val))=_
  rw[map_add]
 map_smul' c f:=by
  change Polynomial.ofFn (l+1) (c•(fun i=>(f i).val))=_
  rw[LinearMap.map_smul_of_tower]
  rfl
theorem collect_inj(l:ℕ)(V:Submodule k R):Function.Injective (collect l V):=by
 intro f g he
 have hh:=Polynomial.injective_ofFn (R:=R) (l+1) he
 exact funext fun i=>Subtype.ext (congrFun hh i)
def palette(l:ℕ)(V:Submodule k R):Submodule k (Polynomial R):=
 LinearMap.range (collect l V)
theorem mem_palette:
  P∈palette l V↔P.natDegree≤l∧ ∀i,P.coeff i∈V:=by
 constructor
 · rintro ⟨x,rfl⟩
   change (Polynomial.ofFn (l+1) (fun i=>(x i).val)).natDegree≤l∧_
   refine⟨Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _),fun i=> ?_⟩
   change (Polynomial.ofFn (l+1) (fun i=>(x i).val)).coeff i∈V
   rcases lt_or_ge i (l+1) with hi|hi
   · rw[Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
     exact(x _).property
   rw[Polynomial.ofFn_coeff_eq_zero_of_ge _ hi]
   exact V.zero_mem
 rintro ⟨hd,h⟩
 refine⟨fun i=>⟨P.coeff i.val,h _⟩,?_⟩
 exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (n:=l+1) (Nat.lt_succ_of_le hd)
theorem palette_mono(hl:l≤m)(hv:V≤W):palette l V≤palette m W:=by
 intro P hP
 obtain⟨hd,h⟩:=mem_palette.mp hP
 exact mem_palette.mpr ⟨hd.trans hl,fun i=>hv (h i)⟩
instance palette_finite [Module.Finite k V]:Module.Finite k (palette l V):=by
 unfold palette
 infer_instance
theorem palette_dim(l:ℕ)(V:Submodule k R)[Module.Finite k V]:
  finrank k (palette l V)=(l+1)*finrank k V:=by
 rw[palette,LinearMap.finrank_range_of_inj (collect_inj ..),Module.finrank_pi_fintype]
 simp[smul_eq_mul]
end Aster71.Banner
end
end
/- AsterBannerSpace71 -/
section
/-! A finite physical slice and its unrestricted label box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
abbrev Labels(k:Type) [Field k]:=Polynomial (Form k)
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def rack(k:Type)[Field k](l a w:ℕ):=
 palette l (box k a w w)
def slab(k:Type)[Field k](l a w h:ℕ):=
 palette l (physical k a w w 0 h)
def physically(k:Type)[Field k](l a w d n:ℕ):=
 palette l (physical k a w w d n)
theorem in_rack:P∈rack k l a w↔P.natDegree≤l∧ ∀i,P.coeff i∈box k a w w:=
 mem_palette
theorem in_slab:
  P∈slab k l a w h↔P.natDegree≤l∧ ∀i,P.coeff i∈physical k a w w 0 h:=
 mem_palette
theorem slab_le:slab k l a w h≤rack k l a w:=palette_mono le_rfl phys_le
theorem physically_le:physically k l a w d n≤rack k l a w:=
 palette_mono le_rfl phys_le
instance finite_phys:Module.Finite k (physically k l a w d n):=by
 unfold physically
 infer_instance
instance finite_slab:Module.Finite k (slab k l a w h):=finite_phys
theorem slab_dim(k:Type)[Field k](l a w h:ℕ):
  finrank k (slab k l a w h)=(l+1)*(h*sizeBox a w):=by
 rw[slab,palette_dim,physical_dim,columns]
 simp[sizeBox,smul_eq_mul,mul_comm]
theorem thin_column(hh:0<h):
  F∈physical k a w w 0 h↔F∈box k a w w∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨phys_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (phys_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact phys_mem.mpr fun x hx=>⟨mem_box.mp hF x hx,by simpa using hg x⟩
end Aster71.Banner
end
end
/- AsterBannerPolar71 -/
section
/-! Homogeneous substitution on one label variable without dividing at the pole. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
def polar(l:ℕ)(x y:Polynomial R):Polynomial R →ₗ[R] Polynomial R:=
 (MvPolynomial.aeval ![x,y]).toLinearMap.comp (Polynomial.homogenizeLM l)
theorem polar_eq(P:Polynomial R)(l:ℕ)(x y:Polynomial R):
  polar l x y P=MvPolynomial.aeval ![x,y] (P.homogenize l):=rfl
theorem polar_C_mul(l:ℕ)(x y:Polynomial R)(a:R)(P:Polynomial R):
  polar l x y (CV a*P)=CV a*polar l x y P:=by
 rw[polar_eq,Polynomial.homogenize_C_mul,map_mul,MvPolynomial.aeval_C,polar_eq]
 rfl
theorem polar_C(l:ℕ)(x y:Polynomial R)(a:R):
  polar l x y (CV a)=CV a*y^l:=by
 rw[polar_eq,Polynomial.homogenize_C,map_mul,MvPolynomial.aeval_C,map_pow,MvPolynomial.aeval_X]
 rfl
theorem polar_Xpow(hi:i≤l)(x y:Polynomial R):
  polar l x y (XV^i)=x^i*y^(l-i):=by
 rw[polar_eq,Polynomial.homogenize_X_pow hi,map_mul,map_pow,map_pow,
  MvPolynomial.aeval_X,MvPolynomial.aeval_X]
 rfl
theorem polar_X(x y:Polynomial R):polar 1 x y XV=x:=by
 simpa using polar_Xpow (le_rfl:1≤1) x y
theorem polar_mul(hp:P.natDegree≤l)(hq:Q.natDegree≤m)(x y:Polynomial R):
  polar (l+m) x y (P*Q)=polar l x y P*polar m x y Q:=by
 rw[polar_eq,Polynomial.homogenize_mul P Q hp hq,map_mul]
 rfl
theorem polar_sum(hp:P.natDegree≤l)(x y:Polynomial R):
  polar l x y P=∑i∈range (l+1),CV (P.coeff i)*x^i*y^(l-i):=by
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[polar_C_mul,polar_Xpow (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
theorem line_pow(hx:x.natDegree≤1)(i:ℕ):(x^i).natDegree≤ i:=by
 simpa only[mul_one] using Polynomial.natDegree_pow_le_of_le i hx
theorem polar_pow(hu:u.natDegree≤1)(x y:Polynomial R)(i:ℕ):
  polar i x y (u^i)=polar 1 x y u^i:=by
 induction i with
 | zero=>rw[pow_zero,pow_zero,←map_one CV,polar_C,pow_zero,map_one,mul_one]
 | succ i ih=>rw[pow_succ,polar_mul (line_pow hu i) hu,ih,pow_succ]
end Aster71.Banner
end
end
/- AsterBannerCompose71 -/
section
/-! Composition law for homogeneous substitutions and translation of the label center. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
theorem polar_min(hu:u.natDegree≤1)(hv:v.natDegree≤1)(x y:Polynomial R)(hi:i≤l):
  polar l x y (u^i*v^(l-i))=(polar 1 x y u)^i*(polar 1 x y v)^(l-i):=by
 have hg:=polar_mul (line_pow hu i) (line_pow hv (l-i)) x y
 rw[Nat.add_sub_of_le hi,polar_pow hu,polar_pow hv] at hg
 exact hg
theorem polar_comp(hp:P.natDegree≤l)(hu:u.natDegree≤1)
  (hv:v.natDegree≤1)(x y:Polynomial R):
  polar l x y (polar l u v P)=polar l (polar 1 x y u) (polar 1 x y v) P:=by
 rw[polar_sum hp,polar_sum hp,map_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mul_assoc,polar_C_mul,polar_min hu hv x y (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
theorem polar_scaled(hp:P.natDegree≤l)(c:R):
  polar l (CV c*XV) (CV c) P=CV c^l*P:=by
 rw[polar_sum hp]
 conv_rhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 have he:CV c^l=CV c^i*CV c^(l-i):=by
  rw[←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
 rw[he,mul_pow]
 ring
theorem polar_taylor(hp:P.natDegree≤l)(U:R):
  Polynomial.taylor U P=polar l (XV+CV U) 1 P:=by
 rw[polar_sum hp]
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_pow,
  Polynomial.taylor_X,one_pow,mul_one]
theorem translated(hp:P.natDegree≤l)(U:R)(x y:Polynomial R):
  polar l (x-CV U*y) y (Polynomial.taylor U P)=polar l x y P:=by
 have hu:(XV+CV U).natDegree≤1:=Polynomial.natDegree_add_le_of_degree_le
  Polynomial.natDegree_X_le (by simp)
 rw[polar_taylor hp,polar_comp hp hu (by simp),map_add,polar_X,polar_C,pow_one,
  sub_add_cancel,←map_one CV,polar_C,pow_one,map_one,one_mul]
end Aster71.Banner
end
end
/- AsterBoxMoves71 -/
section
/-! The full physical boxes are stable under triangular affine changes of variables. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def Stable(f:Form k →ₐ[Polynomial k] Form k):=
 ∀i:Coord,f (xx i)∈box k 1 i.val i.val
theorem box_caps:F∈box k a w w↔
  WeightCap (fun _=>1) a F∧WeightCap Fin.val w F:=by
 rw[mem_box]
 constructor
 · intro h
   refine⟨fun x hx=> ?_,fun x hx=>(entry.mp (h _ hx)).2.1⟩
   rw[←Finsupp.degree_eq_weight_one]
   exact(entry.mp (h _ hx)).1
 intro h x hx
 have hi:ord x≤w:=h.2 x hx
 exact entry.mpr ⟨by rw[Finsupp.degree_eq_weight_one];exact h.1 x hx,hi,
  by rw[ord_eq] at hi;omega⟩
theorem var_box(i:Coord):(xx i:Form k)∈box k 1 i.val i.val:=
 box_caps.mpr ⟨WeightCap.var _,WeightCap.var _⟩
theorem const_box(P:Polynomial k):cc P∈box k a w w:=
 box_caps.mpr ⟨(WeightCap.const _).mono (Nat.zero_le _),(WeightCap.const _).mono (Nat.zero_le _)⟩
theorem mul_box(hf:F∈box k a w w)(hg:G∈box k b u u):
  F*G∈box k (a+b) (w+u) (w+u):=by
 rw[box_caps] at hf hg ⊢
 exact⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
theorem coeff_box(P:Polynomial k)(hf:F∈box k a w w):
  cc P*F∈box k a w w:=by
 rw[box_caps] at hf ⊢
 exact⟨hf.1.scal _,hf.2.scal _⟩
theorem Stable.in_box{f:Form k →ₐ[Polynomial k] Form k}
  (hf:Stable f)(hF:F∈box k a w w):f F∈box k a w w:=by
 rw[box_caps] at hF ⊢
 constructor
 · refine hF.1.substitute f.toRingHom (fun c=> ?_) (fun i=>(box_caps.mp (hf i)).1)
   exact(show f (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
 refine hF.2.substitute f.toRingHom (fun c=> ?_) (fun i=>(box_caps.mp (hf i)).2)
 exact(show f (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
end Aster71.Contact
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterDilation71 -/
section
/-! Diagonal dilations reveal the exact powers of the local variable carried by each jet monomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def dilation(α:k)(r:ℕ):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Coord=>lineX α^(i.val+r)*xx i
theorem dilated(α:k)(r:ℕ)(i:Coord):
  dilation α r (xx i)=lineX α^(i.val+r)*xx i:=aeval_X _ _
theorem dilation_stable(α:k)(r:ℕ):Stable (dilation α r):=by
 intro i
 rw[dilated,lineX,←map_pow]
 exact coeff_box _ (var_box i)
theorem ord_sum(x:Shape)(r:ℕ):
  ∑i:Coord,(i.val+r)*x i= ord x+r*x.degree:=by
 rw[ord_eq,deg_eq]
 simp[Fin.sum_univ_succ]
 ring
theorem dilation_mono(α:k)(r:ℕ)(x:Shape)(P:Polynomial k):
  dilation α r (monomial x P)=monomial x (localX α^(ord x+r*x.degree)*P):=by
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (dilation α r),dilated,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ord_sum,lineX,map_pow]
 ring
theorem dilation_coeff(α:k)(r:ℕ)(F:Form k)(x:Shape):
  (dilation α r F).coeff x=localX α^(ord x+r*x.degree)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [dilation_mono,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
end Aster71.Contact
end
end
/- AsterRowChange71 -/
section
/-! Successive differences convert ordinary jet coordinates to a triangular basis over the coefficient ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{A B:Polynomial k}
def delta(β:k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![xx 0+cc (Polynomial.C β),xx 0-xx 1,cc 2*(xx 2-xx 1),cc 6*(xx 2-xx 3)]
def recover(β:k)(A B:Polynomial k):Form k →ₐ[Polynomial k] Form k:=
 let T:=xx 0-cc (Polynomial.C β)
 aeval ![T,T-xx 1,T-xx 1+cc A*xx 2,T-xx 1+cc A*xx 2-cc B*xx 3]
theorem var_down(i:Coord)(h:i.val≤w):(xx i:Form k)∈box k 1 w w:=
 box_mono le_rfl h h (var_box i)
theorem delta_stable(β:k):Stable (delta β):=by
 intro i
 rw[delta,aeval_X]
 fin_cases i
 · exact Submodule.add_mem _ (var_box 0) (const_box _)
 · exact Submodule.sub_mem _ (var_down 0 (by decide)) (var_box 1)
 · exact coeff_box 2 (Submodule.sub_mem _ (var_box 2) (var_down 1 (by decide)))
 exact coeff_box 6 (Submodule.sub_mem _ (var_down 2 (by decide)) (var_box 3))
theorem recover_stable(β:k)(A B:Polynomial k):Stable (recover β A B):=by
 have ht (w:ℕ):xx 0-cc (Polynomial.C β)∈box k 1 w w:=
  Submodule.sub_mem _ (var_down 0 (Nat.zero_le _)) (const_box _)
 have h₁ (w:ℕ) (h:1≤w):xx 0-cc (Polynomial.C β)-xx 1∈box k 1 w w:=
  Submodule.sub_mem _ (ht w) (var_down 1 h)
 have h₂ (w:ℕ) (h:2≤w):
   xx 0-cc (Polynomial.C β)-xx 1+cc A*xx 2∈box k 1 w w:=
  Submodule.add_mem _ (h₁ w (by omega)) (coeff_box _ (var_down 2 h))
 intro i
 unfold recover
 rw[aeval_X]
 fin_cases i
 · exact ht 0
 · exact h₁ 1 le_rfl
 · exact h₂ 2 le_rfl
 exact Submodule.sub_mem _ (h₂ 3 (by decide)) (coeff_box _ (var_box 3))
end Aster71.Contact
end
end
/- AsterPerturb71 -/
section
/-! The diagonal perturbation is obtained by shifting the locator jets. Clearing the factorials gives integral identities. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M N:Type} [CommRing M][CommRing N]{T B C₀:M}{v₁ v₂:Coord→M}
def defect(T B:M)(v:Coord→M):M:=
 6*(v 0-B-T*v 1)+3*T^2*v 2-T^3*v 3
def moves(T B:M)(v:Coord→M):=T^4∣defect T B v
def tick(v:Coord→M):Coord→M:= ![0,v 0,2*v 1,3*v 2]
theorem moves.add(h₁:moves T B v₁)(h₂:moves T C₀ v₂):
  moves T (B+C₀) (v₁+v₂):=by
 have he:defect T (B+C₀) (v₁+v₂)=defect T B v₁+defect T C₀ v₂:=by
  simp only[defect,Pi.add_apply]
  ring
 rw[moves,he]
 exact dvd_add h₁ h₂
theorem moves.scale(h₁:moves T B v₁)(a:M):
  moves T (a*B) (fun i=>a*v₁ i):=by
 have he:defect T (a*B) (fun i=>a*v₁ i)=a*defect T B v₁:=by
  unfold defect;ring
 rw[moves,he]
 exact dvd_mul_of_dvd_right h₁ a
theorem moves.map(h₁:moves T B v₁)(φ:M →+* N):
  moves (φ T) (φ B) (fun i=>φ (v₁ i)):=by
 simpa only[moves,defect,map_mul,map_pow,map_sub,map_add,map_ofNat] using
  (map_dvd φ (show T^4∣defect T B v₁ from h₁))
theorem moves.shift(h:moves T 0 v₁):moves T 0 (tick v₁):=by
 have he:defect T 0 (tick v₁)= -T*defect T 0 v₁-T^4*v₁ 3:=by
  simp only[defect,tick,Matrix.cons_val]
  ring
 rw[moves,he]
 exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)
def state(P:Polynomial k):Coord→ Polynomial k:=
 ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
   Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))]
theorem state_add(P Q:Polynomial k):state (P+Q)=state P+state Q:=by
 ext i:1
 fin_cases i<;>simp[state]
theorem state_mul(P:Polynomial k):state (P*Polynomial.X) =
  (fun i=>Polynomial.X*state P i)+tick (state P):=by
 ext i:1
 fin_cases i<;>simp[state,tick,Polynomial.derivative_mul]<;>ring
theorem state_moves(α:k)(P:Polynomial k):
  moves (localX α) (Polynomial.C (P.eval α)) (state P):=by
 induction P using Polynomial.induction_on with
 | C x=>simp[moves,defect,state]
 | add P Q hp hq=>
  rw[Polynomial.eval_add,state_add,map_add]
  exact hp.add hq
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X,state_mul]
  have h:defect (localX α) (Polynomial.C (P.eval α*α)) ((fun i=>Polynomial.X*state P i)+tick (state P)) =
    Polynomial.C α*defect (localX α) (Polynomial.C (P.eval α)) (state P)-localX α^4*state P 3:=by
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul]
   ring
  rw[moves,h]
  exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
end Aster71.Contact
end
end
/- AsterFollow71 -/
section
/-! Every trajectory satisfying the fourth-order identity factors through the local substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M:Type} [CommRing M]{T B:M}{v₁:Coord→M}
theorem moves.output(h:moves T B v₁)(hu:IsUnit (6:M)):
  ∃y:Coord→M,v₁ 0=B+(T*y 0+T^2*y 1+T^3*y 2+T^4*y 3) ∧
   v₁ 1=y 0∧v₁ 2= -2*y 1∧v₁ 3=6*y 2:=by
 obtain⟨q,hq⟩:=h
 obtain⟨u,he⟩:=isUnit_iff_exists_inv.mp hu
 unfold defect at hq
 refine⟨![v₁ 1,-3*u*v₁ 2,u*v₁ 3,u*q],?_,rfl,?_,?_⟩
 · simp only[Matrix.cons_val]
   linear_combination u*hq-(v₁ 0-B-T*v₁ 1)*he
 · simp only[Matrix.cons_val]
   linear_combination -(v₁ 2)*he
 simp only[Matrix.cons_val]
 linear_combination -(v₁ 3)*he
theorem six_unit[CharP k 2130706433](φ:Polynomial k →+* M):IsUnit (6:M):=by
 have hh:(6:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 6).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem moves.follow[CharP k 2130706433](φ:Polynomial k →+* M)
  (h:moves (φ (localX α)) (φ (Polynomial.C β)) v₁):
  ∃y:Coord→M,∀F:Form k,eval₂Hom φ v₁ F=eval₂Hom φ y (tube α β F):=by
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=h.output (six_unit φ)
 refine⟨y,fun F=> ?_⟩
 induction F using MvPolynomial.induction_on with
 | C p=>rw[tube_C,eval₂Hom_C,eval₂Hom_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i ih=>
  rw[map_mul,map_mul,map_mul,ih,tube_X,eval₂Hom_X']
  congr 1
  fin_cases i<;>simp[lead,lineX,eval₂Hom_C,eval₂Hom_X',h₁,h₂,h₃,h₄]
theorem moves.passes[CharP k 2130706433](φ:Polynomial k →+* M)
  (h:moves (φ (localX α)) (φ (Polynomial.C β)) v₁)
  (he:lineX α^m∣tube α β F):
  φ (localX α)^m∣eval₂Hom φ v₁ F:=by
 obtain⟨y,hy⟩:=h.follow φ
 rw[hy]
 simpa only[lineX,map_pow,eval₂Hom_C] using map_dvd (eval₂Hom φ y) he
end Aster71.Contact
end
end
/- AsterRowInverse71 -/
section
/-! The change of basis is invertible whenever 6 is invertible. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Scales(k:Type) [Field k] where
 A:Polynomial k
 B:Polynomial k
 left:2*A=1
 right:6*B=1
theorem scales_exist(k:Type)[Field k][CharP k 2130706433]:Nonempty (Scales k):=by
 obtain⟨B,hB⟩:=(six_unit (RingHom.id (Polynomial k))).exists_right_inv
 refine⟨⟨3*B,B,?_,hB⟩⟩
 linear_combination hB
variable(s₀:Scales k)
theorem Scales.two:2*cc s₀.A=1:=by
 simpa only[map_mul,map_one,map_ofNat] using congrArg cc s₀.left
theorem Scales.six:6*cc s₀.B=1:=by
 simpa only[map_mul,map_one,map_ofNat] using congrArg cc s₀.right
theorem delta_recover(β:k)(F:Form k):
  delta β (recover β s₀.A s₀.B F)=F:=by
 have he:(delta β).comp (recover β s₀.A s₀.B)=AlgHom.id _ _:=by
  ext i:1
  fin_cases i<;>simp[delta,recover,map_ofNat]
  all_goals first | ring1 | linear_combination (xx 2-xx 1)*s₀.two | linear_combination (xx 2-xx 1)*s₀.two-(xx 2-xx 3)*s₀.six
 exact DFunLike.congr_fun he F
theorem recover_delta(β:k)(F:Form k):
  recover β s₀.A s₀.B (delta β F)=F:=by
 have he:(recover β s₀.A s₀.B).comp (delta β)=AlgHom.id _ _:=by
  ext i:1
  fin_cases i<;>simp[delta,recover,map_ofNat]
  all_goals first | linear_combination xx 2*s₀.two | linear_combination xx 3*s₀.six
 exact DFunLike.congr_fun he F
end Aster71.Contact
end
end
/- AsterShear71 -/
section
/-! Output shearing turns contact of a scaled input into coefficientwise divisibility. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def shear(α:k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![xx 0-lineX α*xx 1,xx 1-lineX α*xx 2,xx 2-lineX α*xx 3,xx 3]
theorem carries(f:Form k →ₐ[Polynomial k] Form k)(h:lineX α^m∣F):
  lineX α^m∣f F:=by
 obtain⟨G,rfl⟩:=h
 refine⟨f G,?_⟩
 rw[map_mul,map_pow,lineX,algHom_C,algebraMap_eq]
theorem shear_dilation(α β:k)(F:Form k):
  shear α (tube α β (dilation α 0 F))=dilation α 1 (delta β F):=by
 have he:(shear α).comp ((tube α β).comp (dilation α 0)) =
   (dilation α 1).comp (delta β):=by
  ext i:1
  fin_cases i<;>simp[shear,dilation,tube,delta,lead,lineX,map_ofNat]<;>ring
 exact DFunLike.congr_fun he F
theorem scaled_dvd(h:lineX α^m∣tube α β (dilation α 0 F)):
  lineX α^m∣dilation α 1 (delta β F):=by
 rw[←shear_dilation]
 exact carries _ h
theorem line_coeff:lineX α^m∣F↔ ∀x,localX α^m∣F.coeff x:=by
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff]
theorem scaled_coeff(h:lineX α^m∣dilation α 1 F)(x:Shape):
  localX α^(m-x.degree-ord x)∣F.coeff x:=by
 have hh:=line_coeff.mp h x
 rw[dilation_coeff,one_mul] at hh
 by_cases h₁:m≤ord x+x.degree
 · rw[show m-x.degree-ord x=0 by omega,pow_zero]
   exact one_dvd _
 have he:m=(ord x+x.degree)+(m-x.degree-ord x):=by omega
 rw[he,pow_add] at hh
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh
end Aster71.Contact
end
end
/- AsterScaleClear71 -/
section
/-! Clear the negative index powers in a general input. The resulting scaled input remains inside both caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem clear_index(α:k)(hF:F∈box k a w w):
  ∃G∈box k a w w,dilation α 0 G=lineX α^w*F:=by
 let g (x:Shape):=localX α^(w-ord x)*F.coeff x
 let G:= ∑x∈F.support,monomial x (g x)
 have he (x:Shape):G.coeff x=g x:=by
  simp only[G,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw[Finset.sum_ite_eq']
  split
  · rfl
  next h=>dsimp only[g];rw[notMem_support_iff.mp h,mul_zero]
 have hz (x:Shape) (hx:x∉F.support):G.coeff x=0:=by
  rw[he];dsimp only[g];rw[notMem_support_iff.mp hx,mul_zero]
 refine⟨G,mem_box.mpr (fun x hx=>mem_box.mp hF x (by
  by_contra hh;exact mem_support_iff.mp hx (hz _ hh))),?_⟩
 ext x:1
 rw[dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul]
 by_cases hx:x∈F.support
 · have hi:=(entry.mp (mem_box.mp hF x hx)).2.1
   rw[he];dsimp only[g];rw[←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
 rw[hz _ hx,notMem_support_iff.mp hx,mul_zero,mul_zero]
theorem drop_scaled(hF:F∈box k a w w)(h:lineX α^(m+w)∣dilation α 1 F):
  lineX α^(m-a)∣F:=by
 rw[line_coeff]
 intro x
 by_cases hx:x∈F.support
 · obtain⟨hd,hi,_⟩:=entry.mp (mem_box.mp hF x hx)
   exact(pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)
 rw[notMem_support_iff.mp hx]
 exact dvd_zero _
theorem cancel_line(h:lineX α^m∣lineX α^w*F):lineX α^(m-w)∣F:=by
 by_cases hw:w≤ m
 · have hh:lineX α^w*lineX α^(m-w)∣lineX α^w*F:=by
    rw[←pow_add,Nat.add_sub_of_le hw]
    exact h
   exact(mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))).mp hh
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge hw),pow_zero]
 exact one_dvd _
end Aster71.Contact
end
end
/- AsterContactCeiling71 -/
section
/-! No primitive polynomial can have local contact exceeding the sum of its two jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem line_prime(α:k):Prime (lineX α):=
 (MvPolynomial.prime_C_iff Coord).mpr (Polynomial.prime_X_sub_C _)
theorem misses_line(hH:Atom R H)(α:k):¬lineX α∣H:=by
 intro he
 have hh:=((line_prime α).associated_of_dvd hH.prime he).symm.dvd
 have hd:=degree_factor (lineX_ne _) hh
 rw[lineX,totalDegree_C] at hd
 exact hH.degree_pos.not_ge hd
variable[CharP k 2130706433]
theorem contact_clear(hF:F∈box k a w w)(hf:lineX α^m∣tube α β F):
  lineX α^(m-a-w)∣F:=by
 obtain⟨s₀⟩:=scales_exist k
 obtain⟨G,hG,he⟩:=clear_index α hF
 have hh:lineX α^(m+w)∣tube α β (dilation α 0 G):=by
  rw[he,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hf
 have hd:=drop_scaled ((delta_stable β).in_box hG) (scaled_dvd hh)
 have hx:=carries (recover β s₀.A s₀.B) hd
 rw[recover_delta] at hx
 have hg:=carries (dilation α 0) hx
 rw[he] at hg
 exact cancel_line hg
theorem contact_bound(hH:Atom R H)(hh:lineX α^m∣tube α β H):
  m≤H.totalDegree+Raw.index H:=by
 have hb:=contact_clear (full_box.mpr ⟨le_rfl,le_rfl⟩) hh
 by_contra hn
 exact misses_line hH α ((dvd_pow_self _ (by omega)).trans hb)
end Aster71.Contact
end
end
/- AsterInputPair71 -/
section
/-! At large precision a short coefficient vector and a second scaled vector give independent columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def rest(m:ℕ)(x:Shape):=m-x.degree-ord x
theorem series_box{g:Shape→ℕ}(hf:F∈seriesSpace k (entries a w w) g):
  F∈box k a w w:=
 mem_box.mpr fun x hx=>(series_mem.mp hf x hx).1
theorem series_zero{g:Shape→ℕ}(hf:F∈seriesSpace k (entries a w w) g)
  (hh:∀x∈F.support,localX α^(g x)∣F.coeff x):F=0:=by
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hd:=Polynomial.natDegree_le_of_dvd (hh x hx) (mem_support_iff.mp hx)
 rw[Polynomial.natDegree_pow,localX,Polynomial.natDegree_X_sub_C,mul_one] at hd
 exact(series_mem.mp hf x hx).2.not_ge hd
def normalized(α β:k)(s₀:Scales k):Form k →ₐ[Polynomial k] Form k:=
 (dilation α 0).comp (recover β s₀.A s₀.B)
theorem normal_box(α β:k)(s₀:Scales k)(hF:F∈box k a w w):
  normalized α β s₀ F∈box k a w w:=
 (dilation_stable α 0).in_box ((recover_stable β s₀.A s₀.B).in_box hF)
theorem normal_dvd(α β:k)(s₀:Scales k)(F:Form k)(x:Shape):
  localX α^(ord x)∣(normalized α β s₀ F).coeff x:=by
 rw[normalized,AlgHom.comp_apply,dilation_coeff,zero_mul,add_zero]
 exact dvd_mul_right ..
variable[CharP k 2130706433]
theorem pair_unique(s₀:Scales k)(hm:a+2*w≤ m)
  (hf:F∈seriesSpace k (entries a w w) ord)
  (hg:G∈seriesSpace k (entries a w w) (rest m))
  (hh:lineX α^m∣tube α β (F+normalized α β s₀ G)):F=0∧G=0:=by
 have hb:=contact_clear (Submodule.add_mem _ (series_box hf)
  (normal_box α β s₀ (series_box hg))) hh
 have he:F=0:=by
  refine series_zero (α:=α) hf fun x hx=> ?_
  have hw:=(entry.mp (series_mem.mp hf _ hx).1).2.1
  have hd:localX α^(ord x)∣(F+normalized α β s₀ G).coeff x:=
   (pow_dvd_pow _ (by omega)).trans (line_coeff.mp hb x)
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hd
  exact(dvd_add_left (normal_dvd _ _ _ _ _)).mp hd
 rw[he,zero_add,normalized,AlgHom.comp_apply] at hh
 have hx:=scaled_dvd hh
 rw[delta_recover] at hx
 exact⟨he,series_zero hg (fun x _=>scaled_coeff hx x)⟩
end Aster71.Contact
end
end
/- AsterHighPrecision71 -/
section
/-! An injective linear map at high precision gives the required lower bound with one unit of loss per ordinary jet degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Paired(k:Type) [Field k] (a w m:ℕ):=
 seriesSpace k (entries a w w) ord×seriesSpace k (entries a w w) (rest m)
def register(α β:k)(s₀:Scales k)(a w m:ℕ):
  Paired k a w m →ₗ[k] Form k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem register_apply(α β:k)(s₀:Scales k)(v:Paired k a w m):
  register α β s₀ a w m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem paired_dim(k:Type)[Field k](hm:a+2*w≤ m):
  finrank k (Paired k a w m)=columns a w w 1 m:=by
 letI:Module.Free k (seriesSpace k (entries a w w) ord):=Module.Free.of_divisionRing k (seriesSpace k (entries a w w) ord)
 letI:Module.Free k (seriesSpace k (entries a w w) (rest m)):=Module.Free.of_divisionRing k (seriesSpace k (entries a w w) (rest m))
 unfold Paired
 rw[Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=entry.mp hx
 rw[rest,one_mul]
 omega
theorem high_lower[CharP k 2130706433](α β:k)(hm:a+2*w≤ m):
  columns a w w 1 m≤finrank k (rangeAt α β a w w m):=by
 obtain⟨s₀⟩:=scales_exist k
 let f:=(channel α β m).comp (register α β s₀ a w m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:register α β s₀ a w m v∈LinearMap.ker (channel α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=pair_unique s₀ hm v.1.property v.2.property (channel_ker.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤rangeAt α β a w w m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨register α β s₀ a w m v,Submodule.add_mem _ (series_box v.1.property)
   (normal_box _ _ _ (series_box v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,paired_dim k hm] at h
 exact h
end Aster71.Contact
end
end
/- AsterHighColumns71 -/
section
/-! A numerical first moment certificate at high precision makes the selected columns a basis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def Balanced(a w n:ℕ):=
 a+2*w≤n∧cost a w w n≤columns a w w 1 n
def columnList(α:k)(a w m:ℕ)(j: ↥(shifted a w w m)):=
 col α m j.val.1 j.val.2
theorem project_smaller(hm:m≤n)(h:project α n F=project α n G):
  project α m F=project α m G:=by
 rw[←sub_eq_zero,←map_sub,project_zero] at h ⊢
 exact(pow_dvd_pow _ hm).trans h
theorem loss_inc(hm:m≤n)(w:ℕ)(x:Shape):loss w w m x≤loss w w n x:=
 Nat.sub_le_sub_right hm _
variable[CharP k 2130706433]
theorem Balanced.full(h:Balanced a w n)(α β:k):
  rangeAt α β a w w n=selected α a w w n:=
 Submodule.eq_of_le_of_finrank_le (upper ..)
  ((selected_bound ..).trans (h.2.trans (high_lower α β h.1)))
theorem Balanced.free(h:Balanced a w n)(α:k):
  LinearIndependent k (columnList α a w n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(shifted a w w n)≤finrank k (selected α a w w n)
 rw[Fintype.card_coe,card_shifted,←h.full α α]
 exact h.2.trans (high_lower α α h.1)
theorem Balanced.smaller(h:Balanced a w n)(hm:m≤n)(α β:k):
  rangeAt α β a w w m=selected α a w w m:=by
 apply le_antisymm (upper ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=col_mem hx ((mem_range.mp hi).trans_le (loss_inc hm _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,project_smaller hm he⟩
end Aster71.Contact
end
end
/- AsterCarryColumns71 -/
section
/-! Lift a relation at small precision by multiplying every term by the identical local power. -/
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def liftColumn(a w:ℕ)(hm:m≤n)(j: ↥(shifted a w w m)):
  ↥(shifted a w w n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<loss w w n j.val.1
  unfold loss Tickets.fee at hh ⊢
  omega⟩
theorem column_inj(a w:ℕ)(hm:m≤n):
  Function.Injective (liftColumn a w hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
def colForm(α:k)(x:Shape)(i:ℕ):=
 (unitJet α).raw i (x 0) (x 1) (x 2) (x 3)
theorem colForm_add(α:k)(x:Shape)(i j:ℕ):
  colForm α x (i+j)=lineX α^i*colForm α x j:=by
 simp only[colForm,unitJet,Jet.raw,pow_add,mul_assoc]
theorem project_rows{ι:Type} [Fintype ι](α:k)(n:ℕ)(c:ι→k)(u:ι→Form k):
  (∑i,c i•project α n (u i))=0↔lineX α^n∣ ∑i,c i•u i:=by
 rw[←project_zero,map_sum]
 simp only[map_smul]
theorem carry_eq(α:k)(hm:m≤n)(j: ↥(shifted a w w m)):
  columnList α a w n (liftColumn a w hm j) =
   project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2):=by
 rw[←colForm_add]
 rfl
theorem lift_relation(hm:m≤n)(c: ↥(shifted a w w m)→k)
  (hc: ∑j,c j•columnList α a w m j=0):
  ∑j,c j•columnList α a w n (liftColumn a w hm j)=0:=by
 let u (j: ↥(shifted a w w m)):=colForm α j.val.1 j.val.2
 have h₀:=(project_rows α m c u).mp hc
 simp_rw [carry_eq]
 apply(project_rows α n c (fun j=>lineX α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
end Aster71.Contact
end
end
/- AsterBalancedRank71 -/
section
/-! Exact local rank at every precision below the balancing certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable[CharP k 2130706433]
theorem Balanced.independent(h:Balanced a w n)(hm:m≤n)(α:k):
  LinearIndependent k (columnList α a w m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (column_inj a w hm)) c (lift_relation hm c hc)
theorem Balanced.rank(h:Balanced a w n)(hm:m≤n)(α β:k):
  finrank k (rangeAt α β a w w m)=cost a w w m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,card_shifted] at he
 exact he
end Aster71.Contact
end
end
/- AsterPrecision71 -/
section
/-! Exact local contact orders of a primitive equation and cancellation in products. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure Precision(α β:k) (H:Form k) (j:ℕ):Prop where
 divides:lineX α^j∣tube α β H
 next:¬lineX α^(j+1)∣tube α β H
theorem precision_exists[CharP k 2130706433](hH:Atom R H)(α β:k):
  ∃j,Precision α β H j:=by
 have h:∃j:ℕ,¬lineX α^(j+1)∣tube α β H:=
  ⟨H.totalDegree+Raw.index H,fun hh=>(Nat.lt_succ_self _).not_ge (contact_bound hH hh)⟩
 refine⟨Nat.find h,?_,Nat.find_spec h⟩
 generalize he:Nat.find h=j
 cases j with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ j=>
  by_contra hn
  have ht:=Nat.find_min' h hn
  omega
theorem Precision.cancel(h:Precision α β H j):
  lineX α^m∣tube α β (H*G)↔lineX α^(m-j)∣tube α β G:=by
 rw[map_mul]
 constructor
 · intro hx
   obtain⟨Q,hQ⟩:=h.divides
   have hn:¬lineX α∣Q:=by
    intro hv
    exact h.next (by rw[hQ,pow_succ];exact mul_dvd_mul dvd_rfl hv)
   rw[hQ,mul_assoc] at hx
   exact(line_prime α).pow_dvd_of_dvd_mul_left _ hn (cancel_line hx)
 intro hx
 have hh:m≤j+(m-j):=by omega
 exact(pow_dvd_pow _ hh).trans (by rw[pow_add];exact mul_dvd_mul h.divides hx)
theorem Precision.cancel_power(h:Precision α β H j)(e:ℕ):
  lineX α^m∣tube α β (H^e*G)↔lineX α^(m-e*j)∣tube α β G:=by
 induction e generalizing m with
 | zero=>rw[pow_zero,one_mul,zero_mul,Nat.sub_zero]
 | succ e ih=>
  rw[pow_succ',mul_assoc,h.cancel,ih,Nat.succ_mul,add_comm (e*j),Nat.sub_sub]
end Aster71.Contact
end
end
/- AsterQuotientRank71 -/
section
/-! Elementary dimension identities for local subquotients, allowing an infinite-dimensional polynomial domain. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M N L:Type} [AddCommGroup M][Module k M]
 [AddCommGroup N][Module k N][AddCommGroup L][Module k L]
theorem same_rank(V:Submodule k M)(f:M →ₗ[k] N)(g:M →ₗ[k] L)
  (h:∀x,f x=0↔g x=0):
  finrank k (V.map f)=finrank k (V.map g):=by
 have he:LinearMap.ker f=LinearMap.ker g:=by
  ext x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  exact h x
 rw[←LinearMap.range_domRestrict,←LinearMap.range_domRestrict,
  ←(f.domRestrict V).quotKerEquivRange.finrank_eq,
  ←(g.domRestrict V).quotKerEquivRange.finrank_eq,LinearMap.ker_domRestrict,
  LinearMap.ker_domRestrict,he]
theorem cut_by{V W:Submodule k M} [Module.Finite k V](h:W≤V):
  finrank k (V.map W.mkQ)+finrank k W=finrank k V:=by
 have ht:=(W.mkQ.domRestrict V).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
  ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
  inf_eq_right.mpr h] at ht
 exact ht
theorem cut_domain(V:Submodule k M)(f:M →ₗ[k] N)(W:Submodule k N)
  [Module.Finite k (V.map f)](h:W≤V.map f):
  finrank k (V.map (W.mkQ.comp f))+finrank k W=finrank k (V.map f):=by
 rw[Submodule.map_comp]
 exact cut_by h
end Aster71.Contact
end
end
/- AsterLocalQuotient71 -/
section
/-! Factor the local contact test by all multiples of the fixed equation with the residual jet caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def shadow(H:Form k)(α β:k)(a w m:ℕ):Submodule k (Image α m):=
 (box k a w w).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTest(H:Form k)(α β:k)(a w m:ℕ):=
 (shadow H α β a w m).mkQ.comp (channel α β m)
theorem shadow_le(hb:H∈box k b u u)(ha:b≤a)(hw:u≤w):
  shadow H α β (a-b) (w-u) m≤rangeAt α β a w w m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=mul_box hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hg
theorem channel_zero:channel α β m F=0↔lineX α^m∣tube α β F:=by
 rw[←channel_ker,LinearMap.mem_ker]
theorem modTest_zero:modTest H α β a w m F=0↔
  ∃G∈box k a w w,lineX α^m∣tube α β (F-H*G):=by
 rw[modTest,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dim(hp:Precision α β H j)(a w m:ℕ):
  finrank k (shadow H α β a w m)=finrank k (rangeAt α β a w w (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_bound[CharP k 2130706433](hb:H∈box k b u u)(ha:b≤a)
  (hw:u≤w)(hp:Precision α β H j)(hB:Balanced (a-b) (w-u) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤box k a w w):
  finrank k (P.map (modTest H α β (a-b) (w-u) m))+cost (a-b) (w-u) (w-u) (m-j)
   ≤ cost a w w m:=by
 let f:=channel α β m
 let V:=shadow H α β (a-b) (w-u) m
 have hl:V≤(box k a w w).map f:=shadow_le hb ha hw
 have h₁:Module.Finite k ((box k a w w).map f):=finite_rangeAt
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=cost (a-b) (w-u) (w-u) (m-j) from
  (shadow_dim hp _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((box k a w w).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (upper_dim ..)
end Aster71.Contact
end
end
/- AsterBannerSplit71 -/
section
/-! Take the residue and quotient of each scalar coefficient without changing either jet cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open MvPolynomial
def repaint(f:Polynomial k→ Polynomial k)(F:Form k):=
 ∑x∈F.support,monomial x (f (F.coeff x))
theorem repaint_coeff(f:Polynomial k→ Polynomial k)(hf:f 0=0)(F:Form k)(x:Shape):
  (repaint f F).coeff x=f (F.coeff x):=by
 rw[repaint,coeff_sum]
 by_cases hx:x∈F.support
 · simp[coeff_monomial,hx]
 rw[notMem_support_iff.mp hx,hf]
 refine sum_eq_zero fun y hy=> ?_
 rw[coeff_monomial,ite_eq_right (by intro h;subst y;contradiction)]
theorem repaint_box(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈box k a w w):repaint f F∈box k a w w:=by
 refine mem_box.mpr fun x hx=>mem_box.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])
theorem divide_form(hD:0<D.natDegree)(hF:F∈box k a w w):
  ∃G∈physical k a w w 0 D.natDegree,∃R∈box k a w w,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin_column hD).mpr ⟨repaint_box _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,repaint_box _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
end Aster71.Banner
end
end
/- AsterBannerDivide71 -/
section
/-! Split every allowed label polynomial into a low residue and a multiple with the same caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem collect_low{R:Type} [CommRing R][Algebra k R]{V:Submodule k R}
  (v:Fin (l+1)→V)(hi:i<l+1):
  (collect l V v).coeff i=(v ⟨i,hi⟩).val:=
 Polynomial.ofFn_coeff_eq_val_of_lt _ hi
theorem collect_high{R:Type} [CommRing R][Algebra k R]{V:Submodule k R}
  (v:Fin (l+1)→V)(hi:l+1≤ i):
  (collect l V v).coeff i=0:=Polynomial.ofFn_coeff_eq_zero_of_ge _ hi
theorem divide_labels(hD:0<D.natDegree)(hP:P∈rack k l a w):
  ∃Q∈slab k l a w D.natDegree,∃S∈rack k l a w,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_rack.mp hP
 have hp (i:Fin (l+1)):=divide_form hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):physical k a w w 0 D.natDegree:=⟨G i,hG i⟩
 let z (i:Fin (l+1)):box k a w w:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ z,⟨z,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low z hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high z hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
theorem rack_product(hF:F∈box k b u u)(hP:P∈rack k l a w):
  LC F*P∈rack k l (b+a) (u+w):=by
 obtain⟨hd,h⟩:=in_rack.mp hP
 refine in_rack.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact mul_box hF (h i)
theorem rack_const(D:Polynomial k)(hP:P∈rack k l a w):
  LC (cc D)*P∈rack k l a w:=by
 have hc:cc D∈box k 0 0 0:=by
  rw[full_box,Raw.index]
  simp
 simpa only[zero_add] using rack_product hc hP
end Aster71.Banner
end
end
/- AsterBannerLines71 -/
section
/-! The homogeneous fractional-linear transformation preserves each rack. -/
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{A B:Polynomial k}
def line(A B:Polynomial k):=LC (cc A)*LV+LC (cc B)
theorem line_deg(A B:Polynomial k):(line A B).natDegree≤1:=
 Polynomial.natDegree_add_le_of_degree_le
  ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le) (by simp)
theorem rack_c(hF:F∈box k a w w):LC F∈rack k 0 a w:=by
 refine in_rack.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem rack_x(hP:P∈rack k l a w):P*LV∈rack k (l+1) a w:=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine in_rack.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem rack_line(hP:P∈rack k l a w)(A B:Polynomial k):
  P*line A B∈rack k (l+1) a w:=by
 have h₁:=rack_const A (rack_x hP)
 have h₂:=rack_const B hP
 rw[line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:rack k l a w≤rack k (l+1) a w:=palette_mono (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem rack_line_pow(hP:P∈rack k l a w)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈rack k (l+i) a w:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact rack_line ih A B
theorem polar_rack(hP:P∈rack k l a w)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈rack k l a w:=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 rw[polar_sum hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=rack_line_pow (rack_line_pow (rack_c (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem polar_line(x y:Labels k)(A B:Polynomial k):
  polar 1 x y (line A B)=LC (cc A)*x+LC (cc B)*y:=by
 rw[line,map_add,polar_C_mul,polar_X,polar_C,pow_one]
end Aster71.Banner
end
end
/- AsterBannerAxis71 -/
section
/-! The inverse pole transformation and its homogeneous determinant identity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
structure Axis(k:Type) [Field k] where
 base:Polynomial k
 grad:Polynomial k
 unit:Polynomial k
 anchor:k
namespace Axis
variable(A:Axis k)
def numerator:=line (-A.unit) (Polynomial.C A.anchor*A.unit)
def denominator:=line A.grad A.base
def inverseNum:=line (-A.base) (Polynomial.C A.anchor*A.unit)
def inverseDen:=line A.grad A.unit
def determinant:=A.unit*(A.base+Polynomial.C A.anchor*A.grad)
def swap(l:ℕ):Labels k →ₗ[k] Labels k:=
 (polar l A.inverseNum A.inverseDen).restrictScalars k
theorem stable(P:Labels k)(hp:P∈rack k l a w):A.swap l P∈rack k l a w:=
 polar_rack hp _ _ _ _
theorem back_num:
  polar 1 A.numerator A.denominator A.inverseNum=LC (cc A.determinant)*LV:=by
 rw[inverseNum,polar_line,numerator,denominator,line,line,determinant]
 simp only[map_mul,map_neg,map_add]
 ring
theorem back_den:
  polar 1 A.numerator A.denominator A.inverseDen=LC (cc A.determinant):=by
 rw[inverseDen,polar_line,numerator,denominator,line,line,determinant]
 simp only[map_mul,map_neg,map_add]
 ring
theorem back(hp:P.natDegree≤l):
  polar l A.numerator A.denominator (A.swap l P)=LC (cc A.determinant)^l*P:=by
 change polar l A.numerator A.denominator (polar l A.inverseNum A.inverseDen P)=_
 have hu:A.inverseNum.natDegree≤1:=line_deg ..
 have hv:A.inverseDen.natDegree≤1:=line_deg ..
 rw[polar_comp hp hu hv,A.back_num,A.back_den,polar_scaled hp]
theorem back_sub(hp:P.natDegree≤l)(Q:Labels k)(H:Form k):
  polar l A.numerator A.denominator (A.swap l P-LC H*Q) =
   LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q:=by
 rw[map_sub,A.back hp,polar_C_mul]
end Axis
end Aster71.Banner
end
end
/- AsterBannerBadge71 -/
section
/-! Coefficient orders in one label parameter over an arbitrary commutative ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{R:Type} [CommRing R]{P Q x y u v:Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)
variable{D:R}
def Badge(D:R)(n:ℕ)(P:Polynomial R):=
 ∀i,D^(n-i)∣P.coeff i
namespace Badge
theorem zero(P:Polynomial R):Badge D 0 P:=by
 intro i
 rw[Nat.zero_sub,pow_zero]
 exact one_dvd _
theorem weaken(h:Badge D m P)(hn:n≤m):Badge D n P:=
 fun i=>(pow_dvd_pow D (Nat.sub_le_sub_right hn i)).trans (h i)
theorem one(h:D∣P.coeff 0):Badge D 1 P:=by
 intro i
 cases i with
 | zero=>rwa[Nat.sub_zero,pow_one]
 | succ i=>rw[show 1-(i+1)=0 by omega,pow_zero];exact one_dvd _
theorem mul(h:Badge D m P)(g:Badge D n Q):Badge D (m+n) (P*Q):=by
 intro i
 rw[Polynomial.coeff_mul]
 refine Finset.dvd_sum fun x hx=> ?_
 have he:=mem_antidiagonal.mp hx
 have hh:=mul_dvd_mul (h x.1) (g x.2)
 rw[←pow_add] at hh
 exact(pow_dvd_pow D (by omega)).trans hh
theorem pow(h:Badge D 1 P)(i:ℕ):Badge D i (P^i):=by
 induction i with
 | zero=>exact zero _
 | succ i ih=>rw[pow_succ];exact ih.mul h
theorem right(h:Badge D n P)(Q:Polynomial R):Badge D n (P*Q):=
 h.mul (zero Q)
theorem of_dvd(h:CV D^n∣P):Badge D n P:=by
 intro i
 rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
 exact(pow_dvd_pow D (Nat.sub_le n i)).trans (h i)
theorem sum{ι:Type}{s:Finset ι}{p:ι→ Polynomial R}
  (h:∀i∈s,Badge D n (p i)):Badge D n (∑i∈s,p i):=by
 intro j
 rw[Polynomial.finsetSum_coeff]
 exact Finset.dvd_sum fun i hi=>h i hi j
end Badge
end Aster71.Banner
end
end
/- AsterBannerContact71 -/
section
/-! Contact in the translated label, with powers of one common pole polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def conditions(D:Polynomial k)(b:ℕ)(P:Labels k):=
 ∀i<b,cc D^(b-i)∣(Polynomial.taylor (xx 0) P).coeff i
def atPole(D:Polynomial k)(b:ℕ):Submodule k (Labels k) where
 carrier:={P | conditions D b P}
 zero_mem':=by
  intro i hi
  rw[map_zero,Polynomial.coeff_zero]
  exact dvd_zero _
 add_mem':=by
  intro P Q hP hQ i hi
  rw[map_add,Polynomial.coeff_add]
  exact dvd_add (hP i hi) (hQ i hi)
 smul_mem':=by
  intro c P hP i hi
  rw[LinearMap.map_smul_of_tower,Polynomial.coeff_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (hP i hi) _
theorem at_iff:P∈atPole D b↔
  ∀i<b,cc D^(b-i)∣(Polynomial.taylor (xx 0) P).coeff i:=Iff.rfl
theorem pole_zero(D:Polynomial k):atPole D 0=⊤ := by
 apply top_unique
 exact fun _ _ i hi=>(Nat.not_lt_zero _ hi).elim
theorem pole_mul(hP:P∈atPole D b)(F:Form k):LC F*P∈atPole D b:=by
 intro i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
 exact dvd_mul_of_dvd_right (hP i hi) _
theorem pole_shift(hD:D≠0):
  LC (cc D)*P∈atPole D (b+1)↔P∈atPole D b:=by
 have hd:cc D≠0:=MvPolynomial.C_ne_zero.mpr hD
 constructor
 · intro h i hi
   have he:=h i (by omega)
   rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
    show b+1-i=b-i+1 by omega,pow_succ'] at he
   exact(mul_dvd_mul_iff_left hd).mp he
 intro h i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
 rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
 · rw[show i+1-i=1 by omega,pow_one]
   exact dvd_mul_right _ _
 rw[show b+1-i=b-i+1 by omega,pow_succ']
 exact mul_dvd_mul_left _ (h i he)
def tangent(k:Type)[Field k]:Labels k:=
 Polynomial.X-Polynomial.C (MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k) 0)
theorem tangent_mem(D:Polynomial k)(b:ℕ)(P:Labels k):
  tangent k^b*P∈atPole D b:=by
 intro i hi
 rw[tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi]
 exact dvd_zero _
end Aster71.Banner
end
end
/- AsterBannerBadgeLift71 -/
section
/-! Pulling the translated contact back through any trial substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{T:Type} [CommRing T]{f₀:Labels k →+* Polynomial T}{δ:T}
theorem pole_badge(hD:f₀ (LC (cc D))=Polynomial.C δ)
  (hp:P∈atPole D a)(hl:P.natDegree≤l)(x y:Labels k)
  (hx:δ∣(f₀ (x-LC (xx 0)*y)).coeff 0):
  Badge δ a (f₀ (polar l x y P)):=by
 have ht:(Polynomial.taylor (xx 0) P).natDegree≤l:=by
  rw[Polynomial.natDegree_taylor]
  exact hl
 rw[←translated hl (xx 0),polar_sum ht,map_sum]
 refine Badge.sum fun i hi=> ?_
 rw[map_mul,map_mul,map_pow,map_pow]
 have hu:=(Badge.one hx).pow i
 have hc:Badge δ (a-i) (f₀ (LC ((Polynomial.taylor (xx 0) P).coeff i))):=by
  by_cases he:i<a
  · have hg:=map_dvd f₀ (map_dvd LC (hp i he))
    rw[map_pow,map_pow,hD] at hg
    exact Badge.of_dvd hg
  rw[Nat.sub_eq_zero_of_le (le_of_not_gt he)]
  exact Badge.zero _
 exact((hc.mul hu).weaken (by omega)).right _
namespace Axis
variable(A:Axis k)
def gapLine:=A.numerator-LC (xx 0)*A.denominator
theorem lift(hD:f₀ (LC (cc D))=Polynomial.C δ)
  (hp:P∈rack k l a w)(hq:Q.natDegree≤l)
  (hc:A.swap l P-LC H*Q∈atPole D a)(hx:δ∣(f₀ A.gapLine).coeff 0):
  Badge δ a (f₀ (LC (cc A.determinant)^l*P-LC H*polar l A.numerator A.denominator Q)):=by
 have hl:(A.swap l P-LC H*Q).natDegree≤l:=
  (Polynomial.natDegree_sub_le ..).trans
   (max_le (in_rack.mp (A.stable P hp)).1 ((Polynomial.natDegree_C_mul_le ..).trans hq))
 have he:=pole_badge hD hc hl A.numerator A.denominator hx
 rw[A.back_sub (in_rack.mp hp).1 Q H] at he
 exact he
end Axis
end Aster71.Banner
end
end
/- AsterBannerLabel71 -/
section
/-! The Taylor coefficient at a physical label and its substitution law. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{T:Type} [CommRing T]
def atLabel(z:k)(i:ℕ):Labels k →ₗ[Form k] Form k:=
 (Polynomial.lcoeff _ i).comp (Polynomial.taylor (cc (Polynomial.C z)))
theorem label_eq(z:k)(i:ℕ)(P:Labels k):
  atLabel z i P=(Polynomial.taylor (cc (Polynomial.C z)) P).coeff i:=rfl
theorem label_mul(z:k)(i:ℕ)(F:Form k)(P:Labels k):
  atLabel z i (LC F*P)=F*atLabel z i P:=by
 rw[label_eq,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,label_eq]
theorem label_line(z:k)(A B:Polynomial k):
  atLabel z 0 (line A B)=cc (A*Polynomial.C z+B):=by
 rw[label_eq,Polynomial.taylor_coeff_zero,line,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_add,map_mul]
def labelRead(z:k)(φ:Form k →+* T):Labels k →+* Polynomial T:=
 (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom (cc (Polynomial.C z))).toRingHom
theorem read_at(z:k)(φ:Form k →+* T)(P:Labels k)(i:ℕ):
  (labelRead z φ P).coeff i=φ (atLabel z i P):=
 Polynomial.coeff_map (p:=Polynomial.taylor (cc (Polynomial.C z)) P) φ i
theorem read_const(z:k)(φ:Form k →+* T)(F:Form k):
  labelRead z φ (LC F)=Polynomial.C (φ F):=by
 change (Polynomial.taylor _ (LC F)).map φ=_
 rw[Polynomial.taylor_C,Polynomial.map_C]
namespace Axis
variable(A:Axis k)
def factorAt(z:k):=A.grad*Polynomial.C z+A.base
theorem label_gap(z:k):
  atLabel z 0 A.gapLine=cc ((Polynomial.C A.anchor-Polynomial.C z)*A.unit)-xx 0*cc (A.factorAt z):=by
 rw[gapLine,map_sub,label_mul,numerator,denominator,label_line,label_line,factorAt]
 congr 2
 ring
end Axis
end Aster71.Banner
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Clipped
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def tag(i:Coord):=if i=3 then 1 else 0
theorem tag_eq(x:Shape):Finsupp.weight tag x=x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,tag]
theorem caps:F∈box k a w l↔F∈box k a w w∧WeightCap tag l F:=by
 constructor
 · intro hF
   constructor
   · refine mem_box.mpr fun x hx=> ?_
     obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp hF x hx)
     exact entry.mpr ⟨hd,hw,by rw[ord_eq] at hw;omega⟩
   · intro x hx
     rw[tag_eq]
     exact(entry.mp (mem_box.mp hF x hx)).2.2
 · rintro ⟨hf,hg⟩
   refine mem_box.mpr fun x hx=> ?_
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp hf x hx)
   exact entry.mpr ⟨hd,hw,by rw[←tag_eq];exact hg x hx⟩
theorem stable_cap{g:Form k →ₐ[Polynomial k] Form k}
  (hg:Contact.Stable g)(hF:F∈box k a w l):g F∈box k a w l:=by
 rw[caps] at hF ⊢
 refine⟨hg.in_box hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ WeightCap.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[tag_eq]
   rw[ord_eq] at hw
   rw[deg_eq] at hd
   by_cases hi:i=3
   · rw[tag,if_pos hi];omega
   have hi':i.val≤2:=(by decide:∀j:Fin 4,j≠3→j.val≤2) i hi
   rw[tag,if_neg hi]
   omega
theorem product(hF:F∈box k a w l)(hG:G∈box k b u z):
  F*G∈box k (a+b) (w+u) (l+z):=by
 rw[caps] at hF hG ⊢
 exact⟨mul_box hF.1 hG.1,hF.2.mul hG.2⟩
theorem series_cap{g:Shape→ℕ}(hf:F∈seriesSpace k (Contact.entries a w l) g):
  F∈box k a w l:=
 mem_box.mpr fun x hx=>(series_mem.mp hf x hx).1
theorem relax{g:Shape→ℕ}(hf:F∈seriesSpace k (Contact.entries a w l) g):
  F∈seriesSpace k (Contact.entries a w w) g:=
 series_mem.mpr fun x hx=>⟨mem_box.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩
theorem normal_cap(α β:k)(s₀:Scales k)(hF:F∈box k a w l):
  normalized α β s₀ F∈box k a w l:=
 stable_cap (g:=dilation α 0) (dilation_stable α 0)
  (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev PairedC(k:Type) [Field k] (a w z m:ℕ):=
 seriesSpace k (Contact.entries a w z) ord×seriesSpace k (Contact.entries a w z) (rest m)
def registerC(α β:k)(s₀:Scales k)(a w z m:ℕ):
  PairedC k a w z m →ₗ[k] Form k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem register_applyC(α β:k)(s₀:Scales k)(v:PairedC k a w z m):
  registerC α β s₀ a w z m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem paired_dimC(k:Type)[Field k](z:ℕ)(hm:a+2*w≤ m):
  finrank k (PairedC k a w z m)=columns a w z 1 m:=by
 letI:Module.Free k (seriesSpace k (Contact.entries a w z) ord):=Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) ord)
 letI:Module.Free k (seriesSpace k (Contact.entries a w z) (rest m)):=Module.Free.of_divisionRing k (seriesSpace k (Contact.entries a w z) (rest m))
 unfold PairedC
 rw[Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,columns]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=entry.mp hx
 rw[rest,one_mul]
 omega
theorem high_lowerC[CharP k 2130706433](α β:k)(z:ℕ)(hm:a+2*w≤ m):
  columns a w z 1 m≤finrank k (rangeAt α β a w z m):=by
 obtain⟨s₀⟩:=scales_exist k
 let f:=(channel α β m).comp (registerC α β s₀ a w z m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:registerC α β s₀ a w z m v∈LinearMap.ker (channel α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤rangeAt α β a w z m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨registerC α β s₀ a w z m v,Submodule.add_mem _ (series_cap v.1.property)
   (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,paired_dimC k z hm] at h
 exact h
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def BalancedC(a w z n:ℕ):=
 a+2*w≤n∧cost a w z n≤columns a w z 1 n
def columnListC(α:k)(a w z m:ℕ)(j: ↥(shifted a w z m)):=
 col α m j.val.1 j.val.2
theorem loss_incC(hm:m≤n)(w z:ℕ)(x:Shape):loss w z m x≤loss w z n x:=
 Nat.sub_le_sub_right hm _
variable[CharP k 2130706433]
theorem BalancedC.full(h:BalancedC a w z n)(α β:k):
  rangeAt α β a w z n=Contact.selected α a w z n:=
 Submodule.eq_of_le_of_finrank_le (Contact.upper ..)
  ((Contact.selected_bound ..).trans (h.2.trans (high_lowerC α β z h.1)))
theorem BalancedC.free(h:BalancedC a w z n)(α:k):
  LinearIndependent k (columnListC α a w z n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(shifted a w z n)≤finrank k (Contact.selected α a w z n)
 rw[Fintype.card_coe,card_shifted,←h.full α α]
 exact h.2.trans (high_lowerC α α z h.1)
theorem BalancedC.smaller(h:BalancedC a w z n)(hm:m≤n)(α β:k):
  rangeAt α β a w z m=Contact.selected α a w z m:=by
 apply le_antisymm (Contact.upper ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=col_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,project_smaller hm he⟩
def liftColumnC(a w z:ℕ)(hm:m≤n)(j: ↥(shifted a w z m)):
  ↥(shifted a w z n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<loss w z n j.val.1
  unfold loss Tickets.fee at hh ⊢
  omega⟩
theorem column_injC(a w z:ℕ)(hm:m≤n):
  Function.Injective (liftColumnC a w z hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
theorem carry_eqC(α:k)(hm:m≤n)(j: ↥(shifted a w z m)):
  columnListC α a w z n (liftColumnC a w z hm j) =
   project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2):=by
 rw[←colForm_add]
 rfl
theorem lift_relationC(hm:m≤n)(c: ↥(shifted a w z m)→k)
  (hc: ∑j,c j•columnListC α a w z m j=0):
  ∑j,c j•columnListC α a w z n (liftColumnC a w z hm j)=0:=by
 let u (j: ↥(shifted a w z m)):=colForm α j.val.1 j.val.2
 have h₀:=(project_rows α m c u).mp hc
 simp_rw [carry_eqC]
 apply(project_rows α n c (fun j=>lineX α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
theorem BalancedC.independent(h:BalancedC a w z n)(hm:m≤n)(α:k):
  LinearIndependent k (columnListC α a w z m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (column_injC a w z hm)) c (lift_relationC hm c hc)
theorem BalancedC.rank(h:BalancedC a w z n)(hm:m≤n)(α β:k):
  finrank k (rangeAt α β a w z m)=cost a w z m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,card_shifted] at he
 exact he
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def shadowC(H:Form k)(α β:k)(a w z m:ℕ):Submodule k (Image α m):=
 (box k a w z).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC(H:Form k)(α β:k)(a w z m:ℕ):=
 (shadowC H α β a w z m).mkQ.comp (channel α β m)
theorem shadow_leC(hb:H∈box k b u 2)(ha:b≤a)(hw:u≤w)(hz:2≤z):
  shadowC H α β (a-b) (w-u) (z-2) m≤rangeAt α β a w z m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg
theorem modTest_zeroC:modTestC H α β a w z m F=0↔
  ∃G∈box k a w z,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dimC(hp:Precision α β H j)(a w z m:ℕ):
  finrank k (shadowC H α β a w z m)=finrank k (rangeAt α β a w z (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_boundC[CharP k 2130706433](hb:H∈box k b u 2)(ha:b≤a)
  (hw:u≤w)(hz:2≤z)(hp:Precision α β H j)(hB:BalancedC (a-b) (w-u) (z-2) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤box k a w z):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) m))+cost (a-b) (w-u) (z-2) (m-j)
   ≤ cost a w z m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-2) m
 have hl:V≤(box k a w z).map f:=shadow_leC hb ha hw hz
 have h₁:Module.Finite k ((box k a w z).map f):=finite_rangeAt
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=cost (a-b) (w-u) (z-2) (m-j) from
  (shadow_dimC hp _ _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((box k a w z).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (upper_dim ..)
end
end
end Aster71.Clipped
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
namespace Axis
variable{A:Axis k}{z:k}{g₀:Polynomial k}
def residue(A:Axis k)(D:Polynomial k)(z:k)(g₀:Polynomial k):=
 D∣(Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.factorAt z
variable{T:Type} [CommRing T]{φ:Form k →+* T}
theorem gap_trace(hr:A.residue D z g₀)
  (ht:φ (cc D)∣φ (xx 0)-φ (cc g₀)):
  φ (cc D)∣(labelRead z φ A.gapLine).coeff 0:=by
 have hx:=map_dvd φ (map_dvd cc hr)
 rw[map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
 have hy:=dvd_mul_of_dvd_left ht (φ (cc (A.factorAt z)))
 rw[sub_mul] at hy
 rw[read_at,A.label_gap,map_sub,map_mul φ (xx 0)]
 have hh:=dvd_sub hx hy
 rwa[sub_sub_sub_cancel_right] at hh
theorem pull(hr:A.residue D z g₀)
  (ht:φ (cc D)∣φ (xx 0)-φ (cc g₀))
  (hp:P∈rack k l a w)(hq:Q.natDegree≤l)
  (hc:A.swap l P-LC H*Q∈atPole D a)(i:ℕ):
  ∃G,φ (cc D)^(a-i)∣φ (cc (A.determinant^l)*atLabel z i P-H*G):=by
 have he:=A.lift (read_const z φ (cc D)) hp hq hc (gap_trace hr ht) i
 rw[read_at,map_sub (atLabel z i),←map_pow LC,label_mul,label_mul,←map_pow cc] at he
 exact⟨_,he⟩
end Axis
end Aster71.Banner
end
end
/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def Light(h:ℕ)(F:Form k):= ∀x,(F.coeff x).natDegree<h
theorem Light.zero(hh:0<h):Light h (0:Form k):=by
 intro x
 simp[hh]
theorem Light.add(hF:Light h F)(hG:Light h G):Light h (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))
theorem Light.sum{ι:Type}(hh:0<h)(T:Finset ι)(f:ι→Form k)
  (hf:∀i∈T,Light h (f i)):Light h (∑i∈T,f i):=by
 induction T using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero hh
 | @insert a T ha ih=>
  rw[sum_insert ha]
  exact(hf a (mem_insert_self ..)).add (ih (fun i hi=>hf i (mem_insert_of_mem hi)))
theorem Light.nat_mul(hh:0<h)(hF:Light h F)(n:ℕ):Light h ((n:Form k)*F):=by
 induction n with
 | zero=>rw[Nat.cast_zero,zero_mul];exact zero hh
 | succ n ih=>rw[Nat.cast_succ,add_mul,one_mul];exact ih.add hF
theorem Light.mul_var(hh:0<h)(hF:Light h F)(i:Coord):Light h (F*xx i):=by
 intro x
 rw[MvPolynomial.coeff_mul_X']
 split
 · exact hF _
 rw[Polynomial.natDegree_zero]
 exact hh
theorem Light.mul_pow(hh:0<h)(hF:Light h F)(n:ℕ):Light h (F*xx 0^n):=by
 induction n with
 | zero=>rw[pow_zero,mul_one];exact hF
 | succ n ih=>rw[pow_succ,←mul_assoc];exact ih.mul_var hh _
theorem slab_light(hh:0<h)(hP:P∈slab k l a w h)(i:ℕ):Light h (P.coeff i):=
 ((thin_column hh).mp ((in_slab.mp hP).2 i)).2
theorem taylor_light(hh:0<h)(hP:P∈slab k l a w h)(i:ℕ):
  Light h ((Polynomial.taylor (xx 0) P).coeff i):=by
 rw[Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Light.sum hh
 intro j _
 rw[Polynomial.hasseDeriv_coeff]
 exact((slab_light hh hP _).nat_mul hh _).mul_pow hh _
end Aster71.Banner
end
end
/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem Light.cancel(hF:Light D.natDegree F)(h:cc D∣F):F=0:=by
 obtain⟨G,rfl⟩:=h
 by_contra he
 obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr he
 have hm:(cc D*G).coeff x≠0:=MvPolynomial.mem_support_iff.mp hx
 have hd:=hF x
 rw[MvPolynomial.coeff_C_mul] at hm hd
 exact(Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd
theorem residue_dvd(hD:0<D.natDegree)(hP:P∈slab k l a w D.natDegree)
  (he:P-LC (cc D)*Q∈atPole D b):tangent k^b∣P:=by
 have hz:LV^b∣Polynomial.taylor (xx 0) P:=by
  refine Polynomial.X_pow_dvd_iff.mpr fun i hi=> ?_
  have hh:=(dvd_pow_self (cc D) (show b-i≠0 by omega)).trans (he i hi)
  rw[map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
   Polynomial.coeff_C_mul] at hh
  exact(taylor_light hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
 obtain⟨S,hs⟩:=hz
 refine⟨Polynomial.taylor (-(xx 0)) S,?_⟩
 apply Polynomial.taylor_injective (xx 0)
 rw[tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]
theorem residue_pole(hD:0<D.natDegree)(hP:P∈slab k l a w D.natDegree):
  P∈atPole D b↔tangent k^b∣P:=by
 constructor
 · intro h
   apply residue_dvd (Q:=(0:Labels k)) hD hP
   have hh:P-LC (cc D)*(0:Labels k)=P:=by simp
   rw[hh]
   exact h
 rintro ⟨Q,rfl⟩
 exact tangent_mem D b Q
theorem pole_separate(hD:0<D.natDegree)(hP:P∈slab k l a w D.natDegree)
  (he:P-LC (cc D)*Q∈atPole D b):P∈atPole D b:=
 (residue_pole hD hP).mpr (residue_dvd hD hP he)
end Aster71.Banner
end
end
/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem box_zero_var:xx 0∈box k 1 0 0:=by
 refine mem_box.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[entry,ord_eq,deg_eq]
 simp[Finsupp.single_apply]
theorem raise_column(hh:0<h)(hF:F∈physical k a w w 0 h):
  xx 0*F∈physical k (a+1) w w 0 h:=by
 obtain⟨hb,hf⟩:=(thin_column hh).mp hF
 refine(thin_column hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using mul_box box_zero_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _
theorem drop_column(hh:0<h)(hF:xx 0*F∈physical k a w w 0 h):
  F∈physical k (a-1) w w 0 h∧(a=0→F=0):=by
 by_cases he:F=0
 · exact⟨by rw[he];exact Submodule.zero_mem _,fun _=>he⟩
 obtain⟨hb,hf⟩:=(thin_column hh).mp hF
 have hx:xx 0≠0:=MvPolynomial.X_ne_zero _
 rw[full_box,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
  Raw.index_mul hx he] at hb
 refine⟨(thin_column hh).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,fun x=> ?_⟩,by omega⟩
 rw[←MvPolynomial.coeff_X_mul x 0 F]
 exact hf _
theorem column_mono(ha:a≤b):physical k a w w 0 h≤physical k b w w 0 h:=by
 intro F hF
 refine phys_mem.mpr fun x hx=>⟨?_,(phys_mem.mp hF x hx).2⟩
 exact mem_box.mp (box_mono ha le_rfl le_rfl (phys_le hF)) x hx
end Aster71.Banner
end
end
/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem tangent_ne(k:Type)[Field k]:tangent k≠0:=Polynomial.X_sub_C_ne_zero _
theorem tangent_degree(k:Type)[Field k]:(tangent k).natDegree=1:=
 Polynomial.natDegree_X_sub_C _
theorem tangent_coeff(Q:Labels k)(i:ℕ):
  (tangent k*Q).coeff i=(LV*Q).coeff i-xx 0*Q.coeff i:=by
 have he:tangent k*Q=LV*Q-LC (xx 0)*Q:=_root_.sub_mul LV (LC (xx 0)) Q
 rw[he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
theorem raise_tangent(hh:0<h)(hP:P∈slab k l a w h):
  tangent k*P∈slab k (l+1) (a+1) w h:=by
 obtain⟨hd,hc⟩:=in_slab.mp hP
 refine in_slab.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_column hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact column_mono (by omega) (hc i)
theorem drop_rows(hh:0<h)(hP:tangent k*P∈slab k l a w h)(i:ℕ):
  P.coeff i∈physical k (a-1) w w 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_column hh
  have he:=(in_slab.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_column hh
  have he:=(in_slab.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (column_mono (Nat.sub_le _ _) ih.1)).mp he
theorem drop_tangent(hh:0<h)(hP:tangent k*P∈slab k l a w h):
  P∈slab k (l-1) (a-1) w h∧(a=0→ P=0):=by
 refine⟨in_slab.mpr ⟨?_,fun i=>(drop_rows hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_slab.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_rows hh hP i).2 ha
end Aster71.Banner
end
end
/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem raise_iterate(hh:0<h)(hP:P∈slab k l a w h)(b:ℕ):
  tangent k^b*P∈slab k (l+b) (a+b) w h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_tangent hh ih
theorem drop_iterate(hh:0<h)(hP:tangent k^b*P∈slab k l a w h):
  P∈slab k (l-b) (a-b) w h∧(a<b→ P=0):=by
 induction b generalizing l a with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_tangent hh hP
  obtain⟨hs,hz⟩:=ih hq
  rw[Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)
def remainderBox(k:Type)[Field k](l a w h b:ℕ):=
 if b≤a then slab k (l-b) (a-b) w h else ⊥
theorem residue_kernel(hD:0<D.natDegree)(hl:b≤l)(a w:ℕ):
  slab k l a w D.natDegree⊓atPole D b =
   (remainderBox k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD hp).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_iterate hD hp
   rw[remainderBox]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderBox] at hP
 split at hP
 · rename_i ha
   have hh:=raise_iterate hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end Aster71.Banner
end
end
/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M N L:Type} [AddCommGroup M][Module k M]
 [AddCommGroup N][Module k N][AddCommGroup L][Module k L]
theorem same_finite(V:Submodule k M)(f:M →ₗ[k] N)(g:M →ₗ[k] L)
  (h:∀x,f x=0↔g x=0)[Module.Finite k (V.map g)]:
  Module.Finite k (V.map f):=by
 have he:LinearMap.ker f=LinearMap.ker g:=by
  ext x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  exact h x
 have hg:Module.Finite k (LinearMap.range (g.domRestrict V)):=by
  rw[LinearMap.range_domRestrict]
  infer_instance
 rw[←LinearMap.range_domRestrict]
 have hh:=Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
 have hg':Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)):=by
  rw[LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
  exact hh
 exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange
theorem image_kernel(V W:Submodule k M)[Module.Finite k V]:
  finrank k (V.map W.mkQ)+finrank k (V⊓W:Submodule k M)=finrank k V:=by
 have hg:=(W.mkQ.domRestrict V).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
  ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
 exact hg
theorem inj_map_dim(V:Submodule k M){f:M →ₗ[k] N}(hf:Function.Injective f):
  finrank k (V.map f)=finrank k V:=by
 rw[←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
 exact fun _ _ he=>Subtype.ext (hf he)
theorem add_dim(V W:Submodule k M)[Module.Finite k V][Module.Finite k W]
  (h:Disjoint V W):
  finrank k (V⊔W:Submodule k M)=finrank k V+finrank k W:=by
 have he:=Submodule.finrank_sup_add_finrank_inf_eq V W
 rw[disjoint_iff.mp h,finrank_bot,add_zero] at he
 exact he
end Aster71.Banner
end
end
/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def testPole(D:Polynomial k)(b:ℕ):=
 Submodule.mkQ (R:=k) (M:=Labels k) (atPole D b)
def poleImage(D:Polynomial k)(l a w b:ℕ):=
 (rack k l a w).map (testPole D b)
def poleHead(D:Polynomial k)(l a w b:ℕ):=
 (slab k l a w D.natDegree).map (testPole D b)
def liftPole(D:Polynomial k)(b:ℕ):=
 (testPole D b).comp (LinearMap.mulLeft k (LC (cc D)))
def poleTail(D:Polynomial k)(l a w b:ℕ):=
 (rack k l a w).map (liftPole D b)
theorem pole_eq_zero:(testPole D b) P=0↔P∈atPole D b:=by
 unfold testPole
 rw[←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=Labels k) (atPole D b)]
theorem lift_apply(D:Polynomial k)(b:ℕ)(P:Labels k):
  liftPole D b P=(testPole D b) (LC (cc D)*P):=rfl
theorem pole_sum(hD:0<D.natDegree)(l a w b:ℕ):
  poleImage D l a w b=poleHead D l a w b⊔poleTail D l a w b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_labels hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono slab_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,rack_const D hP,rfl⟩
theorem pole_split(hD:0<D.natDegree)(l a w b:ℕ):
  Disjoint (poleHead D l a w b) (poleTail D l a w b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD hP
 rw[←pole_eq_zero,map_sub,he,sub_self]
instance head_finite:Module.Finite k (poleHead D l a w b):=by
 unfold poleHead
 infer_instance
end Aster71.Banner
end
end
/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
theorem shift_finite(V U W:Submodule k M)(f:M →ₗ[k] M)
  (h:∀x,f x∈U↔x∈W)(hg:Module.Finite k (V.map W.mkQ)):
  Module.Finite k (V.map (U.mkQ.comp f)):=by
 refine same_finite V _ W.mkQ fun x=> ?_
 rw[LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
  Submodule.ker_mkQ,Submodule.ker_mkQ]
 exact h x
theorem shift_rank(V U W:Submodule k M)(f:M →ₗ[k] M)
  (h:∀x,f x∈U↔x∈W):
  finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ):=by
 apply Contact.same_rank
 intro x
 rw[LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
  Submodule.ker_mkQ,Submodule.ker_mkQ]
 exact h x
theorem finite_sup(V W:Submodule k M)(hV:Module.Finite k V)(hW:Module.Finite k W):
  Module.Finite k (V⊔W:Submodule k M):=by infer_instance
end Aster71.Banner
end
end
/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
def contraction(U W:Submodule k M)(g:M →ₗ[k] M):=(U⊔W.map g).mkQ
theorem contract_zero(U W:Submodule k M)(g:M →ₗ[k] M)(x:M):
  contraction U W g x=0↔ ∃y∈W,x-g y∈U:=by
 rw[contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
 constructor
 · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
   exact⟨y,hy,by rw[add_sub_cancel_right];exact hu⟩
 rintro ⟨y,hy,h⟩
 exact⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩
theorem contract_rank(V U W S:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)(hg:∀x,g x∈U↔x∈U):
  finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
   ≤ finrank k (V.map U.mkQ):=by
 let T:=W.map (U.mkQ.comp g)
 let z:=T.mkQ.comp U.mkQ
 have ht:T≤V.map U.mkQ:=by
  rintro _ ⟨x,hx,rfl⟩
  exact⟨_,hw x hx,rfl⟩
 have he:∀x,contraction U W g x=0↔z x=0:=by
  intro x
  change _↔T.mkQ (U.mkQ x)=0
  rw[contract_zero,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨y,hy,hh⟩
    rw[←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
    exact⟨y,hy,hh.symm⟩
  rintro ⟨y,hy,hh⟩
  refine⟨y,hy,?_⟩
  rw[←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact hh.symm
 have hf:Module.Finite k (V.map z):=by
  unfold z
  rw[Submodule.map_comp]
  infer_instance
 have hs:S.map f≤V:=by
  rintro _ ⟨x,hx,rfl⟩
  exact hS x hx
 rw[Contact.same_rank _ _ (z.comp f) (fun x=>he (f x)),Submodule.map_comp,
  ←shift_rank W U U g hg]
 exact(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
  (Contact.cut_domain V _ T ht).le
end Aster71.Banner
end
end
/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem pole_factor(hH:Raw.Atom R H)(hD:D≠0)(n:ℕ):
  ¬ H∣cc D^n:=by
 intro hd
 have hg:=Raw.degree_factor (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
 rw[←map_pow,MvPolynomial.totalDegree_C] at hg
 exact hH.degree_pos.not_ge hg
theorem pole_cancel(hH:Raw.Atom R H)(hD:D≠0):
  LC H*P∈atPole D b↔P∈atPole D b:=by
 refine⟨fun hh i hi=> ?_,fun h=>pole_mul h _⟩
 have h₁:=hh i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
 obtain⟨F,hF⟩:=h₁
 have hg:H∣cc D^(b-i)*F:=hF ▸ dvd_mul_right _ _
 obtain⟨G,rfl⟩:=(hH.prime.dvd_or_dvd hg).resolve_left (pole_factor hH hD _)
 refine⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
 rw[hF,mul_left_comm]
theorem stretch(hh:H∈box k c u u)(hc:c≤a)(hu:u≤w)
  (hP:P∈rack k l (a-c) (w-u)):LC H*P∈rack k l a w:=by
 obtain⟨hd,hp⟩:=in_rack.mp hP
 refine in_rack.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 have he:=mul_box hh (hp i)
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he
end Aster71.Banner
end
end
/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
def lost(l a w b:ℕ):=
 if b≤a then (l-b+1)*sizeBox (a-b) w else 0
theorem lost_eq(hj:j<l)(a w:ℕ):
  lost l a w (j+1) =
   ∑x∈sheets w,(l-j)*(a-prefixDegree x-j):=by
 unfold lost
 split
 · rename_i ha
   rw[size_sheet,mul_sum]
   refine sum_congr rfl fun x _=>congrArg₂ Nat.mul (by omega) (by omega)
 symm
 refine sum_eq_zero fun x _=> ?_
 rw[show a-prefixDegree x-j=0 by omega,mul_zero]
theorem sum_choose2(n:ℕ): ∑i∈range (n+1),i=(n+1).choose 2:=by
 induction n with
 | zero=>decide
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]
theorem row_weight(hn:n≤l)(hb:n≤b):
  (∑j∈range b,(l-j)*(n-j))+(n+2).choose 3 =
   (l+1)*∑i∈range (n+1),i:=by
 induction n generalizing b l with
 | zero=>simp
 | succ n ih=>
  cases b with
  | zero=>omega
  | succ b=>
   cases l with
   | zero=>omega
   | succ l=>
    have hh:=ih (l:=l) (b:=b) (by omega) (by omega)
    rw[sum_range_succ',Nat.sub_zero,Nat.sub_zero]
    simp only[Nat.succ_sub_succ_eq_sub]
    rw[show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
     show(n+2).choose 2= ∑i∈range (n+2),i from (sum_choose2 _).symm,
     sum_range_succ (n:=n+1)]
    calc
     _=((∑j∈range b,(l-j)*(n-j))+(n+2).choose 3)+
      ((l+1)*(n+1)+(∑i∈range (n+1),i)+(n+1)):=by ring
     _=_:=by rw[hh];ring
end Aster71.Banner
end
end
/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem tail_finite(hn:D≠0)(ih:Module.Finite k (poleImage D l a w b)):
  Module.Finite k (poleTail D l a w (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem tail_rank(hn:D≠0)(l a w b:ℕ):
  finrank k (poleTail D l a w (b+1))=finrank k (poleImage D l a w b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp
end Aster71.Banner
end
end
/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem pole_initial(D:Polynomial k)(l a w:ℕ):poleImage D l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top
theorem pole_finite(hD:0<D.natDegree)(l a w b:ℕ):
  Module.Finite k (poleImage D l a w b):=by
 induction b with
 | zero=>rw[pole_initial];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (poleTail D l a w (b+1)):=
   tail_finite hn ih
  rw[pole_sum hD]
  exact finite_sup (poleHead D l a w (b+1)) (poleTail D l a w (b+1)) head_finite ht
theorem step_rank(hD:0<D.natDegree)(l a w b:ℕ):
  finrank k (poleImage D l a w (b+1))=
   finrank k (poleHead D l a w (b+1))+finrank k (poleImage D l a w b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=pole_finite hD l a w b
 have ht:Module.Finite k (poleTail D l a w (b+1)):=
  tail_finite hn hi
 rw[pole_sum hD]
 have he:= @add_dim k _ _ _ _ (poleHead D l a w (b+1)) (poleTail D l a w (b+1))
  head_finite ht (pole_split hD l a w (b+1))
 rw[he]
 exact congrArg (finrank k (poleHead D l a w (b+1)) + ·) (tail_rank hn l a w b)
theorem head_rank(hD:0<D.natDegree)(hl:b≤l)(a w:ℕ):
  finrank k (poleHead D l a w b)+D.natDegree*lost l a w b =
   D.natDegree*((l+1)*sizeBox a w):=by
 have hr:=image_kernel (M:=Labels k) (slab k l a w D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[residue_kernel hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderBox k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,slab_dim] at hr
 change finrank k (poleHead D l a w b)+finrank k (remainderBox k l a w D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[lost,remainderBox]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,slab_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
end Aster71.Banner
end
end
/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
theorem loss_total(hw:w≤a)(ha:a≤b)(hb:b≤l):
  (∑j∈range b,lost l a w (j+1))+poleBox a w+(l+1)*derBox a w =
   (l+1)*degBox a w:=by
 have hq: ∑j∈range b,lost l a w (j+1) =
   ∑x∈sheets w,∑j∈range b,(l-j)*(a-prefixDegree x-j):=by
  rw[sum_comm (s:=sheets w)]
  exact sum_congr rfl fun j hj=>lost_eq ((mem_range.mp hj).trans_le hb) a w
 rw[hq,poleBox,der_sheet,deg_sheet,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hp:=(prefix_le hx).trans hw
 have hn:a-prefixDegree x≤b:=by omega
 rw[row_weight (hn.trans hb) hn,show a+1-prefixDegree x=a-prefixDegree x+1 by omega,
  sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]
end Aster71.Banner
end
end
/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem depth_rank(hD:0<D.natDegree)(hb:b≤l)(a w:ℕ):
  finrank k (poleImage D l a w b)+D.natDegree*(∑j∈range b,lost l a w (j+1))=
   D.natDegree*(b*((l+1)*sizeBox a w)):=by
 induction b with
 | zero=>rw[pole_initial,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[step_rank hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   head_rank hD hb,ih (by omega)]
  ring
theorem full_rank(hD:0<D.natDegree)(hw:w≤a)(ha:a≤b)(hb:b≤l):
  finrank k (poleImage D l a w b)+D.natDegree*((l+1)*degBox a w)=
   D.natDegree*((l+1)*(b*sizeBox a w+derBox a w)+poleBox a w):=by
 rw[←loss_total hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,depth_rank hD hb]
 ring
end Aster71.Banner
end
end
/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem partial_tube_var(α β:k)(i:Coord):
  6*lineX α*tube α β (pderiv 3 (xx i)) =
   lineX α*pderiv 2 (tube α β (xx i))-pderiv 3 (tube α β (xx i)):=by
 have h₂ (j:Coord):pderiv j (2:Form k)=0:=by rw[←map_ofNat cc,pderiv_C]
 have h₆ (j:Coord):pderiv j (6:Form k)=0:=by rw[←map_ofNat cc,pderiv_C]
 fin_cases i<;>simp[tube_X,lead,lineX,pderiv_X,h₂,h₆]<;>ring
theorem partial_tube(α β:k)(F:Form k):
  6*lineX α*tube α β (pderiv 3 F) =
   lineX α*pderiv 2 (tube α β F)-pderiv 3 (tube α β F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  linear_combination hf+hg
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  linear_combination tube α β (xx i)*hf+tube α β F*partial_tube_var α β i
theorem partial_local(i:Coord)(hh:lineX α^m∣F):
  lineX α^m∣pderiv i F:=by
 obtain⟨G,rfl⟩:=hh
 rw[lineX,←map_pow,pderiv_C_mul]
 exact dvd_mul_right ..
theorem partial_drop[CharP k 2130706433](hh:lineX α^m∣tube α β F):
  lineX α^(m-1)∣tube α β (pderiv 3 F):=by
 have h:lineX α^m∣6*lineX α*tube α β (pderiv 3 F):=by
  rw[partial_tube]
  exact dvd_sub (dvd_mul_of_dvd_right (partial_local 2 hh) _) (partial_local 3 hh)
 have h₆:=six_unit (cc)
 rw[mul_assoc] at h
 apply cancel_line
 rw[pow_one]
 obtain⟨q,hq⟩:=h₆.exists_left_inv
 have ht:=dvd_mul_of_dvd_right h q
 rwa[←mul_assoc,hq,one_mul] at ht
end Aster71.Contact
end
end
/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M:Type} [CommRing M]{T:M}{v₁:Coord→M}
def arc(v₁ x:Coord→M):Coord→M:=
 (fun i=>x 0*v₁ i)+(fun i=>x 1*tick v₁ i)+
  (fun i=>x 2*tick (tick v₁) i)+(fun i=>x 3*tick (tick (tick v₁)) i)
theorem moves.arc(h:moves T 0 v₁)(x:Coord→M):moves T 0 (arc v₁ x):=by
 simpa only[mul_zero,zero_add,Contact.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
  (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))
theorem arc_eq(v₁ x:Coord→M):arc v₁ x =
  ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
   x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0]:=by
 ext i:1
 fin_cases i<;>simp[arc,tick]<;>ring
def perturb(P Z₀:Polynomial k):Coord→Form k:=
 (fun i=>cc (state P i))+arc (fun i=>cc (state Z₀ i)) xx
theorem perturb_moves{P Z₀:Polynomial k}(hp:P.eval α=β)(hz:Z₀.eval α=0):
  moves (lineX α) (cc (Polynomial.C β)) (perturb P Z₀):=by
 have hh:=(state_moves α P).map cc
 have he:=(state_moves α Z₀).map cc
 rw[hp] at hh
 rw[hz,map_zero,map_zero] at he
 simpa only[add_zero,lineX,perturb] using hh.add (he.arc xx)
theorem perturb_pass[CharP k 2130706433]{P Z₀:Polynomial k}
  (hp:P.eval α=β)(hz:Z₀.eval α=0)
  (he:lineX α^m∣tube α β F):
  lineX α^m∣aeval (perturb P Z₀) F:=
 (perturb_moves hp hz).passes cc he
end Aster71.Contact
end
end
/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M:Type} [CommRing M]{v₀ v₁:Coord→M}{J:Ideal M}
theorem solve_step{u b r:M}(hu:IsUnit u)(hb:b∈J)(hr:r∈J):
  ∃x∈J,b+u*x=r:=by
 obtain⟨t,he⟩:=hu.exists_right_inv
 refine⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
 rw[←mul_assoc,he,one_mul]
 ring
theorem undo_arc(h₀:IsUnit (v₀ 0))(h₂:IsUnit (2:M))(h₆:IsUnit (6:M))
  (hv:∀i,v₁ i∈J):∃x:Coord→M,(∀i,x i∈J)∧arc v₀ x=v₁:=by
 obtain⟨x,hx,ex⟩:=solve_step h₀ (J.zero_mem) (hv 0)
 have hxi (i):=Ideal.mul_mem_right (v₀ i) J hx
 obtain⟨y,hy,ey⟩:=solve_step h₀ (hxi 1) (hv 1)
 have hyi (n:M) (i):=Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
 obtain⟨z,hz,ez⟩:=solve_step (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
 have hzi:=Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
 obtain⟨w,hw,ew⟩:=solve_step (h₆.mul h₀)
  (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
 refine⟨![x,y,z,w],?_,?_⟩
 · intro i
   fin_cases i
   · exact hx
   · exact hy
   · exact hz
   exact hw
 rw[arc_eq]
 ext i:1
 fin_cases i<;>simp
 · linear_combination ex
 · linear_combination ey
 · linear_combination ez
 linear_combination ew
end Aster71.Contact
end
end
/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
def point(E:Type)[Field E][Algebra (Polynomial k) E](P:Polynomial k):Coord→E:=
 fun i=>algebraMap (Polynomial k) E (state P i)
theorem arc_map{U V:Type} [CommRing U][CommRing V]
  (φ:U →+* V)(f g:Coord→U)(i:Coord):
  φ (arc f g i)=arc (φ ∘ f) (φ ∘ g) i:=by
 rw[arc_eq,arc_eq]
 fin_cases i<;>simp[map_ofNat]
theorem arrange{P Z₀:Polynomial k}(y:Coord→MvPolynomial Coord E)
  (hy:arc (fun i=>CE (point E Z₀ i)) y=XE)(F:Form k):
  aeval y (toE (aeval (perturb P Z₀) F))=around (point E P) (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>simp[around]
 | add P Q hp hq=>simp only[map_add,hp,hq]
 | mul_X Q i hq=>
  simp only[map_mul,hq,map_X,aeval_X]
  congr 1
  rw[perturb,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
   arc_map,←AlgHom.coe_toRingHom,arc_map]
  have hC:((aeval y:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E):MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i=>cc (state Z₀ i)) =
    (fun i=>CE (point E Z₀ i)):=by
   ext i:1
   simp[point]
  have hX:((aeval y:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E):MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx)=y:=by
   ext i:1
   simp
  rw[hC,hX,hy,around,aeval_X]
  rfl
theorem inverse[CharP k 2130706433]{Z₀:Polynomial k}(hz:Z₀≠0):
  ∃y:Coord→MvPolynomial Coord E,(∀i,y i∈idealOfVars Coord E) ∧
   arc (fun i=>CE (point E Z₀ i)) y=XE:=by
 refine undo_arc ?_ ?_ (six_unit ((CE).comp ν)) ?_
 · exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
 · have hh:(2:k)≠0:=by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
   simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
 exact fun i=>Ideal.subset_span ⟨i,rfl⟩
end Aster71.Contact
end
end
/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def TiltBound(g h:ℕ)(F:Form k):=
 ∀x:Shape,(F.coeff x).natDegree≤h+g*x.degree
variable{g:ℕ}
theorem TiltBound.mono(hf:TiltBound g h F)(hh:h≤ m):
  TiltBound g m F:=fun x=>(hf x).trans (Nat.add_le_add_right hh _)
theorem TiltBound.add(hf:TiltBound g h F)(ht:TiltBound g h G):
  TiltBound g h (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)
theorem TiltBound.mul(hf:TiltBound g h F)(ht:TiltBound g m G):
  TiltBound g (h+m) (F*G):=by
 intro x
 rw[MvPolynomial.coeff_mul]
 apply Polynomial.natDegree_sum_le_of_forall_le
 rintro ⟨i,j⟩ hij
 have he:i+j=x:=mem_antidiagonal.mp hij
 subst x
 rw[map_add,mul_add]
 exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))
theorem TiltBound.const{P:Polynomial k}(hp:P.natDegree≤h)(g:ℕ):
  TiltBound g h (cc P):=by
 intro x
 rw[MvPolynomial.coeff_C]
 split
 · exact hp.trans (Nat.le_add_right ..)
 simp
theorem TiltBound.num(g r:ℕ):TiltBound g 0 (r:Form k):=by
 simpa only[map_natCast] using TiltBound.const
  (P:=Polynomial.C (r:k)) (show(Polynomial.C (r:k)).natDegree≤0 by simp) g
theorem TiltBound.pow(hf:TiltBound g h F)(n:ℕ):
  TiltBound g (h*n) (F^n):=by
 induction n with
 | zero=>simpa only[pow_zero,mul_zero,Nat.cast_one] using TiltBound.num (k:=k) g 1
 | succ n ih=>
  rw[pow_succ,mul_add,mul_one]
  exact ih.mul hf
theorem TiltBound.sum{ι:Type}{s:Finset ι}{f:ι→Form k}
  (hf:∀i∈s,TiltBound g h (f i)):
  TiltBound g h (∑i∈s,f i):=by
 intro x
 rw[MvPolynomial.coeff_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 exact fun i hi=>hf i hi x
theorem TiltBound.coord{P:Polynomial k}(hp:P.natDegree≤h+g)(i:Coord):
  TiltBound g h (xx i*cc P):=by
 intro x
 rw[mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
 split
 · rename_i he
   rw[←he,mul_one,Finsupp.degree_single,mul_one]
   exact hp
 simp
end Aster71.Contact
end
end
/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{P Z₀:Polynomial k}
theorem state_deg(hp:P.natDegree≤d)(i:Coord):(state P i).natDegree≤d:=by
 have ht {Q:Polynomial k} (hq:Q.natDegree≤d):
   (Polynomial.derivative Q).natDegree≤d:=
  (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
 fin_cases i
 · exact hp
 · exact ht hp
 · exact ht (ht hp)
 · exact ht (ht (ht hp))
theorem TiltBound.scale(hf:TiltBound g h F)(m:ℕ):
  TiltBound g h ((m:Form k)*F):=by
 simpa only[zero_add] using (TiltBound.num g m).mul hf
theorem perturb_height(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)(i:Coord):
  TiltBound g d (perturb P Z₀ i):=by
 have hl (i j:Coord):=TiltBound.coord (state_deg hz j) i
 rw[perturb,Pi.add_apply,arc_eq]
 apply(TiltBound.const (state_deg hp i) _).add
 fin_cases i
 · exact hl 0 0
 · exact(hl 0 1).add (hl 1 0)
 · simp only[mul_assoc]
   exact_mod_cast
    ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
 · simp only[mul_assoc]
   exact_mod_cast
    (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)
theorem perturb_total(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (hf:altitude d F≤h):TiltBound g h (aeval (perturb P Z₀) F):=by
 have ht:=perturb_height hp hz
 rw[F.as_sum,map_sum]
 refine TiltBound.sum fun x hx=> ?_
 have he:=altitude_iff.mp hf x hx
 rw[deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
 rw[mono_eq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 exact(((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he
end Aster71.Contact
end
end
/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{g:ℕ}{P:Polynomial k}{J:Finset ι}
theorem packet_dvd(hi:Function.Injective pin)
  (hF:∀i∈J,lineX (pin i)^m∣F)(x:Shape):
  (locator pin J)^m∣F.coeff x:=by
 rw[locator,←Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 · intro i _ j _ hij
   exact(Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
 intro i hi
 have he:=hF i hi
 rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
 exact he x
theorem packet_zero(hi:Function.Injective pin)
  (hF:∀i∈J,lineX (pin i)^m∣F)(ht:TiltBound g h F)
  (hx:h+g*x.degree<J.card*m):F.coeff x=0:=by
 by_contra he
 have hh:=Polynomial.natDegree_le_of_dvd (packet_dvd hi hF x) he
 rw[Polynomial.natDegree_pow,locator_degree,mul_comm] at hh
 exact hx.not_ge (hh.trans (ht x))
theorem perturb_zero[CharP k 2130706433](hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hz:J.card=d+g)(hits:∀i∈J,P.eval (pin i)=msg i)
  (hf:altitude d F≤h)(ha:accepts pin msg m F)
  (hx:h+g*x.degree<J.card*m):
  (aeval (perturb P (locator pin J)) F).coeff x=0:=by
 refine packet_zero hi (fun i hj=>perturb_pass (hits i hj)
  ((locator_eval pin J hi i).mpr hj) (ha i)) ?_ hx
 exact perturb_total hp (by rw[locator_degree,hz]) hf
end Aster71.Contact
end
end
/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type}{pin msg:ι→k}
variable[CharP k 2130706433]{g:ℕ}{P Z₀:Polynomial k}{J:Finset ι}
theorem order_of_perturb(hz:Z₀≠0)
  (hf:∀x:Shape,x.degree<n→(aeval (perturb P Z₀) F).coeff x=0):
  toE F∈thick (point E P) n:=by
 obtain⟨y,hy,he⟩:=inverse (E:=E) hz
 change around (point E P) (toE F)∈idealOfVars Coord E^n
 rw[←arrange y he]
 refine map_origin (F:=aeval y) (fun i=>by rw[aeval_X];exact hy i) ?_
 rw[mem_pow_idealOfVars_iff']
 intro x hx
 rw[coeff_map,hf x hx,map_zero]
theorem order_at(hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hz:J.card=d+g)(hits:∀i∈J,P.eval (pin i)=msg i)
  (hf:altitude d F+g*j< m*J.card)(ha:accepts pin msg m F):
  toE F∈thick (point E P) (j+1):=by
 refine order_of_perturb (locator_ne pin J) fun x hx=>
  perturb_zero hi hp hz hits le_rfl ha ?_
 rw[mul_comm J.card]
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf
end Aster71.Contact
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterPhysicalRead71 -/
section
/-! Evaluate on actual jets before passing to the rational function field. Differentiation saves one jet degree in the physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{P:Polynomial k}
theorem read_degree(hp:P.natDegree≤d)(F:Form k):
  (eval (state P) F).natDegree≤altitude d F:=by
 conv=>lhs;rw[F.as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 rw[eval_monomial,Finsupp.prod]
 refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (ceiling d F x hx))
 refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
 rw[Finsupp.degree_eq_sum,mul_sum]
 have hh (i:Coord):=Polynomial.natDegree_pow_le_of_le (x i) (state_deg hp i)
 refine(sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
  (sum_le_sum fun i _=> ?_)
 simpa only[mul_comm] using hh i
theorem partial_height(i:Coord)(hF:pderiv i F≠0)(d:ℕ):
  altitude d (pderiv i F)+d≤altitude d F:=by
 have hh (x:Shape) (hx:x∈(pderiv i F).support):
   ((pderiv i F).coeff x).natDegree+d*x.degree+d≤altitude d F:=by
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he ⊢
  have hf:=ceiling d F _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one,←add_assoc] at hf
  refine(Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _).trans hf
  have hx':((x i:Polynomial k)+1).natDegree=0:=by
   rw[←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
   exact Polynomial.natDegree_C _
  exact Polynomial.natDegree_mul_le.trans (by rw[hx',add_zero])
 obtain⟨x,hx⟩:=support_nonempty.mpr hF
 have hd:d≤altitude d F:=(Nat.le_add_left ..).trans (hh _ hx)
 apply(Nat.le_sub_iff_add_le hd).mp
 exact altitude_iff.mpr fun x hx=>(Nat.le_sub_iff_add_le hd).mpr (hh _ hx)
theorem read_field(P:Polynomial k)(F:Form k):
  eval (point E P) (toE F)=ν (eval (state P) F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[map_C,eval_C,eval_C]
 | add F G hf hg=>simp only[map_add,hf,hg]
 | mul_X F i hf=>rw[map_mul,map_mul,hf,map_X,eval_X,map_mul,map_mul,eval_X];rfl
theorem read_zero:
  eval (point E P) (toE F)=0↔eval (state P) F=0:=by
 rw[read_field,map_eq_zero_iff ν (IsFractionRing.injective ..)]
theorem read_order[CharP k 2130706433](hp:P.eval α=β)
  (hh:lineX α^m∣tube α β F):localX α^m∣eval (state P) F:=by
 have ht:=state_moves α P
 rw[hp] at ht
 exact moves.passes (RingHom.id (Polynomial k)) ht hh
end Aster71.Contact
end
end
/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{P:Polynomial k}{μ:ι→ℕ}
theorem roots_bound(hi:Function.Injective pin)(hn:P≠0)
  (hh:∀i∈J,localX (pin i)^(μ i)∣P):
  ∑i∈J,μ i≤P.natDegree:=by
 have hd: ∏i∈J,localX (pin i)^(μ i)∣P:=by
  refine prod_dvd_of_coprime ?_ hh
  exact fun _ _ _ _ he=>(Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right
 have ht:=Polynomial.natDegree_le_of_dvd hd hn
 rw[Polynomial.natDegree_prod_of_monic _ _
  (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at ht
 simpa only[localX,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using ht
theorem sum_shortfall(J:Finset ι)(μ:ι→ℕ)(e m:ℕ):
  m*J.card≤(∑i∈J,(m-e*μ i))+e*∑i∈J,μ i:=by
 rw[mul_sum,←sum_add_distrib,mul_comm m,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>by omega
theorem sum_adjust(J:Finset ι)(μ:ι→ℕ):
  ∑i∈J,μ i≤(∑i∈J,(μ i-1))+J.card:=by
 have ht:J.card= ∑_∈J,(1:ℕ):=by simp
 rw[ht,←sum_add_distrib]
 exact sum_le_sum fun i _=>by omega
variable[CharP k 2130706433]
theorem regular_sum(hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hits:∀i∈J,P.eval (pin i)=msg i)
  (hh:∀i,Precision (pin i) (msg i) H (μ i))
  (hs:eval (state P) (pderiv 3 H)≠0):
  (∑i∈J,μ i)+d≤altitude d H+J.card:=by
 have hn:pderiv 3 H≠0:=fun he=>hs (by rw[he,map_zero])
 have ht:=roots_bound (J:=J) (μ:=fun i=>μ i-1) hi hs
  (fun i h=>read_order (hits i h) (partial_drop (hh i).divides))
 have he:=(Nat.add_le_add_right (ht.trans (read_degree hp _)) d).trans (partial_height 3 hn d)
 have hh':=sum_adjust J μ
 omega
end Aster71.Contact
end
end
/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def multiple(H:Form k)(a w d n:ℕ):=
 (physical k (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finite:Module.Finite k (multiple H a w d n):=by
 unfold multiple
 infer_instance
theorem multiple_dim(H:Form k)(a w d n:ℕ):
  finrank k (multiple H a w d n) ≤
   columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d (n-altitude d H):=by
 rw[←physical_dim k]
 exact Submodule.finrank_map_le ..
theorem factor_physical(hF:F∈physical k a w w d n)(hd:H∣F):
  F∈multiple H a w d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(physical_iff hn).mp hF
 rw[full_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂] at hb
 rw[altitude_mul h₁ h₂] at hh
 refine⟨G,(physical_iff (by omega)).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,by omega⟩,rfl⟩
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
theorem quotient_pick{δ:ℕ}(h₁:∀i,finrank k ((physical k a w w d n).map
  (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ)
  (h₂:Fintype.card ι*δ+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<columns a w w d n):
  ∃F∈physical k a w w d n,¬H∣F∧ ∀i,∃G,lineX (pin i)^(r₀ i) ∣
   tube (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈physical k a w w d n,(∀i,f i F=0)→F∈multiple H a w d n:=by
  intro F hF hh
  apply factor_physical hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
  (P:=T) f he
 rw[physical_dim] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h₁ i
end Aster71.Contact
end
end
/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{P:Polynomial k}{μ:ι→ℕ}
def congruent(pin msg:ι→k)(μ:ι→ℕ)(H F:Form k):=
 ∀i,∃G,lineX (pin i)^(μ i)∣tube (pin i) (msg i) (F-H*G)
def limitAt(d L m e:ℕ):=m*178286-e*(L+178286-d)
variable[CharP k 2130706433]
theorem read_congruent(hi:Function.Injective pin)(hp:P.natDegree≤d)
  (hits:∀i∈J,P.eval (pin i)=msg i)
  (hF:congruent pin msg μ H F)(hz:eval (state P) H=0)
  (ht:altitude d F < ∑i∈J,μ i):
  eval (state P) F=0:=by
 by_contra he
 refine ht.not_ge ((roots_bound hi he ?_).trans (read_degree hp F))
 intro i hi
 obtain⟨G,hG⟩:=hF i
 have hh:=read_order (hits i hi) hG
 rwa[map_sub,map_mul,hz,zero_mul,sub_zero] at hh
theorem regular_vanish(hi:Function.Injective pin)(hp:P.natDegree≤d)
  (hits:∀i∈J,P.eval (pin i)=msg i)(hc:J.card=178286)
  (hh:∀i,Precision (pin i) (msg i) H (μ i))
  (hF:congruent pin msg (fun i=>m-e*μ i) H F)
  (hz:eval (state P) H=0)(hs:eval (state P) (pderiv 3 H)≠0)
  (ht:altitude d F<limitAt d (altitude d H) m e):
  eval (state P) F=0:=by
 have he:=regular_sum hi hp hits hh hs
 rw[hc] at he
 have hw:=Nat.mul_le_mul_left e
  (show ∑i∈J,μ i≤altitude d H+178286-d by omega)
 have hx:=sum_shortfall J μ e m
 rw[hc] at hx
 apply read_congruent hi hp hits hF hz
 unfold limitAt at ht
 omega
end Aster71.Contact
end
end
/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
structure Meter(b u a w m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 high:∃n,m≤n∧Balanced (a-b) (w-u) n
 localFee:∀j≤b+u,
  cost a w w (m-e*j)≤δ+cost (a-b) (w-u) (w-u) (m-(e+1)*j)
def Gain(d L b u a w m e δ:ℕ):=
 let n:=limitAt d L m e
 262144*δ+columns (a-b) (w-u) (w-u) d (n-L)<columns a w w d n
variable{δ:ℕ} [CharP k 2130706433]
theorem Meter.fee(h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((physical k a w w d n).map
   (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
  h.size h.width hp hb (show m-e*j-j≤t by omega)
  (physical k a w w d n) phys_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
theorem Meter.pick[Fintype ι]{μ:ι→ℕ}(h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  ∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=
 quotient_pick (r₀:=fun i=>m-e*μ i) (fun i=>h.fee hH (hp i) _ _) (by rw[hc];exact hg)
end Aster71.Contact
end
end
/- AsterBannerReserve71 -/
section
/-! Remaining coefficient space after the independent grid conditions have been imposed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
def reserve(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈physical k a w w d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _
theorem in_reserve:F∈reserve pin msg μ H a w d n↔
  F∈physical k a w w d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_le:reserve pin msg μ H a w d n≤physical k a w w d n:=
 fun _ hf=>hf.1
instance finite_reserve:Module.Finite k (reserve pin msg μ H a w d n):=
 Submodule.finiteDimensional_of_le reserve_le
variable[Fintype ι]
theorem reserve_bound[CharP k 2130706433](h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  columns a w w d n≤262144*δ+finrank k (reserve pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n)
  (W:=reserve pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine in_reserve.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hH (hp i) d n
end Aster71.Banner
end
end
/- AsterBannerCurtail71 -/
section
/-! Lower bound for the space satisfying the contracted constraint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
def curtail(U W S:Submodule k M)(g f:M →ₗ[k] M):=
 S⊓LinearMap.ker ((contraction U W g).comp f)
theorem in_curtail(U W S:Submodule k M)(g f:M →ₗ[k] M)(x:M):
  x∈curtail U W S g f↔x∈S∧ ∃y∈W,f x-g y∈U:=by
 rw[curtail,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,contract_zero]
theorem curtail_bound(V U W S:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))(hs:Module.Finite k S)
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)(hg:∀x,g x∈U↔x∈U):
  finrank k S+finrank k (W.map U.mkQ)
   ≤ finrank k (V.map U.mkQ)+finrank k (curtail U W S g f):=by
 have hr:=contract_rank V U W S g f hv hS hw hg
 have hf:Module.Finite k (curtail U W S g f):=
  Submodule.finiteDimensional_of_le (inf_le_left:curtail U W S g f≤S)
 have ht:=Contact.cut_dim (V:=S) (W:=curtail U W S g f) ((contraction U W g).comp f)
  (fun _ hx he=>⟨hx,LinearMap.mem_ker.mpr he⟩)
 omega
end Aster71.Banner
end
end
/- AsterBannerArchive71 -/
section
/-! Interpolation on the grid and at the common pole, modulo local multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
def archive(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)
  (π:Labels k →ₗ[k] Labels k)(l a w d n:ℕ):=
 curtail (k:=k) (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
  (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_archive:P∈archive pin msg μ H D π l a w d n↔
  P∈palette l (reserve pin msg μ H a w d n) ∧
   ∃Q∈rack k l (a-H.totalDegree) (w-Raw.index H),π P-LC H*Q∈atPole D a:=by
 unfold archive
 exact in_curtail (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
  (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π P
theorem archive_le:archive pin msg μ H D π l a w d n≤physically k l a w d n:=
 fun _ hp=>palette_mono le_rfl reserve_le (in_archive.mp hp).1
instance finite_archive:Module.Finite k (archive pin msg μ H D π l a w d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) archive_le
theorem archive_rank(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserve pin msg μ H a w d n)+
    finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
   finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
  (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
 have h₄:=h₃ (fun P hP=>stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
 have h₅:=h₄ (fun P=>pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←palette_dim]
 exact h₅
end Aster71.Banner
end
end
/- AsterBannerMoney71 -/
section
/-! Accounting identity for the two local ranks and the two physical dimensions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
def credit(l a w b u n L h:ℕ):=
 (l+1)*(n*sizeBox a w+L*sizeBox (a-b) (w-u)+131071*degBox (a-b) (w-u)+
  h*derBox (a-b) (w-u))+h*poleBox (a-b) (w-u)
def debit(l a w b u n h δ c:ℕ):=
 (l+1)*(n*sizeBox (a-b) (w-u)+131071*degBox a w+h*derBox a w+262144*δ+c)+h*poleBox a w
theorem paid(z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x≤262144*δ+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀ <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z (h₁.trans (Nat.add_le_add_right h₅ _))
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hv h₃ h₄ h₆ h₇ ⊢
 omega
end Aster71.Banner
end
end
/- AsterBannerSurplus71 -/
section
/-! Positive surplus over a prescribed layer budget after charging all global multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
open Raw
theorem residual_columns{L:ℕ}(hn:L+131071*(a-b)≤n)(w h:ℕ):
  (n+h*a)*sizeBox (a-b) w =
   columns (a-b) w w (131071+h) (n+h*a-L)+(131071+h)*degBox (a-b) w+L*sizeBox (a-b) w:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←linear_exact he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem archive_surplus(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:w≤a)(hw:w-Raw.index H≤a-H.totalDegree)(hl:a≤l)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (archive pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lower a w (131071+h) (n+h*a)
 have h₂:=residual_columns hn (w-u) h
 have h₃:=full_rank hD ha le_rfl hl
 have h₄:=full_rank hD hw (Nat.sub_le _ _) hl
 have h₅:=reserve_bound hM hh hf hc (131071+h) (n+h*a)
 have h₆:=archive_rank hh hD hM.size hM.width hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
  (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
  (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end Aster71.Banner
end
end
/- AsterBannerCeiling71 -/
section
/-! Physical height modulo any polynomial multiple of the static equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem scale_column(D:Polynomial k)(hF:F∈physical k a w w d n)
  (hd:n=0∨D.natDegree+n≤m):cc D*F∈physical k a w w d m:=by
 refine phys_mem.mpr fun x hx=> ?_
 have h:=MvPolynomial.mem_support_iff.mp hx
 rw[MvPolynomial.coeff_C_mul] at h
 obtain⟨hb,hh⟩:=phys_mem.mp hF x (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h))
 refine⟨hb,?_⟩
 rw[MvPolynomial.coeff_C_mul]
 have:=Polynomial.natDegree_mul_le (p:=D) (q:=F.coeff x)
 omega
theorem scale_palette(D:Polynomial k)(hP:P∈physically k l a w d n)
  (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈physically k l a w d m:=by
 obtain⟨h₁,h₂⟩:=mem_palette.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans h₁,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact scale_column _ (h₂ i) hd
def ceiling(H:Form k)(l a w d n:ℕ):Submodule k (Labels k):=
 physically k l a w d n⊔(Ideal.span {LC H}).restrictScalars k
theorem in_ceiling:P∈ceiling H l a w d n↔
  ∃Q∈physically k l a w d n,LC H∣P-Q:=by
 rw[ceiling,Submodule.mem_sup]
 constructor
 · rintro ⟨Q,hQ,R,hR,rfl⟩
   exact⟨Q,hQ,by rw[add_sub_cancel_left Q R];exact Ideal.mem_span_singleton.mp hR⟩
 rintro ⟨Q,hQ,h⟩
 exact⟨Q,hQ,P-Q,Ideal.mem_span_singleton.mpr h,add_sub_cancel Q P⟩
theorem scale_ceiling(D:Polynomial k)(hP:P∈ceiling H l a w d n)
  (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈ceiling H l a w d m:=by
 obtain⟨Q,hQ,h⟩:=in_ceiling.mp hP
 refine in_ceiling.mpr ⟨_,scale_palette D hQ hd,?_⟩
 rw[←mul_sub (LC (cc D)) P Q]
 exact dvd_mul_of_dvd_right h _
theorem ceiling_mono(hn:n≤m):ceiling H l a w d n≤ceiling H l a w d m:=by
 intro P hP
 simpa only[map_one,one_mul] using scale_ceiling (m:=m) 1 hP (Or.inr (by simpa))
end Aster71.Banner
end
end
/- AsterBannerRetain71 -/
section
/-! The filtration at infinity using one cleared denominator, valid for every order even above the physical ceiling. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{A B:Polynomial k}
def retain(H:Form k)(l a w d n r:ℕ):Submodule k (Labels k) where
 carrier:={P | ∃A:Polynomial k,A≠0∧LC (cc A)*P∈ceiling H l a w d (A.natDegree+n-r)}
 zero_mem':=⟨1,one_ne_zero,by rw[mul_zero];exact zero_mem _⟩
 add_mem':=by
  rintro P Q ⟨A,hA,hP⟩ ⟨B,hB,hQ⟩
  refine⟨A*B,mul_ne_zero hA hB,?_⟩
  rw[Polynomial.natDegree_mul hA hB,map_mul,map_mul,mul_add,
   mul_comm (LC (cc A)) (LC (cc B)),mul_assoc,mul_comm (LC (cc B)) (LC (cc A)),mul_assoc]
  exact Submodule.add_mem _ (scale_ceiling B hP (by omega)) (scale_ceiling A hQ (by omega))
 smul_mem':=by
  rintro c P ⟨A,hA,hP⟩
  refine⟨A,hA,?_⟩
  rw[mul_smul_comm c (LC (cc A)) P]
  exact Submodule.smul_mem _ _ hP
theorem retain_begin:physically k l a w d n≤retain H l a w d n 0:=by
 intro P hP
 refine⟨1,one_ne_zero,?_⟩
 rw[map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add,Nat.sub_zero]
 exact in_ceiling.mpr ⟨P,hP,by rw[sub_self P];exact dvd_zero _⟩
theorem retain_mono(hs:s≤r):retain H l a w d n r≤retain H l a w d n s:=by
 rintro P ⟨A,hA,hP⟩
 exact⟨A,hA,ceiling_mono (by omega) hP⟩
theorem retain_multiple(hp:LC H∣P):P∈retain H l a w d n r:=by
 refine⟨1,one_ne_zero,?_⟩
 rw[map_one,map_one,one_mul]
 exact in_ceiling.mpr ⟨0,zero_mem _,by rw[sub_zero P];exact hp⟩
theorem retain_scale(hP:P∈retain H l a w d n r)(he:B.natDegree+n+s≤ m+r):
  LC (cc B)*P∈retain H l a w d m s:=by
 obtain⟨A,hA,h⟩:=hP
 refine⟨A,hA,?_⟩
 rw[mul_left_comm (LC (cc A)) (LC (cc B))]
 exact scale_ceiling B h (by omega)
theorem retain_cancel(hB:B≠0)
  (hp:LC (cc B)*P∈retain H l a w d (n+B.natDegree) r):
  P∈retain H l a w d n r:=by
 obtain⟨A,hA,h⟩:=hp
 refine⟨A*B,mul_ne_zero hA hB,?_⟩
 rw[map_mul,map_mul,mul_assoc,Polynomial.natDegree_mul hA hB,
  show A.natDegree+B.natDegree+n=A.natDegree+(n+B.natDegree) by omega]
 exact h
end Aster71.Banner
end
end
/- AsterBannerLower71 -/
section
/-! The top physical coefficient of a polynomial scalar after a common degree shift. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{A:Polynomial k}
def lower(m:ℕ)(A:Polynomial k):=
 Polynomial.C (A.coeff m)*Polynomial.X^m-A
theorem lower_degree(ha:A.natDegree≤m)(hz:lower m A≠0):
  (lower m A).natDegree<m:=by
 have hb:(lower m A).natDegree≤ m:=by
  refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ha)
  exact(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow (R:=k) m).le
 refine lt_of_le_of_ne hb fun he=> ?_
 have hc:(lower m A).coeff m=0:=by
  rw[lower,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,
   mul_one,sub_self]
 apply Polynomial.leadingCoeff_ne_zero.mpr hz
 rw[←Polynomial.coeff_natDegree,he,hc]
theorem label_smul(β:k)(P:Labels k):
  β•P=LC (cc (Polynomial.C β))*P:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,Polynomial.coeff_C_mul,inner_smul]
theorem lower_eq(A:Polynomial k)(m:ℕ)(P:Labels k):
  LC (cc (Polynomial.X^m))*(A.coeff m•P) =
   LC (cc (lower m A))*P+LC (cc A)*P:=by
 rw[label_smul,←mul_assoc,←add_mul,←map_add,←map_add,lower,sub_add_cancel,
  mul_comm (Polynomial.C _),map_mul,map_mul]
theorem retain_lower(ha:A.natDegree≤m)(hp:P∈retain H l a w d n r):
  LC (cc (lower m A))*P∈retain H l a w d (n+m) (r+1):=by
 by_cases hz:lower m A=0
 · rw[hz,map_zero,map_zero,zero_mul]
   exact zero_mem _
 have:=lower_degree ha hz
 exact retain_scale hp (by omega)
end Aster71.Banner
end
end
/- AsterBannerIndependent71 -/
section
/-! A relation over the fraction field would lower at least one physical leading coefficient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type} [Fintype ι]{p₀:ι→ Labels k}
theorem lower_combination(hP:∀i,p₀ i∈retain H l a w d n r)(A:ι→ Polynomial k)
  (hm:∀i,(A i).natDegree≤m)(hh:LC H∣ ∑i,LC (cc (A i))*p₀ i):
  ∑i,(A i).coeff m•p₀ i∈retain H l a w d n (r+1):=by
 apply retain_cancel (pow_ne_zero m (Polynomial.X_ne_zero (R:=k)))
 rw[Polynomial.natDegree_X_pow,mul_sum]
 simp_rw [lower_eq]
 rw[sum_add_distrib]
 exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _=>retain_lower (hm i) (hP i))
  (retain_multiple hh)
theorem retain_relation(hP:∀i,p₀ i∈retain H l a w d n r)
  (hi:∀c:ι→k,∑i,c i•p₀ i∈retain H l a w d n (r+1)→ ∀i,c i=0)
  (A:ι→ Polynomial k)(hh:LC H∣ ∑i,LC (cc (A i))*p₀ i)(i:ι):A i=0:=by
 by_contra he
 let S:=Finset.univ.filter (fun j=>A j≠0)
 obtain⟨j,hj,hmax⟩:=exists_max_image S (fun j=>(A j).natDegree)
  ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
 have hle (i:ι):(A i).natDegree≤(A j).natDegree:=by
  by_cases h:A i=0
  · rw[h,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
 apply Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj).2
 rw[←Polynomial.coeff_natDegree]
 exact hi (fun i=>(A i).coeff (A j).natDegree) (lower_combination hP A hle hh) j
variable{M:Type} [AddCommGroup M][Module E M]{z:ι→M}
theorem retain_independent(hP:∀i,p₀ i∈retain H l a w d n r)
  (hi:∀c:ι→k,∑i,c i•p₀ i∈retain H l a w d n (r+1)→ ∀i,c i=0)
  (hZ:∀A:ι→ Polynomial k,∑i,ν (A i)•z i=0→ LC H∣ ∑i,LC (cc (A i))*p₀ i):
  LinearIndependent E z:=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,A,hA⟩:=clear_scalar (E:=k) c
 have hh: ∑i,ν (A i)•z i=0:=by
  simp_rw [hA,mul_smul,←Finset.smul_sum,hc,smul_zero]
 have he:=retain_relation hP hi A (hZ A hh) i
 exact(mul_eq_zero.mp ((hA i).symm.trans (by rw[he,map_zero]))).resolve_left hq
end Aster71.Banner
end
end
/- AsterBannerGap71 -/
section
/-! Independent representatives for a single layer of an arbitrary pair of subspaces. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
theorem gap(V W:Submodule k M)(hv:Module.Finite k V):
  ∃t:ℕ,finrank k V=t+finrank k (V⊓W:Submodule k M)∧ ∃z:Fin t→M,
   (∀i,z i∈V)∧(∀c:Fin t→k,∑i,c i•z i∈W→ ∀i,c i=0):=by
 let S:=V.map W.mkQ
 let B:=Module.finBasis k S
 have hm (i:Fin (finrank k S)):∃x∈V,W.mkQ x=(B i).val:=(B i).property
 choose z hz he using hm
 refine⟨finrank k S,(image_kernel V W).symm,z,hz,?_⟩
 have hi:LinearIndependent k (fun i=>W.mkQ (z i)):=by
  simp_rw [he]
  exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
 intro c hc
 have hh:W.mkQ (∑i,c i•z i)=0:=by
  rw[←LinearMap.mem_ker,Submodule.ker_mkQ]
  exact hc
 simp_rw [map_sum,map_smul] at hh
 exact Fintype.linearIndependent_iff.mp hi c hh
end Aster71.Banner
end
end
/- AsterBannerLayer71 -/
section
/-! Comparison of one quotient-height step with rational-function dimension. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
def faithful(H:Form k)(E:Type)[Field E][Algebra (Polynomial k) E]
  {M:Type} [AddCommGroup M][Module E M](z:Labels k→M):=
 ∀(t:ℕ) (p:Fin t→ Labels k) (A:Fin t→ Polynomial k),
  ∑i,algebraMap (Polynomial k) E (A i)•z (p i)=0 →
   LC H∣ ∑i,LC (cc (A i))*p i
def layer(V:Submodule k (Labels k))(H:Form k)(l a w d n r:ℕ):=
 V⊓retain H l a w d n r
instance layer_finite [Module.Finite k V]:Module.Finite k (layer V H l a w d n r):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k)
  (inf_le_left:layer V H l a w d n r≤V)
theorem layer_start(hv:V≤physically k l a w d n):layer V H l a w d n 0=V:=
 inf_eq_left.mpr (hv.trans retain_begin)
theorem layer_gap[Module.Finite k V](hz:faithful H E z)(l a w d n r:ℕ):
  ∃t:ℕ,finrank k (layer V H l a w d n r)=t+finrank k (layer V H l a w d n (r+1)) ∧
   ∃p:Fin t→ Labels k,(∀i,p i∈layer V H l a w d n r) ∧
    LinearIndependent E (fun i=>z (p i)):=by
 obtain⟨t,ht,p,hp,hi⟩:=gap (M:=Labels k) (k:=k) (layer V H l a w d n r)
  (retain H l a w d n (r+1)) layer_finite
 refine⟨t,?_,p,hp,retain_independent (p₀:=p) (fun i=>(hp i).2) hi (hz t p)⟩
 unfold layer at ht ⊢
 rw[inf_assoc,inf_eq_right.mpr (retain_mono (Nat.le_succ r))] at ht
 exact ht
theorem layer_stop(hv:V≤physically k l a w d n)
  (hh:∀P∈layer V H l a w d n r,LC H∣P):
  finrank k (layer V H l a w d n r)≤(l+1)*columns (a-H.totalDegree)
   (w-Raw.index H) (w-Raw.index H) d (n-Raw.altitude d H):=by
 have he:layer V H l a w d n r≤palette l (multiple H a w d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physical (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dim ..)
end Aster71.Banner
end
end
/- AsterBannerBill71 -/
section
/-! Summing rational ranks independently of any height denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
def layerLimit(E:Type)[Field E]{M:Type} [AddCommGroup M][Module E M]
  (z:Labels k→M)(V:Submodule k (Labels k))(c:ℕ):=
 ∀t:ℕ,∀p:Fin t→ Labels k,(∀i,p i∈V)→ LinearIndependent E (fun i=>z (p i))→t≤c
theorem layer_bill[Module.Finite k V](hz:faithful H E z)
  (hh:∀r< m,layerLimit E z (layer V H l a w d n r) (bill r)):
  finrank k (layer V H l a w d n 0)≤(∑r∈range m,bill r)+finrank k (layer V H l a w d n m):=by
 induction m with
 | zero=>rw[sum_range_zero,zero_add]
 | succ m ih=>
  obtain⟨t,ht,p,hp,hi⟩:=layer_gap (V:=V) hz l a w d n m
  have h₁:=hh m (Nat.lt_succ_self m) t p hp hi
  have h₂:=ih (fun r hr=>hh r (Nat.lt_succ_of_lt hr))
  rw[sum_range_succ]
  omega
theorem layer_due[Module.Finite k V](hz:faithful H E z)
  (hv:V≤physically k l a w d n)
  (hh:∀r< m,layerLimit E z (layer V H l a w d n r) (bill r))
  (he:∀P∈layer V H l a w d n m,LC H∣P)(hg: ∑r∈range m,bill r≤(l+1)*c):
  finrank k V≤(l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H):=by
 have hb:=layer_bill hz hh
 rw[layer_start hv] at hb
 exact hb.trans (Nat.add_le_add hg (layer_stop hv he))
end Aster71.Banner
end
end
/- AsterBannerSlices71 -/
section
/-! A second filtration by the last two jet variables. Thresholds may be nonmonotone. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {U V W:Submodule E M}{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
theorem slice_cost(h:V≤W)(U:Submodule E M)(hw:Module.Finite E W)
  (hg:finrank E W=finrank E V+n):
  finrank E (U⊓W:Submodule E M)≤finrank E (U⊓V:Submodule E M)+n:=by
 have h₁:Module.Finite E (U⊓W:Submodule E M):=
  Submodule.finiteDimensional_of_le (inf_le_right:U⊓W≤W)
 have h₂:Module.Finite E V:=Submodule.finiteDimensional_of_le h
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (U⊓W) V
 rw[inf_assoc,inf_eq_right.mpr h] at hh
 have hh':=Submodule.finrank_mono (sup_le (inf_le_right:U⊓W≤W) h)
 omega
theorem slice_bound(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
  (hr:∀t≤w,bdr t≤r→Disjoint U (cap (t+1))):
  finrank E (U⊓cap (w+1):Submodule E M) ≤
   ∑t∈range (w+1),if r<bdr t then μ t else 0:=by
 have hh (n:ℕ) (hn:n≤w+1):
   finrank E (U⊓cap n:Submodule E M)≤ ∑t∈range n,if r<bdr t then μ t else 0:=by
  induction n with
  | zero=>rw[h₀,inf_bot_eq,finrank_bot,sum_range_zero]
  | succ n ih=>
   rw[sum_range_succ]
   split
   · exact(slice_cost (hc (Nat.le_succ n)) U (hf _) (hm n (by omega))).trans
      (Nat.add_le_add_right (ih (by omega)) _)
   rw[disjoint_iff.mp (hr n (by omega) (by omega)),finrank_bot]
   exact Nat.zero_le _
 exact hh _ le_rfl
def due(w:ℕ)(μ bdr:ℕ→ℕ)(r:ℕ):=
 ∑t∈range (w+1),if r<bdr t then μ t else 0
theorem due_total(w m:ℕ)(μ bdr:ℕ→ℕ):
  ∑r∈range m,due w μ bdr r≤ ∑t∈range (w+1),μ t*bdr t:=by
 unfold due
 rw[sum_comm]
 refine sum_le_sum fun t _=> ?_
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm]
 apply Nat.mul_le_mul_left
 apply le_trans _ (card_range (bdr t)).le
 exact card_le_card fun r hr=>mem_range.mpr (mem_filter.mp hr).2
end Aster71.Banner
end
end
/- AsterBannerFleet71 -/
section
/-! At each height, pass to the full rational span of the admissible labels. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
def fleet(E:Type)[Field E]{M:Type} [AddCommGroup M][Module E M]
  (z:Labels k→M)(V:Submodule k (Labels k)):=Submodule.span E (z '' (V:Set (Labels k)))
theorem enters(hP:P∈V):z P∈fleet E z V:=Submodule.subset_span ⟨P,hP,rfl⟩
theorem slower(hs:s≤r):fleet E z (layer V H l a w d n r)≤fleet E z (layer V H l a w d n s):=
 Submodule.span_mono (Set.image_mono fun _ h=>⟨h.1,retain_mono hs h.2⟩)
theorem fleet_le(hc:∀P∈V,z P∈cap (w+1))(H:Form k)(l a d n r:ℕ):
  fleet E z (layer V H l a w d n r)≤cap (w+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨P,hP,rfl⟩
 exact hc P hP.1
theorem zero_factor(hz:faithful H E z)(he:z P=0):LC H∣P:=by
 have hx:=hz 1 (fun _=>P) (fun _=>1) (by simp[he])
 simpa using hx
theorem fleet_limit(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
  (hv:∀P∈V,z P∈cap (w+1))
  (hr:∀t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)))(r:ℕ):
  layerLimit E z (layer V H l a w d n r) (due w μ bdr r):=by
 intro t p hp hi
 let U:=fleet E z (layer V H l a w d n r)
 have he:=fleet_le hv H l a d n r
 have hU:Module.Finite E U:=by
  have:=hf (w+1)
  exact Submodule.finiteDimensional_of_le he
 have hx:Submodule.span E (Set.range fun i=>z (p i))≤U:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact enters (hp i)
 have ht:=Submodule.finrank_mono hx
 rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
 have hb:=slice_bound (U:=U) (bdr:=bdr) (r:=r) h₀ hc hf hm
  (fun i hi hs=>(hr i hi).mono_left (slower hs))
 rw[inf_eq_left.mpr he] at hb
 exact ht.trans hb
end Aster71.Banner
end
end
/- AsterBannerSieve71 -/
section
/-! One last-two index must contain a nonzero class with the prescribed physical multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
theorem sieve[Module.Finite k V](hz:faithful H E z)(hv:V≤physically k l a w d n)
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
  (hV:∀P∈V,z P∈cap (w+1))
  (hg: ∑t∈range (w+1),μ t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E z (layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*μ t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 exact hp.not_ge (layer_due hz hv (fun r _=>fleet_limit h₀ hc hf hm hV hr r) hs hh)
end Aster71.Banner
end
end
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def scale(i:Coord):=if 2≤ i.val then i.val else 0
def tail(x:Shape):=Finsupp.weight scale x
theorem tail_eq(x:Shape):tail x=2*x 2+3*x 3:=by
 rw[tail,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem width_bound(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine cap_equiv.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=highest Fin.val F _ hx
 change tail x≤_
 rw[tail_eq]
 rw[ord_eq] at hh
 omega
def strip(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tail x<r)
def tailBox(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(strip a w r):Set Shape)
theorem strip_mem:x∈strip a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[strip,mem_filter,entry,ord_eq]
 omega
theorem tail_mem:F∈tailBox E a w r↔ ∀x∈F.support,x∈strip a w r:=
 mem_restrictSupport_iff E
theorem tail_mono(a w:ℕ):Monotone (tailBox E a w):=by
 intro r s hrs F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem tail_iff(hn:F≠0):F∈tailBox E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[tail_mem]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(strip_mem.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scale F _ hx).trans_lt hr⟩
instance tail_finite_space:Module.Finite E (tailBox E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_size(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBox E a w r)=(strip a w r).card:=by
 rw[tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.Banner
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def principal(φ:MvPolynomial Coord E →ₐ[E] L)(H:MvPolynomial Coord E):=
 ∀F,φ F=0↔H∣F
def residualTail(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBox E (a-H.totalDegree) (w-idx H) (r-width H)
def tailView(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBox E a w r).map φ.toLinearMap
instance view_finite:Module.Finite E (tailView φ a w r):=by
 unfold tailView
 infer_instance
theorem tail_product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBox E a w r↔F∈residualTail H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
  idx,width,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx width at *
 omega
theorem tail_kernel(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBox E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTail H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBox E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_product hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sum(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (strip a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
  residualTail,tail_size,tail_size] at hg
 exact hg
end Aster71.Banner
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Above degree t, keep only terms with at most q factors in the last three coordinates. -/
def supportSet(a w t q:ℕ):=(entries a w w).filter fun x=>
 x.degree≤t∨x 1+x 2+x 3≤q
def skipped(a w t q:ℕ):=entries a w w \ supportSet a w t q
theorem skipped_iff:x∈skipped a w t q↔
  x.degree≤a∧ord x≤w∧t<x.degree∧q<x 1+x 2+x 3:=by
 simp only[skipped,mem_sdiff,supportSet,mem_filter,entry,ord_eq]
 omega
/-- Compress the unused index into the third coordinate, keeping the remainder separately.
The weight of the new vector is strictly below the drop in the cap. -/
def pack(w:ℕ)(x:Shape):ℕ×Shape:=
 let s:=w-ord x
 (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))
theorem pack_degree(hx:x∈skipped a w t q)(hw:w≤t):
  (pack w x).2.degree=x.degree:=by
 obtain⟨_,_,ht,_⟩:=skipped_iff.mp hx
 have hs:x 2+x 3+(w-ord x)/3≤x.degree:=by rw[deg_eq,ord_eq] at *;omega
 rw[deg_eq]
 change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
 omega
theorem pack_injective(hw:w≤t):
  Set.InjOn (pack w) ↑(skipped a w t q):=by
 intro x hx y hy he
 have hd:x.degree=y.degree:=(pack_degree hx hw).symm.trans
  ((congrArg (fun p:ℕ×Shape=>p.2.degree) he).trans (pack_degree hy hw))
 have h₀:(w-ord x)%3=(w-ord y)%3:=congrArg Prod.fst he
 have h₁:x 2=y 2:=congrArg (fun p:ℕ×Shape=>p.2 1) he
 have h₂:x 3=y 3:=congrArg (fun p:ℕ×Shape=>p.2 2) he
 have h₃:(w-ord x)/3=(w-ord y)/3:=congrArg (fun p:ℕ×Shape=>p.2 3) he
 have h₄:=(skipped_iff.mp hx).2.1
 have h₅:=(skipped_iff.mp hy).2.1
 simp only[deg_eq,ord_eq] at h₀ h₃ h₄ h₅ hd
 ext j
 fin_cases j
 · change x 0=y 0
   omega
 · change x 1=y 1
   omega
 · exact h₁
 · exact h₂
theorem pack_subset(hw:w≤t)(hv:q+v+1=w):
  (skipped a w t q).image (pack w)⊆range 3 ×ˢ (entries a v v \ entries t v v):=by
 intro z hz
 obtain⟨x,hx,rfl⟩:=mem_image.mp hz
 rw[mem_product,mem_range,mem_sdiff,entry,entry,pack_degree hx hw,ord_eq]
 obtain⟨ha,ho,ht,hq⟩:=skipped_iff.mp hx
 change (w-ord x)%3<3∧(x.degree≤a∧x 2+2*x 3+3*((w-ord x)/3)≤v ∧
  (w-ord x)/3≤v)∧ ¬(x.degree≤t∧_)
 rw[ord_eq] at *
 omega
theorem lost_bound(hw:w≤t)(ht:t≤a)(hv:q+v+1=w)(d n:ℕ):
  (∑x∈skipped a w t q,(n-d*x.degree))+3*columns t v v d n ≤
   3*columns a v v d n:=by
 let fee:ℕ×Shape→ℕ:=fun z=>n-d*z.2.degree
 have h:=sum_le_sum_of_subset_of_nonneg (f:=fee)
  (pack_subset (a:=a) hw hv) (fun _ _ _=>Nat.zero_le _)
 rw[sum_image (pack_injective hw),sum_product] at h
 have he:(∑x∈skipped a w t q,fee (pack w x)) =
   ∑x∈skipped a w t q,(n-d*x.degree):=
  sum_congr rfl fun x hx=>by simp only[fee,pack_degree hx hw]
 rw[he] at h
 simp only[fee,sum_const,card_range,smul_eq_mul] at h
 refine(Nat.add_le_add_right h _).trans_eq ?_
 have hi:entries t v v⊆entries a v v:=fun x hx=>
  entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
 rw[columns,columns,←Nat.mul_add,sum_sdiff hi]
end Aster71.Contact.UpperCut
end
end
section
-- MidSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum(h:r≤4*n):
  (r:ℤ)^2≤8 * ∑s∈range n,((r-4*s:ℕ):ℤ) ∧
  8 * ∑s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
 induction n generalizing r with
 | zero=>
  have:r=0:=by omega
  simp[this]
 | succ n ih=>
  rw[sum_range_succ']
  have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
  simp only[hp,mul_zero,tsub_zero]
  obtain⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
  by_cases hr:4≤r
  · rw[Nat.cast_sub hr] at h₁ h₂
    push_cast at h₁ h₂
    constructor<;>linarith
  have hz:r-4=0:=by omega
  simp only[hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
  interval_cases r<;>norm_num
def release(r j s:ℕ):=r-j-4*s
def reserve(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem reserve_sum(hy:y≤23600)(hj:j<y):
  (∑s∈range (30000-j),(reserve y r j s:ℤ)) =
   ∑s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[reserve,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower(hy:y≤23600)(hr:26030≤r)(hr':r≤44000)(hj:j<y):
  income y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (30000-j),
   ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
 obtain⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
 obtain⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
 unfold income release
 have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
 have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
 have h₃:=mul_le_mul_of_nonneg_left h₁ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₄:=mul_le_mul_of_nonneg_left h₂ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
 have h₆:=mul_le_mul_of_nonneg_right hv
  (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
   have:(0:ℤ)≤(r:ℤ)-y:=by omega
   positivity)
 rw[Nat.cast_sub (show j≤r by omega)] at h₃
 rw[Nat.cast_sub (show y≤r by omega)] at h₄
 linarith only[h₃,h₄,h₅,h₆]
/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,income y r j)=prefixIncome y r l:=by
 induction l with
 | zero=>simp[prefixIncome]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold prefixIncome income
  ring
def allIncome(y r n:ℤ):ℤ:=
 let f:=fun i=>prefixIncome y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem total_sum(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,income y ((r+i:ℕ):ℤ) j)=allIncome y r n:=by
 induction n with
 | zero=>simp[allIncome]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold allIncome prefixIncome
  push_cast
  ring
def notch(i:ℕ):=
 if i<1902 then 23528 else
 if i<3920 then 21537 else
 if i<6082 then 19413 else
 if i<8433 then 17119 else
 if i<11047 then 14593 else
 if i<14065 then 11721 else 8226
theorem notch_hi(i:ℕ):notch i≤23600:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((26030+i:ℕ):ℤ) j
theorem add_band(a n y:ℕ)(ok:∀i<n,notch (a+i)=y):
  72*(∑i∈range (a+n),gainRow i) =
   72*(∑i∈range a,gainRow i)+allIncome y (26030+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←total_sum]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[gainRow,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem credit:16*29405339901726933349≤ ∑i∈range 17857,gainRow i:=by
 have step0:=add_band 0 1902 23528 (by intro i h;unfold notch;split_ifs<;>omega)
 have step1:=add_band 1902 2018 21537 (by intro i h;unfold notch;split_ifs<;>omega)
 have step2:=add_band 3920 2162 19413 (by intro i h;unfold notch;split_ifs<;>omega)
 have step3:=add_band 6082 2351 17119 (by intro i h;unfold notch;split_ifs<;>omega)
 have step4:=add_band 8433 2614 14593 (by intro i h;unfold notch;split_ifs<;>omega)
 have step5:=add_band 11047 3018 11721 (by intro i h;unfold notch;split_ifs<;>omega)
 have step6:=add_band 14065 3792 8226 (by intro i h;unfold notch;split_ifs<;>omega)
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 rw[show 17857=14065+3792 by decide,step6,
   show 14065=11047+3018 by decide,step5,
   show 11047=8433+2614 by decide,step4,
   show 8433=6082+2351 by decide,step3,
   show 6082=3920+2162 by decide,step2,
   show 3920=1902+2018 by decide,step1,
   show 1902=0+1902 by decide,step0]
 rw[sum_range_zero]
 decide+kernel
theorem total_bound:
  (29405339901726933349:ℤ) ≤
   ∑i∈range 17857, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 17857) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=26030+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.MidCut
end
end
section
-- MidCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section MidCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox:=entries 144500 63000 63000
def headroom(n g:ℕ):=n≤126643∨g≤63000-notch (144500-n)
@[irreducible] def kept:=allBox.filter fun x=>headroom x.degree (x 1+x 2+x 3)
def old(x:Shape):=loss 63000 63000 107530 x
def newFee(x:Shape):=
 if x.degree≤126643 then old x else
 max (old x) (107530-(x 0+3*(63000-notch (144500-x.degree)-(x 1+x 2+x 3))))
def paid(x:Shape):=if x∈kept then newFee x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(paid x:ℤ)
theorem full_cost(x:Shape):107530-(x 0+3*(63000-ord x))≤old x:=by
 rw[ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def gridSet:Finset Tag:=
 (range 17857).sigma fun i=>(range (notch i)).sigma fun j=>
  range (j/2+1) ×ˢ range (30000-j)
def point(i j d s:ℕ):Shape:=
 vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint(x:Shape):Tag:=
 ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem box_iff:⟨i,j,d,s⟩∈gridSet↔
  i<17857∧j<(notch i)∧d<j/2+1∧s<(30000-j):=by
 unfold gridSet
 simp only[mem_sigma,mem_product,mem_range]
theorem point_props(hi:i<17857)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (point i j d s).degree=144500-i∧ord (point i j d s)=63000-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
 have hn:=notch_hi i
 rw[deg_eq,ord_eq]
 change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
  63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
  63000-s-2*j+d+(j-2*d)+d=63000-s-j
 omega
theorem grid_inverse{z:Tag}(hz:z∈gridSet):fromPoint (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 change fromPoint (point i j d s)=_
 have hn:=notch_hi i
 rw[fromPoint,ha,hw]
 change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
 rw[show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
  show 63000-(63000-s)=s by omega]
theorem mapped:gridSet.image toPoint⊆allBox:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 rw[allBox]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=notch_hi i
 change d≤63000
 omega
theorem covered(hx:x∈allBox)(ht:126643<x.degree)
  (hj:x 2+2*x 3<notch (144500-x.degree))(hs:63000-ord x<30000-(x 2+2*x 3)):
  x∈gridSet.image toPoint:=by
 have hn:=notch_hi (144500-x.degree)
 rw[allBox] at hx
 obtain⟨ha,hw,_⟩:=entry.mp hx
 refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
 simp only[fromPoint,toPoint,point]
 rw[deg_eq,ord_eq]
 rw[deg_eq] at ht ha
 rw[ord_eq] at hs hw
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext j
  fin_cases j<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem off_grid(hx:x∈allBox)(hz:x∉gridSet.image toPoint):
  0≤diff x:=by
 have ho:=full_cost x
 have hw:=(entry.mp (show x∈entries 144500 63000 63000 by rwa[allBox] at hx)).2.1
 rw[diff,paid]
 split
 · rename_i hk
   rw[kept] at hk
   obtain⟨_,hg⟩:=mem_filter.mp hk
   rw[newFee]
   split
   · omega
   rename_i ht
   have h:=fun h₁ h₂=>hz (covered hx (by omega) h₁ h₂)
   have hn:=notch_hi (144500-x.degree)
   unfold headroom at hg
   have he:=deg_eq x
   simp only[ord_eq] at h ho hw
   by_cases hj:x 2+2*x 3<notch (144500-x.degree)
   · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem on_grid(hi:i<17857)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=point_props hi hj hd hs
 have ho:=full_cost (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=81500-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈allBox:=mapped
  (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=notch_hi i
 have hi₀:144500-(144500-i)=i:=by omega
 have hk:point i j d s∈kept↔(notch i)≤ s+j:=by
  rw[kept,mem_filter,headroom,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬144500-i≤126643)]
 by_cases h:(notch i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem cost_drop:
  (29405339901726933349:ℤ)≤ ∑x∈allBox,diff x:=by
 have hh:Set.InjOn toPoint ↑gridSet:=fun x hx y hy h=>
  (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  mapped (fun _ hx hn=>off_grid hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 17857, ∑j∈range (notch i), ∑d∈range (j/2+1), ∑s∈range (30000-j),diff (point i j d s))≤ ∑z∈gridSet,diff (toPoint z) from ?_)
 swap
 · unfold gridSet
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine total_bound.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop:
  29405339901726933349 + ∑x∈kept,newFee x≤cost 144500 63000 63000 107530:=by
 have h:=cost_drop
 have hp: ∑x∈allBox,paid x= ∑x∈kept,newFee x:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=paid) (fun x _ hx=>by rw[paid,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,ite_eq_left hx]
 rw[show cost 144500 63000 63000 107530= ∑x∈allBox,old x from by rw[allBox];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end Aster71.Contact.MidCut
end
end MidCost
section MidBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 126643 then 0 else n-(63000-notch (144500-n))
def tiles:=kept
theorem tile:x∈tiles↔x.degree≤144500∧ord x≤63000 ∧
  x 3≤63000∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,allBox,mem_filter,entry,headroom]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem keys_card(m:ℕ):(keys m).card=bill m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α m)≤bill m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold headroom at htop
  split<;>omega
 let J:=unitJet α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤63000→d≤63000 →
   h<Tickets.fee 63000 63000 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤126643∨i=q-(63000-notch (144500-q)):=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       omega
      have hq:q≤144500:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤144500 by omega,hw,hd,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤144500) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
    (show 144500-(a+b+c+d)≤144500-(i+b+c+d) by omega)) 63000)))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 seriesSpace k tiles (fun x=>n-d*x.degree)
def heightSum(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance collect_finite:Module.Finite k (collect k d n):=space_finite
theorem collect_physical:collect k d n≤physical k 144500 63000 63000 d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 rw[tiles,kept,allBox] at ha
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(m d n:ℕ):
  (collect k d n).map (channel α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem estimate[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 144500 63000 63000 d n):=by
 rw[show heightSum d n=finrank k (collect k d n) from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=vault pin msg m 144500 63000 63000 d n) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>mem_vault.mpr
   ⟨collect_physical hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift(hx:x∈tiles):charge 107530 x≤newFee x:=by
 have h:=tile.mp hx
 unfold headroom at h
 rw[charge,newFee,old,loss]
 simp only[Tickets.fee,Tickets.saved,Tickets.gain,offset]
 rw[deg_eq] at h ⊢
 split
 · simp
 omega
theorem saving:bill 107530+29405339901726933349≤cost 144500 63000 63000 107530:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>fee_lift hx)) _) ?_
 exact charge_drop
theorem corner_bound[Fintype ι](pin msg:ι→k)(d n:ℕ):
  columns 144500 63000 63000 d n+3*columns 142598 23527 23527 d n +
   3*columns 140580 21536 21536 d n +
   3*columns 138418 19412 19412 d n +
   3*columns 136067 17118 17118 d n +
   3*columns 133453 14592 14592 d n +
   3*columns 130435 11720 11720 d n +
   3*columns 126643 8225 8225 d n +
   Fintype.card ι*29405339901726933349 ≤
  3*columns 144500 23527 23527 d n +
   3*columns 142598 21536 21536 d n +
   3*columns 140580 19412 19412 d n +
   3*columns 138418 17118 17118 d n +
   3*columns 136067 14592 14592 d n +
   3*columns 133453 11720 11720 d n +
   3*columns 130435 8225 8225 d n +
   Fintype.card ι*cost 144500 63000 63000 107530 +
   finrank k (vault pin msg 107530 144500 63000 63000 d n):=by
 have he:=estimate pin msg 107530 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) saving
 rw[Nat.mul_add] at hs
 have hl0:=lost_bound (by decide:63000≤142598) (by decide:142598≤144500)
  (by decide:39472+23527+1=63000) d n
 have hl1:=lost_bound (by decide:63000≤140580) (by decide:140580≤142598)
  (by decide:41463+21536+1=63000) d n
 have hl2:=lost_bound (by decide:63000≤138418) (by decide:138418≤140580)
  (by decide:43587+19412+1=63000) d n
 have hl3:=lost_bound (by decide:63000≤136067) (by decide:136067≤138418)
  (by decide:45881+17118+1=63000) d n
 have hl4:=lost_bound (by decide:63000≤133453) (by decide:133453≤136067)
  (by decide:48407+14592+1=63000) d n
 have hl5:=lost_bound (by decide:63000≤130435) (by decide:130435≤133453)
  (by decide:51279+11720+1=63000) d n
 have hl6:=lost_bound (by decide:63000≤126643) (by decide:126643≤130435)
  (by decide:54774+8225+1=63000) d n
 have hx:(∑x∈allBox \ kept,(n-d*x.degree)) +
   heightSum d n=columns 144500 63000 63000 d n:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset ..
  rw[heightSum,tiles,sum_sdiff hk,columns,allBox]
 have hu:allBox \ kept⊆skipped 144500 63000 142598 39472 ∪
   skipped 142598 63000 140580 41463 ∪
   skipped 140580 63000 138418 43587 ∪
   skipped 138418 63000 136067 45881 ∪
   skipped 136067 63000 133453 48407 ∪
   skipped 133453 63000 130435 51279 ∪
   skipped 130435 63000 126643 54774:=by
  intro x h
  rw[kept,mem_sdiff,mem_filter] at h
  obtain⟨h,h'⟩:=h
  have hn:¬headroom x.degree (x 1+x 2+x 3):=fun g=>h' ⟨h,g⟩
  rw[allBox,entry] at h
  simp only[mem_union,skipped_iff]
  unfold headroom notch at hn
  split_ifs at hn<;>omega
 have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=>n-d*x.degree)
  hu (fun _ _ _=>Nat.zero_le _)
 have sum_union_le (A B:Finset Shape) (f:Shape→ℕ):
   ∑x∈A ∪ B,f x≤ ∑x∈A,f x + ∑x∈B,f x:=by
  rw[←Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
  exact Nat.le_add_right ..
 have hm1:=sum_union_le (skipped 144500 63000 142598 39472)
  (skipped 142598 63000 140580 41463) (fun x=>n-d*x.degree)
 have hm2:=sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463)
  (skipped 140580 63000 138418 43587) (fun x=>n-d*x.degree)
 have hm3:=sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587)
  (skipped 138418 63000 136067 45881) (fun x=>n-d*x.degree)
 have hm4:=sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881)
  (skipped 136067 63000 133453 48407) (fun x=>n-d*x.degree)
 have hm5:=sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407)
  (skipped 133453 63000 130435 51279) (fun x=>n-d*x.degree)
 have hm6:=sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407 ∪ skipped 133453 63000 130435 51279)
  (skipped 130435 63000 126643 54774) (fun x=>n-d*x.degree)
 omega
end Aster71.Contact.MidCut
end
end MidBridge
end
