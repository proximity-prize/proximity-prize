import ProximityPrize.SubmissionLower.SurfaceSection
import ProximityPrize.SubmissionLower.Slateord7_20
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.Arc019
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Homogenize
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace
theorem costs{r:Rate}{l:ℕ}(hc:r.c+1≤117673)(hm:r.surface≤75281)
  (hprod:79000*r.surface+(r.c+1)*1380≤6080300000):
  ((r.c+1:ℚ)/l)*(50000/l)≤6104916887/(l:ℚ)^2 ∧
  (79327/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(1380/l)≤6104916887/(l:ℚ)^2 ∧
  6104916887/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6105034560/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117673:=by exact_mod_cast hc
 have hv:(r.surface:ℚ)≤75281:=by exact_mod_cast hm
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · exact_mod_cast (show 79327*r.surface+(r.c+1)*1380≤6104916887 by omega)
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
  (hmax:r.surface≤75281)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 50000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤209)(hw:w₀≤90)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6104916887/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117673:=by have:=hr.tight;omega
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
 have hheavy:Heavy B₀ G Y₀ j₀ s v₀ l (79327/(l:ℚ)) r.surface:=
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
  (hmax:r.surface≤75281)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤209)(hw':w₀≤90)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6105034560/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117673:=by have:=hr.tight;omega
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
 have hdir:6104916887/(l:ℚ)^2≤6105034560/(l:ℚ)^2:=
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
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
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
section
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
section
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
 margin:117673*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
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
section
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
section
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
    B.Scene H S y e (f/(l:ℚ)^2) (117673/(l:ℚ))):False:=by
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
section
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
section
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
section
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
section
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
def longSum:ℚ:=0x22226cccb4f871b3732768/46272
def shortSum:ℚ:=0xd91ff41ee387d467/46272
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
  B.Scene H T y (fun _=>1) (117673^2/(l:ℚ)^2) (117673/(l:ℚ)):=
 (hg.band h.toTypeCap h.active).unit g.rates Dp
  (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty
end Full
end Aster71.Layers
end
end
section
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
 (117673^2/720)*costM b u (originRate b u) a w
def discard(b u:ℕ):ℚ:=slice b u b u
theorem Gauge.convert(h:Gauge B b u l (originRate b u))(a w:ℕ):
  (117673^2/(l:ℚ)^2)*mixed B.a B.b b u a w=slice b u a w:=by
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
  (T.card:ℚ)≤568500000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).graph_count g.properties (g.jets_at h.inside)
  g.rates (h.unit g.toSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end Aster71.Layers
end
end
section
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
 Licensed 144500 63000 b u r t z n (117673^2) longSum
def tierFee(u:ℕ):ℕ:=
 if 15≤u∧u≤98 then max (Trace.price (vRate u)) 6102549800 else 7717500000
theorem tier_pos(u:ℕ):0<(tierFee u:ℚ):=by
 unfold tierFee
 split
 · unfold Trace.price Trace.buffer
   positivity
 norm_num
def Afford(b u r t z n:ℕ):=
 Plain b u r t z n ∨
  ((occupancy 7619 3284 b u r t z 7619:ℚ)<shortSum ∧
   Licensed 144500 63000 b u r t z n (if b≤229 then tierFee u else 7717500000) longSum)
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
 let cost:ℚ:=if b≤229 then tierFee u else 7717500000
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
def nfm9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nfn0(n i:ℕ):=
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
def nfn1(n i:ℕ):=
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
def nfn2(n i:ℕ):=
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
def nfn3(n i:ℕ):=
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
def nfn4(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfm9 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfn0 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfn1 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nfn2 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nfn3 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nfn4 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nB4B(n i:ℕ):nfm9 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nB4C(n i:ℕ):nfn0 n i=toneAt 5 n [[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4D(n i:ℕ):nfn1 n i=toneAt 5 n [[(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4E(n i:ℕ):nfn2 n i=toneAt 5 n [[(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4F(n i:ℕ):nfn3 n i=toneAt 5 n [[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4G(n i:ℕ):nfn4 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail3_eq(n m:ℕ):evalTail3 n m=applyChannels n m tailLane3:=by
 unfold evalTail3
 simp only[nB4B,nB4C,nB4D,nB4E,nB4F,nB4G]
 rfl
def nfn5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nfn6(n i:ℕ):=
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
def nfn7(n i:ℕ):=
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
def nfn8(n i:ℕ):=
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
def nfn9(n i:ℕ):=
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
def nfo0(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfn5 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfn6 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfn7 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nfn8 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nfn9 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nfo0 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nB4H(n i:ℕ):nfn5 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nB4I(n i:ℕ):nfn6 n i=toneAt 5 n [[(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4J(n i:ℕ):nfn7 n i=toneAt 5 n [[(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4K(n i:ℕ):nfn8 n i=toneAt 5 n [[(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4L(n i:ℕ):nfn9 n i=toneAt 5 n [[(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4M(n i:ℕ):nfo0 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail4_eq(n m:ℕ):evalTail4 n m=applyChannels n m tailLane4:=by
 unfold evalTail4
 simp only[nB4H,nB4I,nB4J,nB4K,nB4L,nB4M]
 rfl
def nfo1(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nfo2(n i:ℕ):=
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
def nfo3(n i:ℕ):=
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
def nfo4(n i:ℕ):=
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
def nfo5(n i:ℕ):=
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
def nfo6(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfo1 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfo2 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfo3 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nfo4 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nfo5 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nfo6 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nB4N(n i:ℕ):nfo1 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nB4O(n i:ℕ):nfo2 n i=toneAt 5 n [[(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4P(n i:ℕ):nfo3 n i=toneAt 5 n [[(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4Q(n i:ℕ):nfo4 n i=toneAt 5 n [[(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4R(n i:ℕ):nfo5 n i=toneAt 5 n [[(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4S(n i:ℕ):nfo6 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail5_eq(n m:ℕ):evalTail5 n m=applyChannels n m tailLane5:=by
 unfold evalTail5
 simp only[nB4N,nB4O,nB4P,nB4Q,nB4R,nB4S]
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
def tabTail0x0(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def tabTail0x1(n i:ℕ):=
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
def tabTail0x2(n i:ℕ):=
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
def tabTail0x3(n i:ℕ):=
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
def tabTail0x4(n i:ℕ):=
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
def tabTail0x5(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (tabTail0x0 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (tabTail0x1 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (tabTail0x2 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (tabTail0x3 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (tabTail0x4 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (tabTail0x5 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem tabTail0x0_eq(n i:ℕ):tabTail0x0 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem tabTail0x1_eq(n i:ℕ):tabTail0x1 n i=toneAt 5 n [[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)],[(0,338),(0,9023),(0,22203),(0,8173),(0,263)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem tabTail0x2_eq(n i:ℕ):tabTail0x2 n i=toneAt 5 n [[(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],[(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],[(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],[(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],[(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],[(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],[(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],[(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],[(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],[(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],[(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],[(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],[(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],[(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],[(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],[(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],[(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],[(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],[(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],[(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem tabTail0x3_eq(n i:ℕ):tabTail0x3 n i=toneAt 5 n [[(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],[(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],[(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],[(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],[(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],[(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],[(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],[(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],[(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],[(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],[(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],[(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],[(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],[(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],[(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],[(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],[(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],[(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],[(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],[(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem tabTail0x4_eq(n i:ℕ):tabTail0x4 n i=toneAt 5 n [[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],[(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem tabTail0x5_eq(n i:ℕ):tabTail0x5 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail0_eq(n m:ℕ):evalTail0 n m=applyChannels n m tailLane0:=by
 unfold evalTail0
 simp only[tabTail0x0_eq,tabTail0x1_eq,tabTail0x2_eq,tabTail0x3_eq,tabTail0x4_eq,tabTail0x5_eq]
 rfl
def nfl7(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nfl8(n i:ℕ):=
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
def nfl9(n i:ℕ):=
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
def nfm0(n i:ℕ):=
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
def nfm1(n i:ℕ):=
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
def nfm2(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfl7 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfl8 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfl9 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nfm0 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nfm1 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nfm2 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nB4p(n i:ℕ):nfl7 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nB4q(n i:ℕ):nfl8 n i=toneAt 5 n [[(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],[(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],[(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],[(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],[(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],[(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],[(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],[(0,78),(0,5213),(0,21193),(0,12663),(0,853)],[(0,149),(0,6604),(0,21894),(0,10804),(0,549)],[(0,263),(0,8173),(0,22203),(0,9023),(0,338)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4r(n i:ℕ):nfl9 n i=toneAt 5 n [[(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],[(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],[(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],[(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],[(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],[(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],[(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],[(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],[(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],[(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],[(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],[(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],[(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],[(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],[(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],[(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],[(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],[(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],[(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],[(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4s(n i:ℕ):nfm0 n i=toneAt 5 n [[(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],[(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],[(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],[(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],[(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],[(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],[(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],[(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],[(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],[(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],[(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],[(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],[(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],[(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],[(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],[(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],[(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],[(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],[(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],[(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4t(n i:ℕ):nfm1 n i=toneAt 5 n [[(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],[(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],[(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],[(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],[(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],[(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],[(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],[(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],[(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],[(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4u(n i:ℕ):nfm2 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],[(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail1_eq(n m:ℕ):evalTail1 n m=applyChannels n m tailLane1:=by
 unfold evalTail1
 simp only[nB4p,nB4q,nB4r,nB4s,nB4t,nB4u]
 rfl
def nfm3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*11+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))),0)
  | 1=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*24+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*80+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*24+0)))),0)
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*41+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*75+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*11+0)))),0)
  | 3=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*4+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*60+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*60+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*4+0)))),0)
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i
def nfm4(n i:ℕ):=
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
def nfm5(n i:ℕ):=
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
def nfm6(n i:ℕ):=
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
def nfm7(n i:ℕ):=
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
def nfm8(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfm3 ((m-0*n)/4) ((m-0*n)%4)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfm4 ((m-3*n)/10) ((m-3*n)%10)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfm5 ((m-4*n)/20) ((m-4*n)%20)) else quiet) (blend (if 8*n≤m then amplify (chooseFast 0 n) (nfm6 ((m-8*n)/20) ((m-8*n)%20)) else quiet) (blend (if 9*n≤m then amplify (chooseFast 0 n) (nfm7 ((m-9*n)/10) ((m-9*n)%10)) else quiet) (blend (if 12*n≤m then amplify (chooseFast 0 n) (nfm8 ((m-12*n)/4) ((m-12*n)%4)) else quiet) quiet))))))
theorem nB4v(n i:ℕ):nfm3 n i=toneAt 5 n [[(0,0),(11,0),(75,0),(41,0),(1,0)],[(0,0),(24,0),(80,0),(24,0)],[(1,0),(41,0),(75,0),(11,0)],[(4,0),(60,0),(60,0),(4,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem nB4w(n i:ℕ):nfm4 n i=toneAt 5 n [[(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],[(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],[(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],[(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],[(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],[(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],[(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],[(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],[(0,107),(0,5887),(0,21597),(0,11717),(0,692)],[(0,197),(0,7372),(0,22102),(0,9892),(0,437)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4x(n i:ℕ):nfm5 n i=toneAt 5 n [[(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],[(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],[(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],[(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],[(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],[(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],[(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],[(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],[(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],[(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],[(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],[(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],[(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],[(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],[(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],[(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],[(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],[(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],[(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],[(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4y(n i:ℕ):nfm6 n i=toneAt 5 n [[(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],[(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],[(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],[(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],[(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],[(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],[(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],[(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],[(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],[(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],[(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],[(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],[(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],[(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],[(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],[(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],[(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],[(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],[(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],[(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4z(n i:ℕ):nfm7 n i=toneAt 5 n [[(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],[(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],[(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],[(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],[(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],[(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],[(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],[(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],[(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],[(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|_|_|_|_|i<;>rfl
theorem nB4A(n i:ℕ):nfm8 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],[(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],[(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],[(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|i<;>rfl
theorem evalTail2_eq(n m:ℕ):evalTail2 n m=applyChannels n m tailLane2:=by
 unfold evalTail2
 simp only[nB4v,nB4w,nB4x,nB4y,nB4z,nB4A]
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
def tabMain0x0(n i:ℕ):=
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
def tabMain0x1(n i:ℕ):=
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
def tabMain0x2(n i:ℕ):=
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
def tabMain0x3(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*20+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | 1=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*2+(((q+9)*(q+10)*(q+11)*(q+12)/24)*34+(((q+8)*(q+9)*(q+10)*(q+11)/24)*34+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*8+(((q+9)*(q+10)*(q+11)*(q+12)/24)*44+(((q+8)*(q+9)*(q+10)*(q+11)/24)*20+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,20),(0,44),(0,8)],[(0,2),(0,34),(0,34),(0,2)],[(0,8),(0,44),(0,20)]] i
def tabMain0x4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>((0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4+0)),(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*37+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*52+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*5+0))))))
  | 1=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*1+0),(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*56+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*33+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))))
  | 2=>((((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120)*3+0),(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*16+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*61+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*16+0)))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(4,0),(0,37),(0,52),(0,5)],[(1,0),(0,1),(0,56),(0,33),(0,1)],[(3,0),(0,16),(0,61),(0,16)]] i
def tabMain0x5(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*3+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*3+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*4+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*1+0)))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,1),(0,4),(0,3)],[(0,0),(0,3),(0,4),(0,1)]] i
def evalMain0(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (tabMain0x0 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (tabMain0x1 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (tabMain0x2 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (tabMain0x3 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (tabMain0x4 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (tabMain0x5 ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem tabMain0x0_eq(n i:ℕ):tabMain0x0 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem tabMain0x1_eq(n i:ℕ):tabMain0x1 n i=toneAt 4 n [[(0,22),(0,656),(0,914),(8,0)],[(0,48),(0,850),(0,712),(26,0)],[(0,104),(0,998),(0,512),(30,0)],[(0,194),(0,1088),(0,326),(24,0)],[(0,326),(0,1096),(0,178),(16,0)],[(0,504),(0,1010),(0,80),(10,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem tabMain0x2_eq(n i:ℕ):tabMain0x2 n i=toneAt 5 n [[(6,0),(567,0),(2558,0),(1589,0),(104,0)],[(17,0),(855,0),(2698,0),(1205,0),(49,0)],[(46,0),(1198,0),(2699,0),(862,0),(19,0)],[(101,0),(1580,0),(2561,0),(576,0),(6,0)],[(199,0),(1959,0),(2308,0),(357,0),(1,0)],[(352,0),(2303,0),(1964,0),(205,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem tabMain0x3_eq(n i:ℕ):tabMain0x3 n i=toneAt 4 n [[(0,0),(0,20),(0,44),(0,8)],[(0,2),(0,34),(0,34),(0,2)],[(0,8),(0,44),(0,20)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem tabMain0x4_eq(n i:ℕ):tabMain0x4 n i=toneAt 5 n [[(0,0),(4,0),(0,37),(0,52),(0,5)],[(1,0),(0,1),(0,56),(0,33),(0,1)],[(3,0),(0,16),(0,61),(0,16)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem tabMain0x5_eq(n i:ℕ):tabMain0x5 n i=toneAt 5 n [[(0,0),(0,1),(0,4),(0,3)],[(0,0),(0,3),(0,4),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem evalMain0_eq(n m:ℕ):evalMain0 n m=applyChannels n m mainLane0:=by
 unfold evalMain0
 simp only[tabMain0x0_eq,tabMain0x1_eq,tabMain0x2_eq,tabMain0x3_eq,tabMain0x4_eq,tabMain0x5_eq]
 rfl
def nfj9(n i:ℕ):=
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
def nfk0(n i:ℕ):=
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
def nfk1(n i:ℕ):=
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
def nfk2(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*8+(((q+8)*(q+9)*(q+10)*(q+11)/24)*50+(((q+7)*(q+8)*(q+9)*(q+10)/24)*14+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*22+(((q+8)*(q+9)*(q+10)*(q+11)/24)*46+(((q+7)*(q+8)*(q+9)*(q+10)/24)*4+0)))))
  | 2=>(0,(((q+10)*(q+11)*(q+12)*(q+13)/24)*2+(((q+9)*(q+10)*(q+11)*(q+12)/24)*38+(((q+8)*(q+9)*(q+10)*(q+11)/24)*32+0))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,8),(0,50),(0,14)],[(0,0),(0,22),(0,46),(0,4)],[(0,2),(0,38),(0,32)]] i
def nfk3(n i:ℕ):=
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
def nfk4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*2+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*6+0)))))
  | 1=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*6+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2+0)))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,6),(0,2)]] i
def evalMain1(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nfj9 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nfk0 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfk1 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (nfk2 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfk3 ((m-3*n)/6) ((m-3*n)%6)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfk4 ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem nB37(n i:ℕ):nfj9 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB38(n i:ℕ):nfk0 n i=toneAt 4 n [[(0,18),(0,584),(0,926),(0,56)],[(0,40),(0,766),(0,760),(0,18)],[(0,88),(0,914),(0,584),(2,0)],[(0,166),(0,1016),(0,410),(8,0)],[(0,282),(0,1048),(0,262),(8,0)],[(0,440),(0,998),(0,152),(6,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB39(n i:ℕ):nfk1 n i=toneAt 5 n [[(3,0),(451,0),(2441,0),(1787,0),(142,0)],[(10,0),(702,0),(2650,0),(1392,0),(70,0)],[(30,0),(1017,0),(2723,0),(1025,0),(29,0)],[(70,0),(1384,0),(2654,0),(706,0),(10,0)],[(145,0),(1769,0),(2455,0),(453,0),(2,0)],[(266,0),(2144,0),(2144,0),(270,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4a(n i:ℕ):nfk2 n i=toneAt 4 n [[(0,0),(0,8),(0,50),(0,14)],[(0,0),(0,22),(0,46),(0,4)],[(0,2),(0,38),(0,32)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nB4b(n i:ℕ):nfk3 n i=toneAt 5 n [[(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],[(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],[(0,0),(0,128),(0,1208),(0,1352),(0,192)],[(0,1),(0,225),(0,1403),(0,1147),(0,104)],[(0,4),(0,360),(0,1552),(0,912),(0,52)],[(0,12),(0,537),(0,1625),(0,683),(0,23)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4c(n i:ℕ):nfk4 n i=toneAt 5 n [[(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,6),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem evalMain1_eq(n m:ℕ):evalMain1 n m=applyChannels n m mainLane1:=by
 unfold evalMain1
 simp only[nB37,nB38,nB39,nB4a,nB4b,nB4c]
 rfl
def nfk5(n i:ℕ):=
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
def nfk6(n i:ℕ):=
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
def nfk7(n i:ℕ):=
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
def nfk8(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*2+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*26+0)))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*10+(((q+8)*(q+9)*(q+10)*(q+11)/24)*52+(((q+7)*(q+8)*(q+9)*(q+10)/24)*10+0)))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*26+(((q+8)*(q+9)*(q+10)*(q+11)/24)*44+(((q+7)*(q+8)*(q+9)*(q+10)/24)*2+0)))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,2),(0,44),(0,26)],[(0,0),(0,10),(0,52),(0,10)],[(0,0),(0,26),(0,44),(0,2)]] i
def nfk9(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*1+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*25+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*52+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*12+0))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*4+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*41+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*41+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*4+0))))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120)*12+(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120)*52+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*25+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*1+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,1),(0,25),(0,52),(0,12)],[(0,0),(0,4),(0,41),(0,41),(0,4)],[(0,0),(0,12),(0,52),(0,25),(0,1)]] i
def nfl0(n i:ℕ):=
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
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nfk5 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nfk6 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfk7 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (nfk8 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfk9 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfl0 ((m-4*n)/6) ((m-4*n)%6)) else quiet) quiet))))))
theorem nB4d(n i:ℕ):nfk5 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4e(n i:ℕ):nfk6 n i=toneAt 4 n [[(0,14),(0,512),(0,938),(0,120)],[(0,32),(0,682),(0,808),(0,62)],[(0,72),(0,830),(0,656),(0,26)],[(0,138),(0,944),(0,494),(0,8)],[(0,238),(0,1000),(0,346)],[(0,376),(0,986),(0,224),(2,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4f(n i:ℕ):nfk7 n i=toneAt 5 n [[(1,0),(352,0),(2303,0),(1972,0),(196,0)],[(5,0),(568,0),(2569,0),(1580,0),(102,0)],[(18,0),(853,0),(2708,0),(1199,0),(46,0)],[(46,0),(1199,0),(2708,0),(853,0),(18,0)],[(102,0),(1580,0),(2569,0),(568,0),(5,0)],[(196,0),(1972,0),(2303,0),(352,0),(1,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4g(n i:ℕ):nfk8 n i=toneAt 4 n [[(0,0),(0,2),(0,44),(0,26)],[(0,0),(0,10),(0,52),(0,10)],[(0,0),(0,26),(0,44),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nB4h(n i:ℕ):nfk9 n i=toneAt 5 n [[(0,0),(0,1),(0,25),(0,52),(0,12)],[(0,0),(0,4),(0,41),(0,41),(0,4)],[(0,0),(0,12),(0,52),(0,25),(0,1)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nB4i(n i:ℕ):nfl0 n i=toneAt 5 n [[(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],[(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],[(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],[(0,0),(0,72),(0,801),(0,936),(0,135)],[(0,0),(0,135),(0,936),(0,801),(0,72)],[(0,1),(0,221),(0,1050),(0,635),(0,37)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem evalMain2_eq(n m:ℕ):evalMain2 n m=applyChannels n m mainLane2:=by
 unfold evalMain2
 simp only[nB4d,nB4e,nB4f,nB4g,nB4h,nB4i]
 rfl
def nfl1(n i:ℕ):=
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
def nfl2(n i:ℕ):=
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
def nfl3(n i:ℕ):=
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
def nfl4(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(((q+8)*(q+9)*(q+10)*(q+11)/24)*32+(((q+7)*(q+8)*(q+9)*(q+10)/24)*38+(((q+6)*(q+7)*(q+8)*(q+9)/24)*2+0))))))
  | 1=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*4+(((q+8)*(q+9)*(q+10)*(q+11)/24)*46+(((q+7)*(q+8)*(q+9)*(q+10)/24)*22+0)))))
  | 2=>(0,(0+(((q+9)*(q+10)*(q+11)*(q+12)/24)*14+(((q+8)*(q+9)*(q+10)*(q+11)/24)*50+(((q+7)*(q+8)*(q+9)*(q+10)/24)*8+0)))))
  | _=>quiet
 | _=>toneAt 4 n [[(0,0),(0,0),(0,32),(0,38),(0,2)],[(0,0),(0,4),(0,46),(0,22)],[(0,0),(0,14),(0,50),(0,8)]] i
def nfl5(n i:ℕ):=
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
def nfl6(n i:ℕ):=
 match n with
 | q+9=>
  match i with
  | 0=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*2+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*6+0))))))
  | 1=>(0,(0+(0+(0+(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120)*6+(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120)*2+0))))))
  | _=>quiet
 | _=>toneAt 5 n [[(0,0),(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,0),(0,6),(0,2)]] i
def evalMain3(n m:ℕ):=
 (blend (if 0*n≤m then amplify (chooseFast 2 n) (nfl1 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 1 n) (nfl2 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 0*n≤m then amplify (chooseFast 0 n) (nfl3 ((m-0*n)/6) ((m-0*n)%6)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 1 n) (nfl4 ((m-3*n)/3) ((m-3*n)%3)) else quiet) (blend (if 3*n≤m then amplify (chooseFast 0 n) (nfl5 ((m-3*n)/6) ((m-3*n)%6)) else quiet) (blend (if 4*n≤m then amplify (chooseFast 0 n) (nfl6 ((m-4*n)/2) ((m-4*n)%2)) else quiet) quiet))))))
theorem nB4j(n i:ℕ):nfl1 n i=toneAt 3 n [[(16,0),(304,0),(256,0)],[(32,0),(368,0),(176,0)],[(64,0),(400,0),(112,0)],[(112,0),(400,0),(64,0)],[(176,0),(368,0),(32,0)],[(256,0),(304,0),(16,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4k(n i:ℕ):nfl2 n i=toneAt 4 n [[(0,10),(0,440),(0,950),(0,184)],[(0,24),(0,598),(0,856),(0,106)],[(0,56),(0,746),(0,728),(0,54)],[(0,110),(0,872),(0,578),(0,24)],[(0,194),(0,952),(0,430),(0,8)],[(0,312),(0,974),(0,296),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4l(n i:ℕ):nfl3 n i=toneAt 5 n [[(0,0),(270,0),(2144,0),(2144,0),(266,0)],[(2,0),(453,0),(2455,0),(1769,0),(145,0)],[(10,0),(706,0),(2654,0),(1384,0),(70,0)],[(29,0),(1025,0),(2723,0),(1017,0),(30,0)],[(70,0),(1392,0),(2650,0),(702,0),(10,0)],[(142,0),(1787,0),(2441,0),(451,0),(3,0)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4m(n i:ℕ):nfl4 n i=toneAt 4 n [[(0,0),(0,0),(0,32),(0,38),(0,2)],[(0,0),(0,4),(0,46),(0,22)],[(0,0),(0,14),(0,50),(0,8)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|i<;>rfl
theorem nB4n(n i:ℕ):nfl5 n i=toneAt 5 n [[(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],[(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],[(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],[(0,0),(0,192),(0,1352),(0,1208),(0,128)],[(0,2),(0,315),(0,1519),(0,977),(0,67)],[(0,8),(0,480),(0,1616),(0,744),(0,32)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|_|_|_|_|i<;>rfl
theorem nB4o(n i:ℕ):nfl6 n i=toneAt 5 n [[(0,0),(0,0),(0,0),(0,2),(0,6)],[(0,0),(0,0),(0,0),(0,6),(0,2)]] i:=by
 rcases n with _|_|_|_|_|_|_|_|_|q
 all_goals try rfl
 rcases i with _|_|i<;>rfl
theorem evalMain3_eq(n m:ℕ):evalMain3 n m=applyChannels n m mainLane3:=by
 unfold evalMain3
 simp only[nB4j,nB4k,nB4l,nB4m,nB4n,nB4o]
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
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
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
section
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
 height:altitude 132023 R<186*178295
 vanishes:∀z∈f.labels,eval (y z) (toE R)=0
 count:0x3ad4186bacac000=f.labels.card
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
theorem short_height(hr:Seed f y R):altitude 132023 H<186*178295:=
 (altitude_factors _ hr.ne h.divides).trans_lt hr.height
theorem box(hr:Seed f y R):PolyBox k (186*178295) (toE H):=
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
set_option maxHeartbeats 6400000
set_option maxRecDepth 24000
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace Aster71.Biv
namespace FastCost
set_option maxHeartbeats 6400000 in
set_option maxRecDepth 18000 in
section
abbrev Vec:=ℕ×ℕ×ℕ×ℕ×ℕ×ℕ
def plus (u v:Vec):Vec:=
 (u.1+v.1,u.2.1+v.2.1,u.2.2.1+v.2.2.1,u.2.2.2.1+v.2.2.2.1,
  u.2.2.2.2.1+v.2.2.2.2.1,u.2.2.2.2.2+v.2.2.2.2.2)
def times(c:ℕ)(v:Vec):Vec:=
 (c*v.1,c*v.2.1,c*v.2.2.1,c*v.2.2.2.1,c*v.2.2.2.2.1,c*v.2.2.2.2.2)
def poly(v:Vec)(q:ℕ):ℕ:=
 v.1+q*(v.2.1+q*(v.2.2.1+q*(v.2.2.2.1+q*(v.2.2.2.2.1+q*v.2.2.2.2.2))))
theorem poly_plus(u v:Vec)(q:ℕ):poly (plus u v) q=poly u q+poly v q:=by
 simp only[poly,plus]
 ring
theorem poly_times(c:ℕ)(v:Vec)(q:ℕ):poly (times c v) q=c*poly v q:=by
 simp only[poly,times]
 ring
def basis(d i:ℕ):Vec:=
 match d with
 | 3=>(20*(i^3+6*i^2+11*i+6),20*(3*i^2+12*i+11),20*(3*i+6),20,0,0)
 | 4=>(5*(i^4+10*i^3+35*i^2+50*i+24),5*(4*i^3+30*i^2+70*i+50),
   5*(6*i^2+30*i+35),5*(4*i+10),5,0)
 | _=>(i^5+15*i^4+85*i^3+225*i^2+274*i+120,5*i^4+60*i^3+255*i^2+450*i+274,
   10*i^3+90*i^2+255*i+225,10*i^2+60*i+85,5*i+15,1)
theorem poly_basis(d i q:ℕ)(hd:d=3∨d=4∨d=5):
 poly (basis d i) q=120*chooseFast d (q+i):=by
 rw[chooseFast_eq]
 have h:=Nat.mul_div_cancel' (Nat.factorial_dvd_ascFactorial (q+i+1) d)
 rcases hd with rfl|rfl|rfl
 · rw[show (120:ℕ)=20*Nat.factorial 3 from rfl,Nat.mul_assoc,h]
   simp only[poly,basis,Nat.ascFactorial]
   ring
 · rw[show (120:ℕ)=5*Nat.factorial 4 from rfl,Nat.mul_assoc,h]
   simp only[poly,basis,Nat.ascFactorial]
   ring
 · rw[show (120:ℕ)=Nat.factorial 5 from rfl,h]
   simp only[poly,basis,Nat.ascFactorial]
   ring
def emit(d:ℕ):ℕ→List Note→Vec×Vec
 | _,[]=>((0,0,0,0,0,0),(0,0,0,0,0,0))
 | i,x::xs=>
  let e:=emit d (i-1) xs
  let t:=basis d i
  (plus (times x.1 t) e.1,plus (times x.2 t) e.2)
theorem emit_eval(d i q:ℕ)(xs:List Note)(hlen:xs.length≤ i)(hd:d=3∨d=4∨d=5):
 (poly (emit d i xs).1 q,poly (emit d i xs).2 q)=amplify 120 (tune d xs (q+i)):=by
 induction xs generalizing i with
 | nil=>simp[poly,emit,tune,amplify,quiet]
 | cons x xs ih=>
  rw[List.length_cons] at hlen
  specialize ih (i-1) (by omega)
  rw[tune,if_neg (by omega : q+i≠0),show q+i-1=q+(i-1) by omega]
  simp only[emit,poly_plus,poly_times,poly_basis d i q hd,amplify,blend,Prod.mk.injEq] at *
  rw[ih.1,ih.2]
  constructor<;>ring
def unpack(p i:ℕ):Vec:=
 let x:=Nat.shiftRight p (Nat.mul 182 i)
 (Nat.mod x 137438953472,Nat.mod (Nat.shiftRight x 37) 68719476736,
  Nat.mod (Nat.shiftRight x 73) 8589934592,Nat.mod (Nat.shiftRight x 106) 1073741824,
  Nat.mod (Nat.shiftRight x 136) 67108864,Nat.mod (Nat.shiftRight x 162) 1048576)
def verify(d:ℕ)(p:Note):ℕ→List (List Note)→Bool
 | _,[]=>true
 | i,x::xs=>decide (x.length≤9 ∧ emit d 9 x=(unpack p.1 i,unpack p.2 i)) && verify d p (i+1) xs
def value(p i q:ℕ):ℕ:=Nat.div (poly (unpack p i) q) 120
theorem verify_sound(d i r q:ℕ)(p:Note)(xs:List (List Note))(hd:d=3∨d=4∨d=5)
 (h:verify d p i xs=true)(hr:r<xs.length):
 (value p.1 (i+r) q,value p.2 (i+r) q)=toneAt d (q+9) xs r:=by
 induction xs generalizing i r with
 | nil=>simp at hr
 | cons x xs ih=>
  rw[verify,Bool.and_eq_true,decide_eq_true_eq] at h
  cases r with
  | zero=>
   have ht:=emit_eval d 9 q x h.1.1 hd
   rw[h.1.2] at ht
   simp only[Prod.mk.injEq,amplify] at ht
   rw[toneAt,shortTune_eq]
   exact Prod.ext (by change poly (unpack p.1 i) q / 120=_
                      rw[ht.1,Nat.mul_div_cancel_left _ (by decide:0<120)])
     (by change poly (unpack p.2 i) q / 120=_
         rw[ht.2,Nat.mul_div_cancel_left _ (by decide:0<120)])
  | succ r=>
   rw[toneAt,show i+r.succ=i+1+r by omega]
   exact ih _ _ h.2 (by simpa using hr)
def accepted(c:Channel)(p:Note):Bool:=
 decide (0<c.period ∧ c.table.length=c.period ∧ (c.power=3∨c.power=4∨c.power=5)) &&
 verify c.power p 0 c.table
def charge(c:Channel)(p:Note)(n i:ℕ):Note:=
 if 9≤n then (value p.1 i (n-9),value p.2 i (n-9))
 else toneAt c.power n c.table i
theorem charge_eq(c:Channel)(p:Note)(n i:ℕ)(h:accepted c p=true):
 charge c p n (i%c.period)=toneAt c.power n c.table (i%c.period):=by
 rw[accepted,Bool.and_eq_true,decide_eq_true_eq] at h
 unfold charge
 split_ifs with hn
 · have ht:=verify_sound c.power 0 (i%c.period) (n-9) p c.table h.1.2.2 h.2
    (by rw[h.1.2.1];exact Nat.mod_lt i h.1.1)
   rwa[Nat.zero_add,Nat.sub_add_cancel hn] at ht
 · rfl
def laneFee(n m:ℕ)(c:Channel)(p:Note):Note:=
 let s:=c.slope*n
 let b:=m-s
 if s≤m then amplify (chooseFast c.order n)
  (charge c p (b/c.period) (b%c.period)) else quiet
theorem laneFee_eq(n m:ℕ)(c:Channel)(p:Note)(h:accepted c p=true):
 laneFee n m c p=c.calcAt n m:=by
 unfold laneFee Channel.calcAt
 dsimp only
 rw[charge_eq _ _ _ _ h]
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
local infixl:70 " %ₚ " => Nat.mod
def atom {α:Sort _}(n:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add n 1) (f 0) f
def valF(p i q:ℕ):ℕ:=
 atom (Nat.shiftRight p (182 *ₚ i)) fun x=>
 (x %ₚ 137438953472 +ₚ q *ₚ
   ((Nat.shiftRight x 37) %ₚ 68719476736 +ₚ q *ₚ
    ((Nat.shiftRight x 73) %ₚ 8589934592 +ₚ q *ₚ
      ((Nat.shiftRight x 106) %ₚ 1073741824 +ₚ q *ₚ
       ((Nat.shiftRight x 136) %ₚ 67108864 +ₚ q *ₚ
         ((Nat.shiftRight x 162) %ₚ 1048576)))))) /ₚ 120
theorem valF_eq(p i q:ℕ):valF p i q=value p i q:=rfl
theorem zeroV(i q:ℕ):value 0 i q=0:=by
 simp[value,poly,unpack,show ∀ k,Nat.mod 0 k=0 from Nat.zero_mod,show ∀ k,Nat.div 0 k=0 from Nat.zero_div]
def checkedLane(c:Channel)(s o k p q:ℕ):Bool:=
 decide (c.slope=s ∧ c.order=o ∧ c.period=k) && accepted c (p,q)
theorem sealed(c:Channel)(s o k p q n m:ℕ)(h:checkedLane c s o k p q=true)
 (ht:s*n≤m→9≤(m-s*n)/k):
 c.calcAt n m=if s*n≤m then amplify (chooseFast o n)
   (value p ((m-s*n)%k) ((m-s*n)/k-9),value q ((m-s*n)%k) ((m-s*n)/k-9)) else quiet:=by
 rw[checkedLane,Bool.and_eq_true,decide_eq_true_eq] at h
 rw[←laneFee_eq n m c (p,q) h.2]
 simp only[laneFee,charge,h.1.1,h.1.2.1,h.1.2.2]
 split_ifs with h₁ h₂
 · rfl
 · exact absurd (ht h₁) h₂
 · rfl
def goodMain(p q r s:ℕ):List Channel→Bool
 | [a,b,c,d,e,f]=>checkedLane a 0 2 6 p 0 && checkedLane b 0 1 6 q r && checkedLane c 0 0 6 s 0 &&
   decide (3≤d.slope ∧ 3≤e.slope ∧ 3≤f.slope)
 | _=>false
def goodTail(p q r:ℕ):List Channel→Bool
 | [a,b,c,d,e,f]=>checkedLane a 0 0 4 p 0 && checkedLane b 3 0 10 0 q && checkedLane c 4 0 20 r 0 &&
   decide (8≤d.slope ∧ 8≤e.slope ∧ 8≤f.slope)
 | _=>false
theorem silence(c:Channel)(n m k:ℕ)(hm:m<k*n)(hk:k≤c.slope):c.calcAt n m=quiet:=by
 simp only[Channel.calcAt,if_neg (not_le_of_gt (hm.trans_le (Nat.mul_le_mul_right n hk)))]
def smallVal(w mask p idx:ℕ):ℕ:=(Nat.shiftRight p (w *ₚ idx)) %ₚ mask
def chanVal(pe w mask p s m:ℕ):ℕ:=
 bif Nat.ble (9 *ₚ pe) m then valF p (m %ₚ pe) (m /ₚ pe -ₚ 9) else smallVal w mask s m
theorem chanVal_zero(pe w mask m:ℕ):chanVal pe w mask 0 0 m=0:=by
 unfold chanVal smallVal
 cases h:Nat.ble (9 *ₚ pe) m
 · change Nat.shiftRight 0 (w * m) % mask = 0; simp
 · simp only[Bool.cond_true,valF_eq,zeroV]
def checkN(f:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>f n && checkN f n
theorem checkN_lt{f:ℕ→Bool}{n i:ℕ}(h:checkN f n=true)(hi:i<n):f i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[checkN,Bool.and_eq_true] at h
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
  · exact ih h.2 hlt
  · exact h.1
def checkSmall(c:Channel)(w mask s0 s1:ℕ):Bool:=
 checkN (fun m=>match toneAt c.power (m/c.period) c.table (m%c.period) with
  | (a,b)=>Nat.beq (smallVal w mask s0 m) a && Nat.beq (smallVal w mask s1 m) b) (9*c.period)
def checkedChan(c:Channel)(sl o pe w mask p0 p1 s0 s1:ℕ):Bool:=
 checkedLane c sl o pe p0 p1 && checkSmall c w mask s0 s1
theorem sealedFull(c:Channel)(sl o pe w mask p0 p1 s0 s1 n m:ℕ)
 (h:checkedChan c sl o pe w mask p0 p1 s0 s1=true):
 c.calcAt n m=if sl*n≤m then amplify (chooseFast o n)
   (chanVal pe w mask p0 s0 (m-sl*n),chanVal pe w mask p1 s1 (m-sl*n)) else quiet:=by
 rw[checkedChan,Bool.and_eq_true] at h
 have h1:=h.1; have h2:=h.2
 rw[checkedLane,Bool.and_eq_true,decide_eq_true_eq] at h1
 rw[←laneFee_eq n m c (p0,p1) h1.2]
 simp only[laneFee,charge,h1.1.1,h1.1.2.1,h1.1.2.2]
 by_cases hle:sl*n≤m
 · simp only[if_pos hle]
   congr 1
   unfold chanVal
   have hbf:∀{α:Type}(b:Bool)(u v:α),(bif b then u else v)=(if b=true then u else v):=by intro _ b _ _;cases b<;>rfl
   simp only[hbf,Nat.ble_eq,valF_eq,show ∀ x y:ℕ, x *ₚ y = x * y from fun _ _=>rfl,
     show ∀ x y:ℕ, x %ₚ y = x % y from fun _ _=>rfl,show ∀ x y:ℕ, x /ₚ y = x / y from fun _ _=>rfl,
     show ∀ x y:ℕ, x -ₚ y = x - y from fun _ _=>rfl]
   have hp0:0<pe:=by
     have ha:=h1.2; rw[accepted,Bool.and_eq_true,decide_eq_true_eq] at ha; omega
   have hq:(9*pe≤m-sl*n)↔(9≤(m-sl*n)/pe):=by
     constructor
     · intro hx; exact (Nat.le_div_iff_mul_le hp0).mpr (by omega)
     · intro hx; exact (Nat.le_div_iff_mul_le hp0).mp hx
   by_cases hq1:9≤(m-sl*n)/pe
   · simp only[if_pos hq1,if_pos (hq.mpr hq1)]
   · simp only[if_neg hq1,if_neg (fun hx=>hq1 (hq.mp hx))]
     have hlt:m-sl*n<9*pe:=by
       by_contra hc; exact hq1 (hq.mp (Nat.le_of_not_gt hc))
     have hsm:=checkN_lt h2 (by rw[h1.1.2.2]; exact hlt)
     rw[h1.1.2.2] at hsm
     cases ht:toneAt c.power ((m - sl * n) / pe) c.table ((m - sl * n) % pe) with
     | mk a b =>
      rw[ht] at hsm
      simp only[Bool.and_eq_true,Nat.beq_eq] at hsm
      exact Prod.ext hsm.1.symm hsm.2.symm
 · simp only[if_neg hle]
def goodMainFull(pe4 pe5 p0 p1 p2 p3 p4 p5a p5b p6 s0 s1 s2 s3 s4 s5a s5b s6:ℕ):List Channel→Bool
 | [a,b,c,d,e,f]=>
   checkedChan a 0 2 6 22 4194304 p0 0 s0 0 &&
   checkedChan b 0 1 6 22 4194304 p1 p2 s1 s2 &&
   checkedChan c 0 0 6 22 4194304 p3 0 s3 0 &&
   checkedChan d 3 1 3 22 4194304 0 p4 0 s4 &&
   checkedChan e 3 0 pe4 22 4194304 p5a p5b s5a s5b &&
   checkedChan f 4 0 pe5 22 4194304 0 p6 0 s6
 | _=>false
def goodTailFull(p0 p1 p2 s0 s1 s2:ℕ):List Channel→Bool
 | [a,b,c,d,e,f]=>
   checkedChan a 0 0 4 20 1048576 p0 0 s0 0 &&
   checkedChan b 3 0 10 25 33554432 0 p1 0 s1 &&
   checkedChan c 4 0 20 29 536870912 p2 0 s2 0 &&
   decide (8≤d.slope ∧ 8≤e.slope ∧ 8≤f.slope)
 | _=>false
def mainF(n m p q r s:ℕ):Note:=
 atom (n +ₚ 1) fun a=>
 atom ((a *ₚ (n +ₚ 2)) /ₚ 2) fun b=>
 atom (m /ₚ 6 -ₚ 9) fun x=>
 atom (m %ₚ 6) fun y=>
 (b *ₚ valF p y x +ₚ (a *ₚ valF q y x +ₚ valF s y x),a *ₚ valF r y x)
theorem mainF_eq(n m p q r s:ℕ)(cs:List Channel)(h:goodMain p q r s cs=true)
 (h0:54≤m)(h3:m<3*n):mainF n m p q r s=applyChannels n m cs:=by
 rcases cs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩<;>try contradiction
 simp only[goodMain,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,hc⟩,hd,he,hf⟩:=h
 simp only[applyChannels,sealed _ _ _ _ _ _ n m ha (by omega),sealed _ _ _ _ _ _ n m hb (by omega),
  sealed _ _ _ _ _ _ n m hc (by omega),silence _ _ _ _ h3 hd,silence _ _ _ _ h3 he,silence _ _ _ _ h3 hf,
  zero_mul,Nat.zero_le,if_true,Nat.sub_zero,zeroV,chooseFast,amplify,blend,quiet,
  mul_zero,one_mul,add_zero,zero_add]
 rfl
def mainFullF(n m pe4 pe5 p0 p1 p2 p3 p4 p5a p5b p6 s0 s1 s2 s3 s4 s5a s5b s6:ℕ):Note:=
 atom (n +ₚ 1) fun a=>
 atom ((a *ₚ (n +ₚ 2)) /ₚ 2) fun b=>
 atom (3 *ₚ n) fun n3=>
 atom (4 *ₚ n) fun n4=>
 (b *ₚ chanVal 6 22 4194304 p0 s0 m +ₚ
   (a *ₚ chanVal 6 22 4194304 p1 s1 m +ₚ
    (chanVal 6 22 4194304 p3 s3 m +ₚ
     (bif Nat.ble n3 m then chanVal pe4 22 4194304 p5a s5a (m -ₚ n3) else 0))),
  a *ₚ chanVal 6 22 4194304 p2 s2 m +ₚ
   ((bif Nat.ble n3 m then atom (m -ₚ n3) fun x=>a *ₚ chanVal 3 22 4194304 p4 s4 x +ₚ chanVal pe4 22 4194304 p5b s5b x else 0) +ₚ
    (bif Nat.ble n4 m then chanVal pe5 22 4194304 p6 s6 (m -ₚ n4) else 0)))
theorem mainFullF_eq(n m pe4 pe5 p0 p1 p2 p3 p4 p5a p5b p6 s0 s1 s2 s3 s4 s5a s5b s6:ℕ)(cs:List Channel)
 (h:goodMainFull pe4 pe5 p0 p1 p2 p3 p4 p5a p5b p6 s0 s1 s2 s3 s4 s5a s5b s6 cs=true):
 mainFullF n m pe4 pe5 p0 p1 p2 p3 p4 p5a p5b p6 s0 s1 s2 s3 s4 s5a s5b s6=applyChannels n m cs:=by
 rcases cs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩<;>try contradiction
 simp only[goodMainFull,Bool.and_eq_true] at h
 obtain⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩:=h
 simp only[applyChannels,sealedFull _ _ _ _ _ _ _ _ _ _ n m ha,sealedFull _ _ _ _ _ _ _ _ _ _ n m hb,
  sealedFull _ _ _ _ _ _ _ _ _ _ n m hc,sealedFull _ _ _ _ _ _ _ _ _ _ n m hd,
  sealedFull _ _ _ _ _ _ _ _ _ _ n m he,sealedFull _ _ _ _ _ _ _ _ _ _ n m hf,
  zero_mul,Nat.zero_le,if_true,Nat.sub_zero,chanVal_zero,chooseFast,amplify,blend,quiet,
  mul_zero,one_mul,add_zero,zero_add]
 have hbf:∀{α:Type}(b:Bool)(u v:α),(bif b then u else v)=(if b=true then u else v):=by intro _ b _ _;cases b<;>rfl
 unfold mainFullF
 change (_,_) = _
 simp only[hbf,Nat.ble_eq,show ∀ x y:ℕ, x +ₚ y = x + y from fun _ _=>rfl,show ∀ x y:ℕ, x -ₚ y = x - y from fun _ _=>rfl,show ∀ x y:ℕ, x *ₚ y = x * y from fun _ _=>rfl,show ∀ x y:ℕ, x /ₚ y = x / y from fun _ _=>rfl,show ∀ (x:ℕ) (f:ℕ→ℕ), atom x f = f x from fun _ _=>rfl]
 split_ifs<;>simp only[add_zero,zero_add,add_assoc,Prod.mk.injEq]<;>constructor<;>omega
def tailFullF(n m p0 p1 p2 s0 s1 s2:ℕ):Note:=
 (chanVal 4 20 1048576 p0 s0 m +ₚ
   (bif Nat.ble (4 *ₚ n) m then chanVal 20 29 536870912 p2 s2 (m -ₚ 4 *ₚ n) else 0),
  bif Nat.ble (3 *ₚ n) m then chanVal 10 25 33554432 p1 s1 (m -ₚ 3 *ₚ n) else 0)
theorem tailFullF_eq(n m p0 p1 p2 s0 s1 s2:ℕ)(cs:List Channel)
 (h:goodTailFull p0 p1 p2 s0 s1 s2 cs=true)(h8:m<8*n):
 tailFullF n m p0 p1 p2 s0 s1 s2=applyChannels n m cs:=by
 rcases cs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩<;>try contradiction
 simp only[goodTailFull,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,hc⟩,hd,he,hf⟩:=h
 simp only[applyChannels,sealedFull _ _ _ _ _ _ _ _ _ _ n m ha,sealedFull _ _ _ _ _ _ _ _ _ _ n m hb,
  sealedFull _ _ _ _ _ _ _ _ _ _ n m hc,silence _ _ _ _ h8 hd,silence _ _ _ _ h8 he,silence _ _ _ _ h8 hf,
  zero_mul,Nat.zero_le,if_true,Nat.sub_zero,chanVal_zero,chooseFast,amplify,blend,quiet,
  mul_zero,one_mul,add_zero,zero_add]
 have hbf:∀{α:Type}(b:Bool)(u v:α),(bif b then u else v)=(if b=true then u else v):=by intro _ b _ _;cases b<;>rfl
 unfold tailFullF
 change (_,_) = _
 simp only[hbf,Nat.ble_eq,show ∀ x y:ℕ, x +ₚ y = x + y from fun _ _=>rfl,show ∀ x y:ℕ, x -ₚ y = x - y from fun _ _=>rfl,show ∀ x y:ℕ, x *ₚ y = x * y from fun _ _=>rfl,show ∀ x y:ℕ, x /ₚ y = x / y from fun _ _=>rfl,show ∀ (x:ℕ) (f:ℕ→ℕ), atom x f = f x from fun _ _=>rfl]
 split_ifs<;>simp only[add_zero,zero_add,Prod.mk.injEq]<;>constructor<;>omega
private def mainW0_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW0_1:ℕ:=0xc800006a400002a1700000ebbe00000f61800000000005000002a8000010d6000005e4c00000627000000000001e00000ff0000065040000235c8000024ea000000000009600004fb00001f9140000b0ce80000b8920000000000208000114400006d6f0000264ee000027fd800000000002800001540000086b000002f260000031380
private def mainW0_2:ℕ:=0x7c880053cb4002a3e330012e8f8200195e754000000001f400014b04000a43210004853870005f7bd90000000007da00051cc00027e86800114a89c00167469c000000001f8600143070009b042400420ff18005461770000000007dc8004f4d4002574bb000fb55220013bdee4000000001f1800135100008fcaa0003b625d000497aa50
private def mainW0_3:ℕ:=0x12d800f93a8052639001b3abdb008ff479000982c842004b6003d536013f40c0067d97e4021c5eee00232384f8012d800f160804d4748018bc319007ea4b660081a66a4004b6003b5ce012b236005e3056c01da640a801ddbd810012d800e986804854e001665db3006ef0c24006ddf256004b600396660117ad8005525904019ea67500193bf768
private def mainW1_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW1_1:ℕ:=0x7800003fc00001941000008d720000093a800000000002800001540000086b000002f2600000313800000000000a00000550000021ac00000bc9800000c4e000000000000a00000550000021ac00000bc9800000c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainW1_2:ℕ:=0x7c380052ecc00297d95001270abe001891d1c000000001f1800146e0000a0f7800046694b0005c562f0000000007c6000506e00026fae80010c7c440015a7c64000000001efa0013b91000968f5c003fcc3280051083d0000000007bc0004d850002462c4000f2ac9c0012f3324000000001ef000130ec0008cbd100039afe900046df430
private def mainW1_3:ℕ:=0x12d800f74b80511d1401a994b1008b856aa009254cd0004b6003cd7a013a3b7006567f24020b768d0021c4abc8012d800ef71804c0b1c01824c99007a9deaa007c830f0004b6003ae120126475005be650401cb0f76001ca7f618012d800e79780472304015d82b5006b4ba5600695f604004b60038eaa0112fab005301c540190cbb800182ef758
private def mainW2_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW2_1:ℕ:=0x2800001540000086b000002f26000003138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainW2_2:ℕ:=0x7be800520e40028bcf70011f85fa0017c52e4000000001ef000142bc0009dbcf000447f0f0005930850000000007bc0004f65000262f14001050c840014e770c000000001ef0001386c00093d050003e21af0004e4ef90000000007bc0004cd100023be3c000ec690400125073c000000001ef00012e1c0008a363000382c9b0004475190
private def mainW2_3:ℕ:=0x12d800f55c804fd968019fa979008732f62008caeb50004b6003c5be013541600630135c01fafcf1802071a460012d800ed82804ad1c0017900a30076b1eb800778cb5a004b6003a65601217680059a6bf401bc2290001b7ec7f8012d800e5a88045f3f80154d0d90067bf96e0065084ac004b600386ee010e5320050e815c018351ce80172b9ff0
private def mainW3_0:ℕ:=0x2d000002bf200001c99e0000319f200000000000000000b400000acf800006ec580000bd1c800000000000000002d000002a8a00001acca00002d01e00000000000000000b400000a758000067ae80000ab3d800000000000000002d0000029220000190e6000028afa00000000000000000b400000a1b8000060d3800009a8a80
private def mainW3_1:ℕ:=0
private def mainW3_2:ℕ:=0x7bc00051450002804c400118305c0016fb9e4000000001ef00013fec0009b09100042c3f9000563c130000000007bc0004eb10002584ec000fe595c001433694000000001ef0001359c0009132f0003c82f50004ba2030000000007bc0004c1d0002319b4000e6256c0011adb54000000001ef00012b4c00087af500036a94d000420aef0
private def mainW3_3:ℕ:=0x12d800f36d804e988c0195ea330082fd1b800873a3c2004b6003be0201305290060a548c01eaf21b801f2a6ec0012d800eb9380499b34016fdf370072e0b900072c35e2004b60039e9a011cb0f005771a3c01ad9d58801a604db0012d800e3b98044c7bc014c481f00644c96c0060d9e4e004b60037f320109b6d004ed881c017638b8801631f130
private def tailW0_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW0_1:ℕ:=0x9c4007a602026557a00c01ba0603c2a255603c4a13a20271001e49e80964a9c02e9a8f700e73228900e55cbdf009c40077ef2024d1c800b4d5eee03780f7fa036821f460271001dada80904b7402bd79a300d51c49100cf27f9f009c400757e202355e600aa036060331e7d5e0312ded2c0271001d116808a6b8c0293122b00c41b7a500bab43fd809c400730d2021e1d4009fa19ce02effdc2202c46900c0271001c7528084aae4026a692f00b42474d00a7e66bd809c400709c202075920095ae4c602b2249e6027c562ce0271001bd8e807f097c0243754f00a52c2d10096a47798
private def tailW0_2:ℕ:=0xafc808919a82ac57e50d57dcb4a4299b6cf2427bcc7e62bf20221a780a9605a034932c0c1051abe0d1035737a90afc8087ba1829eb3b50cf23c4663ff8bd0aa3f3838e062bf2021c2940a5fbb303300bf580fabf49420f68bb3ba0afc80865a8829132ad0c8ea50923d6be25a63c15ca23c2bf20216ab00a29fd6031766cdc0f0b380d50ea42c2cb8afc8084faf8283d4cd0c2d11b6e3af2bf08639138151e2bf202112cc09f4cc302ff41f800e6f5c80a0de7873620afc80839b682769a150bcd7d09a388cec6ca3630649fe2bf2020bae809c027a02e79c22c0dd84865d0d328e88b8afc80823bd826982850b6fe1bb6363a04ed2336b7f5be2bf20206304098c0fb02d073fc80d45e27820c85059a38afc8080dc4825c8e1d0b143a86233f9a3fde30c3e1e3a2bf20200b20095884602b9c833c0cb811b650bdeb12260afc807f7cb824fbcdd0aba8223e31cb6620e2e38a193a2bf201fb33c092585b02a3977700c2ebd62a0b3f571738afc807e1d282430ec50a62b34ea2faee8e622bc8d8bbe2bf201f5b5808f313a028de074c0ba9cd02d0aa6bea9c8afc807cbd9823683d50a0cc8c062da3caeba2973a690e2bf201f037408c12e30278a1db80b29286020a14b042d0
private def tailW1_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW1_1:ℕ:=0x9c40079c3e025f3d200bd3f53a03af91f6603accfd0a0271001e22d8094c7e402de721100e29250d00dfa47bf009c4007752e024721400b216a3203661e3a203522a2060271001d869808ed08c02b2b59500d0c2c6500c9e28ff009c40074e1e022f82600a7607fa03210a2de02fea47260271001cea58088f8740288be9d00c00575100b5dac9f009c4007270e0218608009d1a91202e02877a02b1d114c0271001c4e180833f9c026083c900b04f24900a3724dd809c4006fffe0201bba0093427fa02a34cad6026b46d300271001bb1d807da6040239fbb900a194d8500928f5c18
private def tailW1_2:ℕ:=0xafc8088a4782a7c7ed0d35c229e41b71d86e41617f2ea2bf2021fd2c0a83dd30340c1f641019deba60ff047fd60afc808744e829a2f750cd0d00ca3f1ce46823e2914ab62bf2021a5480a4dc1a0327c68700f75d33e50f264f4518afc8085e55828cba250c6de55e63c96a7ada3b117977e2bf20214d640a1832b030f4c4ac0ed6b9e760e646a9038afc808485c827f67fd0c0cfcd923a23fffb63819b059e2bf2020f58009e330602f751f000e3c790050daa5b34b8afc8083263827238fd0bae1136e37c4870363540c13982bf20209d9c09aebab02dfd62540da6f71760cf7e3d038afc8081c6a82652d250b511d31a3577d785a3285b917e2bf202045b8097ad1a02c8d79900d161afe50c4cc84440afc8080671825844750af61b836333d8d5022fe7a9fc62bf201fedd4094775302b254f9c0c89cbca60ba8cdb2f8afc807f078824b7eed0a9d06e623115453ee2d65aaed22bf201f95f00914a56029c4cf600c01f0d450b0bba7be0afc807da7f823edc8d0a45da13e2efe9d3be2afed7dc42bf201f3e0c08e26230286be3c40b7e71b860a75563810afc807c48682325d5509f08fc6a2cf9343f228b2519e82bf201ee62808b0aba0271a77b00aff3656509e569b768
private def tailW2_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW2_1:ℕ:=0x9c4007927a02592a700ba6a3dc039cc8a24039572f7c0271001dfbc8093472002d357bb80de03dfe80da087d1809c40076b6a02412dd00af5e68c035471244033c9fe7c0271001d5f8808d579802a80d8180cc79f5780c4b7b4b009c4007445a0229ae300a4c48ac03106de9402ead0ff60271001cc3480878750027e867380bbff70880b11a403009c40071d4a0212ab9009a9a4bc02d091d34029f99af60271001c2708081d6480256b93180ac89279809f158b3809c4006f63a01fc25f0090dd53c0294b0b44025a91de60271001b8ac807c448002309c5b809e0c2d2808e901c10
private def tailW2_2:ℕ:=0xafc80882f482a33bdd0d13e1ec240d6c858e404af3e822bf2021dfe00a71c4603385fac40fe2a12650fac096710afc8086cfb8295af1d0caf9d89e3e434445e3d1d95c7c2bf202187fc0a3bd7b031f8f7380f403e9820ee4c91a38afc8085702828845850c4d5ed4a3bc39a0523a10b1fb82bf202130180a0677a03073ffd40ea2c595d0e2587c8b8afc8084109827aff150bed2086639576294a37234cffe2bf2020d83409d1a4302ef6ff800e0a1c80a0d6e073638afc8082b10826ddbcd0b8edd59236fe3800634547071e2bf20208050099d5d602d81e1240d7629fd50cbe0a6ca0afc80815178260dbad0b329006e34b7b562631a32b0002bf2020286c0969a3302c148fa80ce6d4f420c1555b8d0afc807ff1e8253feb50ad83349a328376e2a2f0e905f02bf201fd088093675a02aaef5f40c5c0490d0b73aea6e0afc807e925824744e50a7fc1db6306119b722c95b93902bf201f78a40903d4b02950fef00bd5a042a0ad8dbff50afc807d32c823aae3d0a29367622e503c23e2a37c32422bf201f20c008d1c06027fa95840b538fbc50a44a5c348afc807bd33822e3abd09d48bd3e2c507d7ae27f3d08fc2bf201ec8dc08a038b026aba4980ad5baf4209b6d52950
private def tailW3_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW3_1:ℕ:=0x9c400788b602531f900b79c844038a49434037e91efc0271001dd4b8091c85002c85a8c80d9878e880d48a881809c400761a6023b42300acad65403430b19403278a3fc0271001d387808be098029d81fe80c8428b780bfa91c9809c40073a960223e1d00a22fa74030015d4402d76b27c0271001c9c38086182002746a4480b80a1de80ac74453009c40071386020cfe7009820f2402c13c924028dc93760271001bfff80806ee8024d09fe80a8d32b5809ad1b4c009c4006ec7601f6981008e7eee4028653614024a3d7060271001b63b807ae4f0022757cc809a92d54808aa83768
private def tailW3_2:ℕ:=0xafc8087ba1829eb3b50cf23c4663ff8bd0aa3f3838e062bf2021c2940a5fbb303300bf580fabf49420f68bb3ba0afc80865a8829132ad0c8ea50923d6be25a63c15ca23c2bf20216ab00a29fd6031766cdc0f0b380d50ea42c2cb8afc8084faf8283d4cd0c2d11b6e3af2bf08639138151e2bf202112cc09f4cc302ff41f800e6f5c80a0de7873620afc80839b682769a150bcd7d09a388cec6ca3630649fe2bf2020bae809c027a02e79c22c0dd84865d0d328e88b8afc80823bd826982850b6fe1bb6363a04ed2336b7f5be2bf20206304098c0fb02d073fc80d45e27820c85059a38afc8080dc4825c8e1d0b143a86233f9a3fde30c3e1e3a2bf20200b20095884602b9c833c0cb811b650bdeb12260afc807f7cb824fbcdd0aba8223e31cb6620e2e38a193a2bf201fb33c092585b02a3977700c2ebd62a0b3f571738afc807e1d282430ec50a62b34ea2faee8e622bc8d8bbe2bf201f5b5808f313a028de074c0ba9cd02d0aa6bea9c8afc807cbd9823683d50a0cc8c062da3caeba2973a690e2bf201f037408c12e30278a1db80b29286020a14b042d0afc807b5e0822a1c0d09b8bd3322ba9abdd627382f2062bf201eab90088fd560263da59c0aacb78750988f57f08
private def tailW4_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW4_1:ℕ:=0x9c40077ef2024d1c800b4d5eee03780f7fa036821f460271001dada80904b7402bd79a300d51c49100cf27f9f009c400757e202355e600aa036060331e7d5e0312ded2c0271001d116808a6b8c0293122b00c41b7a500bab43fd809c400730d2021e1d4009fa19ce02effdc2202c46900c0271001c7528084aae4026a692f00b42474d00a7e66bd809c400709c202075920095ae4c602b2249e6027c562ce0271001bd8e807f097c0243754f00a52c2d10096a4779809c4006e2b201f1120008c2716e027830b4a023a407040271001b3ca80798754021e2d2b009727d390086d57498
private def tailW4_2:ℕ:=0xafc808744e829a2f750cd0d00ca3f1ce46823e2914ab62bf2021a5480a4dc1a0327c68700f75d33e50f264f4518afc8085e55828cba250c6de55e63c96a7ada3b117977e2bf20214d640a1832b030f4c4ac0ed6b9e760e646a9038afc808485c827f67fd0c0cfcd923a23fffb63819b059e2bf2020f58009e330602f751f000e3c790050daa5b34b8afc8083263827238fd0bae1136e37c4870363540c13982bf20209d9c09aebab02dfd62540da6f71760cf7e3d038afc8081c6a82652d250b511d31a3577d785a3285b917e2bf202045b8097ad1a02c8d79900d161afe50c4cc84440afc8080671825844750af61b836333d8d5022fe7a9fc62bf201fedd4094775302b254f9c0c89cbca60ba8cdb2f8afc807f078824b7eed0a9d06e623115453ee2d65aaed22bf201f95f00914a56029c4cf600c01f0d450b0bba7be0afc807da7f823edc8d0a45da13e2efe9d3be2afed7dc42bf201f3e0c08e26230286be3c40b7e71b860a75563810afc807c48682325d5509f08fc6a2cf9343f228b2519e82bf201ee62808b0aba0271a77b00aff3656509e569b768afc807ae8d82260145099d22b862b04aa4ea267f3dda62bf201e8e44087f81b025d0760c0a8426d16095bbefcd0
private def tailW5_0:ℕ:=0x80000690000226a0000b44380003af2880003d9cf80002000019a0000832c00029ea78000d60cf8000da5ae8000800006400001f3600009baa000030765000030381000020000186000076ac000241008000af1c38000a9d508
private def tailW5_1:ℕ:=0x9c4007752e024721400b216a3203661e3a203522a2060271001d869808ed08c02b2b59500d0c2c6500c9e28ff009c40074e1e022f82600a7607fa03210a2de02fea47260271001cea58088f8740288be9d00c00575100b5dac9f009c4007270e0218608009d1a91202e02877a02b1d114c0271001c4e180833f9c026083c900b04f24900a3724dd809c4006fffe0201bba0093427fa02a34cad6026b46d300271001bb1d807da6040239fbb900a194d8500928f5c1809c4006d8ee01eb93c0089d5f32026a4b552022aa0dda0271001b15980782bac02151d0d0093cbcfd0083194b18
private def tailW5_2:ℕ:=0xafc8086cfb8295af1d0caf9d89e3e434445e3d1d95c7c2bf202187fc0a3bd7b031f8f7380f403e9820ee4c91a38afc8085702828845850c4d5ed4a3bc39a0523a10b1fb82bf202130180a0677a03073ffd40ea2c595d0e2587c8b8afc8084109827aff150bed2086639576294a37234cffe2bf2020d83409d1a4302ef6ff800e0a1c80a0d6e073638afc8082b10826ddbcd0b8edd59236fe3800634547071e2bf20208050099d5d602d81e1240d7629fd50cbe0a6ca0afc80815178260dbad0b329006e34b7b562631a32b0002bf2020286c0969a3302c148fa80ce6d4f420c1555b8d0afc807ff1e8253feb50ad83349a328376e2a2f0e905f02bf201fd088093675a02aaef5f40c5c0490d0b73aea6e0afc807e925824744e50a7fc1db6306119b722c95b93902bf201f78a40903d4b02950fef00bd5a042a0ad8dbff50afc807d32c823aae3d0a29367622e503c23e2a37c32422bf201f20c008d1c06027fa95840b538fbc50a44a5c348afc807bd33822e3abd09d48bd3e2c507d7ae27f3d08fc2bf201ec8dc08a038b026aba4980ad5baf4209b6d52950afc807a73a8221ea650981bcaea2a617e1c225c908bd02bf201e70f8086f3da0256417140a5c0a23d092f349a08
private def tailS_0:ℕ:=0x13df41160d0f2400d23c0b5b009c54085e007214060b00517c04440038cb02eec0267901f48019350141c00fdf00c60009860073800562003f0002d2001f800156000e00008d000540002f000180000b00004000010000000000
private def tailS0_1:ℕ:=0x26044bd1fa53d87f097c034035e4d7a6e4aea06bc95b32c49e17e50d8b3cf385480d227aea6129ea388bac58416dc99e9f8cce51f7a6b0bd331f71b174cb0cadaaea50d2632592e01172f6c81823c3c020e1bc5a58cd66385ed3562bb88e14219e8941b5844011e1f2db60e45d80685fe42fa04815b1d909dd6b847a3c42074200eac31069eb282faf44156b5a099944044a7a01e9cb00d9cdc06094c02ab35012d1f008448c039e9c01943080afa1c04c01e020c0700e0c6005ff1c028bde01134700738f003033c013f800083620035988015ac8008aea00371200159580085a800330200132a00071300028f4000e7c0004fd0001aa80008940002a40000c500003580000d400002e0000080000010000000000000000000
private def tailS0_2:ℕ:=0xa7561e6d15d843e78e837933a57d69584acec8a7b58a34ca36b125b5368540561c0b51529f6aafecf403603766e974397888b5be22f2ad86a6f368f622ab2e58f618acf3a8bf5fab05cbed862cf03e615c51a78a8b48f051b1bf1a78d3d4d325096c943cd9047b8fce22b1c28d0c76d4881ce7ad3ebfd001e538fb8ea737f871418bd36b287c1a68ee04cbf9ec062703aa2f7e7d316e8aaa4b0c18725536bea29120c013ca13309885ba0497349a235c8b41104f2108305cce3f05f971e4e4638e918adc7004ca835d0c9719d87530c6896c85f496322db784415ed3638a834108509dcfe269fb54127f86008db233443cfb5e20709a40f83389876a41b438b00961b131510cecf24862b08202f12f1216719d10ab2205851845ac26cfa96127830e08c8f1d842d298c1fc06740f1447e072850783653f5819c23be0c34c3e05c7d9482bc6b7814b4f7809c9e2b049fd59022ee784107b0ce07c52fb03a933981b93eb00cf9744061975802dd7f701584a300a178ec04baaf80236dbc81092d9c07bf098039dfb801affab00c9535c05dbc0c02b98b5014416700966908045ba34020496500eeea5006e5bd4032e95401774b200acab6004f54f4024653e010ac12007a0150037b600019658400b8ea20053ff3002615600113baa007c83f00381c480193aac00b515c005109f00242ce00101b18007269e0032a6c00165b08009d5d80045002001e25c000d1f70005b08400274da0010e4c00073a2800313840014d6a0008c590003ab780018670000a11e00041f90001aca8000ac7c00044ba0001b160000a8c800040dc0001890000092600003588000132800006b2000024600000bf800003c8000012400000530000016000000540000012000000300000008000000000000000000000
private def tailS1_1:ℕ:=0x24f9a8717ad6d8421c93e62675d6f336de0dbd68a02ab142f6172d5b8ae581851e73226722e12084588735f83f4fb91d9e840dd82ca67712330428c967e4cca792f44df21324379f90cf56c7cb1bc39be5b1ab53f0c568385b13d629f70e134f4488df61841228e1dd7260da649863bc582d789814b1e90966db04436441ededa0df1510648ac02d36c414493a091471040dc981ce1f00cd36c05addc0281cd011a6b007bdbc03620c01791000a38500469de01e5c700cfdf805881c0257b800fc870069ae802befc0122300076df00304a0013708007bfa0030e200130b8007528002c6200108a00060c80022a8000c1c00041d00015a00006d400020e000095000027000009400001e0000050000008000000000000000000
private def tailS1_2:ℕ:=0xa44107ecfdbb31a6d1e5532de24c292b3ab647475c4e2a078c10d1980e82aee8a3f73f9edecddf0eef3a38d741870f38548b6db53ab40d411a5966d729631dca94182bbc68bb6f5585ad323a2c0081415503bd8a5252574ff596c26b4d3152bb9b5491073234628d80a1eeec9506893487eebca23d5853c1da4a634e5220f86eab5ee357085f99cc5f68c7384b6602076d2e5ef36165cfb08ac8401453279ec2812220934ddbbc94c1416479f5b822799239096e05c7faff683d681b71d85b738e30605c6d13c8e34642831927f018c1328305cb401a2c7798215528088a3875b04e5b6de258840111f88998899f48441d841e1f7da4d0f0e0290731ba8436fbfc61a40ecc0c87b1b85fa44242d9b49a15bcd180a5b25204ee70d8258de6c11dd917087eab784097f781eae84e0e90e1606e94cd03470aac18daac40bc5de20592c3702a3054c13f29fa096cfe1047374a0219b6cc0fd93f4077802d038469701a7b7a00c73ec405d9eac02bf4790149eda009aa6bc0486e2b021e4a100fd88740766ca00374377019c3a380bffdf405953dc02984760134685008f069404240b401ea74200e2a46806899c8030367a016314100a3373004aea6802255c000fb6400072dab8034631c017da8a00ad78c004eb348023a2bc0101a84007430b0034482801778bc00a8332004b25700217c6800ee1900069826002e9d6001487b80090310003f132001b7d5000bef2800528e4002389a000f3a100067e00002c0e4001294a0007ca000033e8800157840008d06000396c000172d000094380003aa000016eb00008d8800035d8000142a000076a00002ac00000f0c000052800001b6000008c000002ac00000c60000035000000d0000002c0000008000000100000000000000000000000000000
private def tailS2_1:ℕ:=0x23f4a7b0fe12f806806bc9af4dc95d40d792b665893c2fca1b1679e70a901a44f5d4c253d4711758b082db933d3f199ca3ef4d617a663ee362e996195b55d4a1a4c64b25c022e5ed903047878041c378b4b19acc70bda6ac57711c28433d12836b088023c3e5b6c1c8bb00d0bfc85f40902b63b213bad708f478840e8401d58620d3d6505f5e882ad6b41332880894f403d39601b39b80c129805566a025a3e0108918073d38032861015f43809803c04180e01c18c00bfe380517bc02268e00e71e0060678027f000106c4006b31002b5900115d4006e24002b2b0010b50006604002654000e2600051e8001cf80009fa000355000112800054800018a00006b00001a800005c0000100000020000000000000000000000000
private def tailS2_2:ℕ:=0xa1379cc4e5f9ebe618194128354a38fed91645ec5f0a1f6f05107ec6338027a7a3e37de35e3382b8ea845d071cbc4937353575ac7704acfcacf064c0ffe30d816617aca498b78fab058ef9ca2b14c7614dd5526a1a52ed4e41021a5e0200d253ffa08ddfd5d449fb49212f859900b680a7c164aa3bf74e19cf8e738dfe96f66c2158a34347761932ba84c28d7b65ddbdda2d44e0795d3f7e4a85b68e5122bb7271739a92d416f0910feea45d4c97219b2c3902b0adc7c6b98e3bd2c641cc15338dd13edc6a32acc32ff494187b3458bbf92885a2d0b62b3eb4414bb38a89ef56484c2615024772511174a57085a47b43fec8c61e906710e9b94f86fa8e00355279c1973e4e0c24ef505cab6602c2d0e4150c99e0a0663284c5b06c2454870114703e08365e903e6ca8c1da41040e1114b06ac07d0329ae5817f9a8c0b5a23b055f363028a5d04133604c0912df804486ac02052bc40f3c716072d3f80360c930196c0300bf2b7c059c75802a2109013c0cb009410020454df5020694280f24cdc0711b54034bf85018934400b701e8055167602784b2012556e8087ef0803eeafa01d163200d6e0d006315d402da132014fbe2009a2e08046b2b40205e6200ecbdf006c0ad8031394001662f600a299f0049ac8802150ac00f08b2006c50c0030aa28015d02c009c0e8004599c001ef56800dbb5800612aa002ad6c0012d3580083e9800398fc0019059000ad540004ab84002010a000db190005d168002755000108580006e560002dbe00012d300007af800031c600013f580007ebc00031bc0001346000075e00002c5c000106800005f3000021c00000ba800003e800001430000064000001d4000008000000200000007000000140000002000000000000000000000000000000000000
private def tailS3_1:ℕ:=0x22f5adb0843927cc4cebade66dbc1b7ad140556285ec2e5ab715cb030a3ce644ce45c24108b10e6bf07e9f723b3d081bb0594cee2466085192cfc9994f25e89be426486f3f219ead8f96378737cb6356a7e18ad070b627ac53ee1c269e8911bec3082451c3bae4c1b4c930c778b05af1302963d212cdb60886c883dbdb41be2a20c915805a6d882892741228e2081b93039c3e019a6d80b5bb805039a0234d600f7b7806c41802f22001470a008d3bc03cb8e019fbf00b103804af7001f90e00d35d0057df802446000edbe0060940026e1000f7f40061c4002617000ea500058c4002114000c19000455000183800083a0002b40000da800041c00012a00004e000012800003c00000a0000010000000000000000000000000
private def tailS3_2:ℕ:=0x9e3a0de4ce95f5a5612b3b229ed628d328dac496d4da150158702d454a7daabfb3d00d80dd9ba5d0e5e222d6f88bcab61a9bcda3d88aacb963d862b3cea2fd7eac172fb618b3c0f98571469e2a2d23c146c6fc69e34f534c9425b250f36411ee3f388ac70a3431db5220739eb4faff400794e3ee3a9cdfe1c5062f4daca1f069a3b8132fe7b0189c0ea8bdf9f4c5ba2aa92c3061c954dafa8a4483004f284cc26216e8125cd2688d722d04413c8420c17338fc17e5c793918e3a462b71c0132a0d74325c6761d4c31a25b217d258c8b6de11057b4d8e2a0d042142773f89a7ed5049fe180236c8cd10f3ed7881c26903e0ce261da906d0e2c02586c4c54433b3c9218ac2080bc4bc4859c67442ac8816146116b09b3ea5849e0c382323c7610b4a6307f019d03c511f81ca141e0d94fd606708ef830d30f8171f6520af1ade052d3de027278ac127f56408bb9e1041ec3381f14bec0ea4ce606e4fac033e5d101865d600b75fdc056128c0285e3b012eabe008db6f20424b6701efc2600e77ee006bfeac03254d70176f0300ae62d4051059c0259a420116e8d0081259403bba9401b96f500cba55005dd2c802b2ad8013d53d009194f8042b04801e805400ded800065961002e3a88014ffcc00985580044eea801f20fc00e07120064eab002d4570014427c0090b3800406c6001c9a7800ca9b000596c2002757600114008007897000347dc0016c210009d3680043930001ce8a000c4e1000535a80023164000eade000619c0002847800107e40006b2a0002b1f000112e80006c580002a3200010370000624000024980000d6200004ca00001ac8000091800002fe00000f200000490000014c0000058000001500000048000000c0000002000000000000000000000000000000000000
private def tailS4_1:ℕ:=0x21fc25f00d00d7935e9b92ba81af256ccb12785f94362cf3ce15203489eba984a7a8e22eb16105b7267a7e333947de9ac2f4cc7dc6c5d32c32b6aba943498c964b8045cbdb20608f0f008386f169633598e17b4d58aee23850867a2506d611004787cb6d83917601a17f90be812056c7642775ae11e8f1081d0803ab0c41a7aca0bebd1055ad682665101129e807a72c03673701825300aacd404b47c02112300e7a700650c202be87013007808301c038318017fc700a2f78044d1c01ce3c00c0cf004fe00020d8800d6620056b20022ba800dc4800565600216a000cc08004ca8001c4c000a3d00039f00013f40006aa0002250000a900003140000d600003500000b80000200000040000000000000000000000000000000
private def tailS4_2:ℕ:=0x9b47954cb78930a4acead91d1d7138a81e304346603a0abba28fdcfe7b7b377c3bbce8e35d061c3ce1522db6d4ead0350469659b5ca58c772a5060aef1a2edbd5616b4c8e8b0020505540ef62949495d3fd65b09ad34c54aee6d52441cc8d18a360287bbb2541a24d21fbaf288f5614f0769298d394883e1baad7b8d5c217e67317da31ce12d98081db4b97bcd85973ec22b2100514c9e7b0a0488824d376ef253050591e7d6e089e648e425b8171febfda0f5a06dc7616dce38c18171b44f238d190a0c649fc06304ca0c172d0068b1de608554a02228e1d6c1396db78962100447e22662267d21107610787df69343c380a41cc6ea10dbeff186903b30321ec6e17e91090b66d26856f3460296c94813b9c36096379b0477645c21faade1025fde07aba1383a438581ba53340d1c2ab0636ab102f17788164b0dc0a8c15304fca7e825b3f8411cdd280866db303f64fd01de00b40e11a5c069ede8031cfb101767ab00afd1e40527b68026a9af0121b8ac087928403f621d01d9b2800dd0ddc0670e8e02fff7d01654f700a611d804d1a14023c1a5010902d007a9d08038a91a01a267200c0d9e8058c504028cdcc012ba9a0089570003ed90001cb6ae00d18c7005f6a2802b5e30013acd2008e8af00406a1001d0c2c00d120a005de2f002a0cc8012c95c0085f1a003b864001a609800ba75800521ee00240c4000fc4c8006df54002fbca0014a390008e268003ce840019f80000b0390004a528001f280000cfa200055e100023418000e5b00005cb4000250e0000ea800005bac00023620000d76000050a80001da80000ab000003c3000014a000006d8000023000000ab0000031800000d40000034000000b0000002000000040000000000000000000000000000000000000000000
private def tailS5_1:ℕ:=0x2108724f9899d75bccdb7836f5a280aac50bd85cb56e2b96061479cc899c8b848211621cd7e0fd3ee4767a103760b299dc48cc10a3259f93329e4bd137c84c90de7e433d5b1f2c6f0e6f96c6ad4fc315a0e16c4f58a7dc384d3d12237d861048a38775c9836992618ef160b5e26052c7a4259b6c110d9107b7b6837c5441922b00b4db105124e82451c410372607387c0334db016b7700a07340469ac01ef6f00d883005e440028e14011a77807971c033f7e0162070095ee003f21c01a6ba00afbf00488c001db7c00c128004dc2001efe800c388004c2e001d4a000b1880042280018320008aa00030700010740005680001b5000083800025400009c00002500000780000140000020000000000000000000000000000000
private def tailS5_2:ℕ:=0x98606504a0d528e3fb645917b17c287dbc1441fb18ce009e9e8f8df78d78ce0ae3aa11741c72f124dcd4d5d6b1dc12b3f2b3c19303ff8c3605985eb29262de3eac163be728ac531d85375549a8694bb539040869780803494ffe82377f575127ed2484be166402da029f0592a8efdd38673e39ce37fa5bd9b085628d0d1dd864caea130a35ed9776f768b51381e574fdf92a16da39448aedc9c5ce6a4b505bc2443fba9175325c866cb0e40ac2b71f1ae638ef4b19073054ce3744fb71a8cab30cbfd25061ecd162efe4a2168b42d8acfad1052ece2a27bd5921309854091dc94445d295c21691ed0ffb23187a419c43a6e53e1bea3800d549e7065cf9383093bd4172ad980b0b4390543267828198ca1316c1b091521c0451c0f820d97a40f9b2a307690410384452c1ab01f40ca6b9605fe6a302d688ec157cd8c0a2974104cd8130244b7e01121ab00814af103cf1c581cb4fe00d8324c065b00c02fcadf01671d600a8842404f032c0250400811537d4081a50a03c933701c46d500d2fe140624d1002dc07a015459d809e12c804955ba021fbc200fbabe807458c8035b834018c57500b684c8053ef880268b82011acad0081798803b2f7c01b02b600c4e5000598bd8028a67c0126b22008542b003c22c801b143000c2a8a005740b002703a00116670007bd5a0036ed600184aa800ab5b0004b4d60020fa6000e63f00064164002b5500012ae1000804280036c64001745a0009d5400042160001b958000b6f80004b4c0001ebe0000c7180004fd60001faf0000c6f00004d180001d780000b17000041a000017cc000087000002ea00000fa0000050c00001900000075000002000000080000001c00000050000000800000000000000000000000000000000000000000000000000
private def mainS0_s0:ℕ:=0x4e300128700462c01098003eb800ecd0037d000d2400317000b9c002b9000a3400262c008ea002140007bd001cc4006ac0018b4005b500150c004d70011c400411000ed800361000c44002c6000a000023f000808001ca000658001660004e8001120003b4000cc0002b8000930001ec0006600014c000430000d40002900007c000170000400000b00001c00004000008000010
private def mainS0_s1:ℕ:=0x13b0007e0002f4000ec4003330003f0000af000460001a4000834001c700023000057800230000d200041a000e3800118000258000f00005a0001c2000618000780000c8000500001e00009600020800028000028000100000600001e00006800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainS0_s2:ℕ:=0x24987088d2e1ff428773941bb250665ee17b65057ee8145c204b4bc1156503f8580e91b0357880c3f202cc840a31b024ed8085cb01e47a06d63818a1405859013b2a0462580f96a0373980c2e202ac380954202069807044018290052b201191803b4c00c6480293400879001b960058c8011ac00372800aa6002028005ee001108002fe0007e000146000308000680000c000016
private def mainS0_s3:ℕ:=0xc582f2d3a3ba56e965c24e89a7d5f501271bda19c6e85d46b150d944bdd0110cb03d2710dadab30d248adcd5268f6c8881c1e19cc69e451732c05107c119ef43d1530d2bc82d42d09abc420e6206f49c1767804e300103b80357e80aef6023730071fc016a180474100dd4802a65007fe4017c60044fc00c51002228005c2000ef40025b000580000c70001940002e00004400006
private def mainP0_3:ℕ:=0x1680000e880000708f00003069c00003e70600000000005a000038400001a5a40000af7d00000dafe80000000001680000d980000627f0000279fc00002fca60
private def mainS0_3:ℕ:=0x5898013248041d000e10002fc000a100021b0006fc8016f8004ad000f0c002fd000960001ce800578001040002f0000840001680003a8000900001500002c0000500000800000800000
private def mainP0_4a:ℕ:=0xc0000b400004344000190c8000094b780000aff500000100000f0000059b0000216600000c64a00000ea9c0000100000dc00004b5000019ac800008b710000096d20
private def mainP0_4b:ℕ:=0x17400122a0005aadc001c3fa40008c94b00008bb3c00005b0004470001489d000625f20001d5f080001bfc7e0001780011260004fee800173d4c0006be26800063f420
private def mainS0_4a:ℕ:=0xf1500141c00c6000252000318001ce00056a000738003f0000bd0000fc0007e00017a0001f8000e00002a0000380001500003f00005400018000048000060000100000300000400000
private def mainS0_4b:ℕ:=0xaf560224880786c0183300496400fc7003146008f6401dff005a2000f790031e8008e100165c00446000b38001860004480009d0000f800025000040000010000000000000000000000
private def mainP0_5:ℕ:=0x8000066800020d00000a7f3000035af8000036dda000020000186000076c0000242340000afe000000ab1f8
private def mainS0_5:ℕ:=0x45f000d44002760007380014900039c0009bc0019d0004080009e000160000300000580000a00000c0000100000000000
private def mainS1_s0:ℕ:=0x4e300128700462c01098003eb800ecd0037d000d2400317000b9c002b9000a3400262c008ea002140007bd001cc4006ac0018b4005b500150c004d70011c400411000ed800361000c44002c6000a000023f000808001ca000658001660004e8001120003b4000cc0002b8000930001ec0006600014c000430000d40002900007c000170000400000b00001c00004000008000010
private def mainS1_s1:ℕ:=0xbd0003f0000fc0000fc00000000000000690002300008c00008c00000000000000348001180004600004600000000000000168000780001e00001e00000000000000078000280000a00000a00000000000000018000080000200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainS1_s2:ℕ:=0x2357d083f221ebbf87236c1a8440626ca16d2b0548281384e047ea4108ba03cd580df6d0332c80bb1602a9bc09b0682331007f8f01cd2e067e481751405386812a6e0426a80ebbe0341480b73e02823008c1e01e668069140168f004cfe010510036fc00b77802604007cb00194a005118010140031f80099a001cd80054a000f18002a20006e00011a000298000580000a000012
private def mainS1_s3:ℕ:=0xbd253ab47399e2cca412968364d9ddc936c5e518892058b1d13ff7847fb71028a839e370cee9e2e18e8a3e13244e788055a1c40f8633a715b3384ba81106b8038cd10c388029e5908ee001e4be066310156cf0475780ec2403073809dd001fd48065d80141c803ef200c230024ef006e800145a003a7000a4f001c30004ad000be8001d5000428000910001180001e00002800003
private def mainP1_3:ℕ:=0x1680000e2e00006b1c00002ce5c00003865800000000005a000036d80001908c0000a251c0000c51840000000001680000d3e00005d660000248c400002ad8c0
private def mainS1_3:ℕ:=0x4f1a01104003a3800c600029c8008c0001d18005fd001386003f0000c8a0027600079e0017200044c000c8000234000600000fc0002700005a0000c0000160000200000200000000000
private def mainP1_4a:ℕ:=0x0
private def mainP1_4b:ℕ:=0xb40008bce002b6ba000d7b31a0042f31d2004279b66002d000225d800a7e7c003341a9000fa45e2000f453a8000b4000871e00288e8000c2b5d2003a67cb600380b3aa002d00021318009ca54002e2fb1000d9cf42000cd5ca8000b4000826e0025ca6000af208a0032b46ea002ef6242002d000200580091c6c00297651000bc9dbe000ab8bc80
private def mainS1_4a:ℕ:=0x0
private def mainS1_4b:ℕ:=0x5367c12fa1444f574fa1703894d0cc6702e0c30a5a1025261084f901dad6869b281775745313c125510408100e23f4316c00ac09c254a8080ca41baa805eac4142580443180e59c03005c09f88020e8806bc8015db80465800e02802c1800895001a60004fac00ed4002b58007b800158c003a80009840018000039c0008000010c00020000030000040000040000000000000000
private def mainP1_5:ℕ:=0x800006180001d9c00008f6100002b3d200002992800002000017200006a900001e94c00008bed800007f9e0
private def mainS1_5:ℕ:=0x333000984001b90004ec000d900024c0005e8000ee0002280004e00009800012000018000020000000000000000000000
private def mainS2_s0:ℕ:=0x4e300128700462c01098003eb800ecd0037d000d2400317000b9c002b9000a3400262c008ea002140007bd001cc4006ac0018b4005b500150c004d70011c400411000ed800361000c44002c6000a000023f000808001ca000658001660004e8001120003b4000cc0002b8000930001ec0006600014c000430000d40002900007c000170000400000b00001c00004000008000010
private def mainS2_s1:ℕ:=0x3f0000000000000000000000000000000230000000000000000000000000000000118000000000000000000000000000000078000000000000000000000000000000028000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def mainS2_s2:ℕ:=0x2217307f1161d93886e0101989605eb9615ef105116812b66044fa80fdd603a4880d5bf030e080b280028a82093d58218600795301b5e20628381619a04f15811a2a03eaf80de12030f980ac1c025a300832201c638061e4014f700476400f170032b400a8a8022d40071d0016fe00496800e7c002cc80088e001988004a6000d28002460005e0000ee000228000480000800000e
private def mainS2_s3:ℕ:=0xb515b2966be97312a273767d6095c77e16736d17587c544e612fcf8444570f4ed436c5fcc387b2b80c89a70e222a48789441a80d85cebe1448bc4695d0f49d034c600b541026be6083c801bde005db8413965040ff80d65a02bce008e1001c84805ac6011d2c0376f00a9d00200c005f08011540031300089000170c003c100095800166000310000660000b80001200001400001
private def mainP2_3:ℕ:=0x1680000dd4000065d60000299af000032ebf00000000005a0000357000017c2800009603c0000b151c0000000001680000ce40000587a000021ae300002665b0
private def mainS2_3:ℕ:=0x469800f1e00337800ae20024880079a00191a005208010920034f800a6e0020580062c0012700035c000990001a4000450000ae000198000360000680000a0000080000000000000000
private def mainP2_4a:ℕ:=0x0
private def mainP2_4b:ℕ:=0x16800114900054ec0001a0e6e0007fd12c0007d4c900005a00042cc0013d080005df7c8001bd4650001a5a7c00016800101d00049ca0001519fe0006078a4000582348
private def mainS2_4a:ℕ:=0x0
private def mainS2_4b:ℕ:=0x9c120202c80694e015578044a200da8802af50085a8019a6004d6c00e65002a080077b0014dc003890009340017300037c0007c0001040001f000030000040000040000000000000000
private def mainP2_5:ℕ:=0x798005c8c801c2f78008946b70029c48d00028a5afa001e60016bde006ceb2002096724009bed37000952588800798005962801a4a50007ba8f9002455bba002225838001e60015f360065784001d4d11c00874f5a8007ce84780079800563880187608006ef997001f7328c001c81512001e6001528e005e48e001a3e3a40074cec800067ed050
private def mainS2_5:ℕ:=0x326bd4b72c42980809630821e4307a22c1b70a0627001602904e9131179a83e0a90db85c306b40aa3c4254cd0823801c52a06219c15297048a680f86f034c5c0b2920257fc07d5e019fb0055a80117a8038b200b5c0024240071580160500433800cb1002574006d2001344003590008e80017400038c000870001200002500003c00006000004000000000000000000000000000
private def mainS3_s0:ℕ:=0x4e300128700462c01098003eb800ecd0037d000d2400317000b9c002b9000a3400262c008ea002140007bd001cc4006ac0018b4005b500150c004d70011c400411000ed800361000c44002c6000a000023f000808001ca000658001660004e8001120003b4000cc0002b8000930001ec0006600014c000430000d40002900007c000170000400000b00001c00004000008000010
private def mainS3_s1:ℕ:=0x0
private def mainS3_s2:ℕ:=0x20da807a6fa1c7ad869db0188e805b062150da04dcd811f0a0421380f2f2037bb80cc2282ea600aa30026b8e08ca481fdb00731e819f0e05d40814e3e04aa48109e603af700d08e02de880a10402323007a2601a61005abc013610041cc00ddd002e6c0099d801fa40066f0014b20041b800ce40027980078200163800402000b38001ea0004e0000c20001b8000380000600000a
private def mainS3_s3:ℕ:=0xad545a798ca907bb60e4ee779b09b21fc624721634fc501c612061440bb00e7f3433ceb4b8b422909e8917c62022dc713da18d96c56f8a12f34c41d100e39e4310000a7e7823cd4079744199c8055df811e3a03b2800c25a0278e007fb6019830050c600fc44030b800942801bbc00517c00eb400293c007140012bc002fe0007440010e000238000460000740000a00000800000
private def mainP3_3:ℕ:=0x1680000d7a000060bd00002687700002dfa500000000005a000034080001687800008a8b800009f8580000000001680000c8a000053bb00001f03b00002268c0
private def mainS3_3:ℕ:=0x3f0000d6e002d8000992001ff00069a8015a800463800e10002c88008ac001a9000500000eb0002a0000750001380003180007800010800020000038000040000000000000000000000
private def mainP3_4a:ℕ:=0x0
private def mainP3_4b:ℕ:=0xb40008b1a002afc1000d4754c00419c3380040d0940002d0002230800a63100032791f800f52e33800ee1e72800b4000866a002822b000bfaedc0039324b80036985e0002d00021048009afd8002d74a1800d538c6800c7f5f6000b400081ba0025625000ac4e8c00319e1e8002db4438002d0001fd8800902e00028c843800b87f8d800a6de728
private def mainS3_4a:ℕ:=0x0
private def mainS3_4b:ℕ:=0x5116e12709e42f840f2bc436e240c624c2c9bc0a057423efc08089b1caa3066018169ec05008911a4c03e04d0d94c02f69b0a4da023b0107b1601a67605a370132a9040c400d9a802d6e00969a01efe00653e0147a0041b200d0a0028e5007ed00183e0048e000d7b002720006eb0013200033500084000147000300000680000d000017000020000020000000000000000000000
private def mainP3_5:ℕ:=0x8000057800017d40000676100001be82000017fe800002000014a000054b000015a2c0000580d80000475e0
private def mainS3_5:ℕ:=0x1b90004ec000d900024c0005e8000ee0002280004e0000980001200001800002000000000000000000000000000000000
private theorem mainGood0:goodMain mainW0_0 mainW0_1 mainW0_2 mainW0_3 mainLane0=true:=by decide+kernel
private theorem mainGood1:goodMain mainW1_0 mainW1_1 mainW1_2 mainW1_3 mainLane1=true:=by decide+kernel
private theorem mainGood2:goodMain mainW2_0 mainW2_1 mainW2_2 mainW2_3 mainLane2=true:=by decide+kernel
private theorem mainGood3:goodMain mainW3_0 mainW3_1 mainW3_2 mainW3_3 mainLane3=true:=by decide+kernel
private theorem mainFullGood0:goodMainFull 3 2 mainW0_0 mainW0_1 mainW0_2 mainW0_3 mainP0_3 mainP0_4a mainP0_4b mainP0_5 mainS0_s0 mainS0_s1 mainS0_s2 mainS0_s3 mainS0_3 mainS0_4a mainS0_4b mainS0_5 mainLane0=true:=by decide+kernel
private theorem mainFullGood1:goodMainFull 6 2 mainW1_0 mainW1_1 mainW1_2 mainW1_3 mainP1_3 mainP1_4a mainP1_4b mainP1_5 mainS1_s0 mainS1_s1 mainS1_s2 mainS1_s3 mainS1_3 mainS1_4a mainS1_4b mainS1_5 mainLane1=true:=by decide+kernel
private theorem mainFullGood2:goodMainFull 3 6 mainW2_0 mainW2_1 mainW2_2 mainW2_3 mainP2_3 mainP2_4a mainP2_4b mainP2_5 mainS2_s0 mainS2_s1 mainS2_s2 mainS2_s3 mainS2_3 mainS2_4a mainS2_4b mainS2_5 mainLane2=true:=by decide+kernel
private theorem mainFullGood3:goodMainFull 6 2 mainW3_0 mainW3_1 mainW3_2 mainW3_3 mainP3_3 mainP3_4a mainP3_4b mainP3_5 mainS3_s0 mainS3_s1 mainS3_s2 mainS3_s3 mainS3_3 mainS3_4a mainS3_4b mainS3_5 mainLane3=true:=by decide+kernel
def queryMain(x m:ℕ):Note:=
 atom (x /ₚ 4) fun n=>
 bif Nat.ble 54 m && Nat.blt m (3 *ₚ n) then
  match x %ₚ 4 with
  | 0=>mainF n m mainW0_0 mainW0_1 mainW0_2 mainW0_3
  | 1=>mainF n m mainW1_0 mainW1_1 mainW1_2 mainW1_3
  | 2=>mainF n m mainW2_0 mainW2_1 mainW2_2 mainW2_3
  | 3=>mainF n m mainW3_0 mainW3_1 mainW3_2 mainW3_3
  | _=>quiet
 else
  match x %ₚ 4 with
  | 0=>mainFullF n m 3 2 mainW0_0 mainW0_1 mainW0_2 mainW0_3 mainP0_3 mainP0_4a mainP0_4b mainP0_5 mainS0_s0 mainS0_s1 mainS0_s2 mainS0_s3 mainS0_3 mainS0_4a mainS0_4b mainS0_5
  | 1=>mainFullF n m 6 2 mainW1_0 mainW1_1 mainW1_2 mainW1_3 mainP1_3 mainP1_4a mainP1_4b mainP1_5 mainS1_s0 mainS1_s1 mainS1_s2 mainS1_s3 mainS1_3 mainS1_4a mainS1_4b mainS1_5
  | 2=>mainFullF n m 3 6 mainW2_0 mainW2_1 mainW2_2 mainW2_3 mainP2_3 mainP2_4a mainP2_4b mainP2_5 mainS2_s0 mainS2_s1 mainS2_s2 mainS2_s3 mainS2_3 mainS2_4a mainS2_4b mainS2_5
  | 3=>mainFullF n m 6 2 mainW3_0 mainW3_1 mainW3_2 mainW3_3 mainP3_3 mainP3_4a mainP3_4b mainP3_5 mainS3_s0 mainS3_s1 mainS3_s2 mainS3_s3 mainS3_3 mainS3_4a mainS3_4b mainS3_5
  | _=>quiet
theorem queryMain_eq(x m:ℕ):queryMain x m=evalMain x m:=by
 unfold queryMain
 change (bif Nat.ble 54 m && Nat.blt m (3*(x/4)) then _ else _) = _
 have hbf (b:Bool)(u v:Note):(bif b then u else v)=(if b=true then u else v):=by cases b<;>rfl
 rw[hbf]
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
 rw[evalMain_eq,report]
 have hi:=Nat.mod_lt x (by decide:0<4)
 have hm:x %ₚ 4 = x % 4 := rfl
 rw[hm]; generalize x%4=i at *
 split_ifs with h
 · interval_cases i
   · exact mainF_eq _ _ _ _ _ _ _ mainGood0 h.1 h.2
   · exact mainF_eq _ _ _ _ _ _ _ mainGood1 h.1 h.2
   · exact mainF_eq _ _ _ _ _ _ _ mainGood2 h.1 h.2
   · exact mainF_eq _ _ _ _ _ _ _ mainGood3 h.1 h.2
 · interval_cases i
   · exact mainFullF_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mainFullGood0
   · exact mainFullF_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mainFullGood1
   · exact mainFullF_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mainFullGood2
   · exact mainFullF_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mainFullGood3
private theorem tailFullGood0:goodTailFull tailW0_0 tailW0_1 tailW0_2 tailS_0 tailS0_1 tailS0_2 tailLane0=true:=by decide+kernel
private theorem tailFullGood1:goodTailFull tailW1_0 tailW1_1 tailW1_2 tailS_0 tailS1_1 tailS1_2 tailLane1=true:=by decide+kernel
private theorem tailFullGood2:goodTailFull tailW2_0 tailW2_1 tailW2_2 tailS_0 tailS2_1 tailS2_2 tailLane2=true:=by decide+kernel
private theorem tailFullGood3:goodTailFull tailW3_0 tailW3_1 tailW3_2 tailS_0 tailS3_1 tailS3_2 tailLane3=true:=by decide+kernel
private theorem tailFullGood4:goodTailFull tailW4_0 tailW4_1 tailW4_2 tailS_0 tailS4_1 tailS4_2 tailLane4=true:=by decide+kernel
private theorem tailFullGood5:goodTailFull tailW5_0 tailW5_1 tailW5_2 tailS_0 tailS5_1 tailS5_2 tailLane5=true:=by decide+kernel
def queryTail(x m:ℕ):Note:=
 atom (x /ₚ 6) fun n=>
 bif Nat.blt m (8 *ₚ n) then
  match x %ₚ 6 with
  | 0=>tailFullF n m tailW0_0 tailW0_1 tailW0_2 tailS_0 tailS0_1 tailS0_2
  | 1=>tailFullF n m tailW1_0 tailW1_1 tailW1_2 tailS_0 tailS1_1 tailS1_2
  | 2=>tailFullF n m tailW2_0 tailW2_1 tailW2_2 tailS_0 tailS2_1 tailS2_2
  | 3=>tailFullF n m tailW3_0 tailW3_1 tailW3_2 tailS_0 tailS3_1 tailS3_2
  | 4=>tailFullF n m tailW4_0 tailW4_1 tailW4_2 tailS_0 tailS4_1 tailS4_2
  | 5=>tailFullF n m tailW5_0 tailW5_1 tailW5_2 tailS_0 tailS5_1 tailS5_2
  | _=>quiet
 else evalTail x m
theorem queryTail_eq(x m:ℕ):queryTail x m=evalTail x m:=by
 unfold queryTail
 change (bif Nat.blt m (8*(x/6)) then _ else _) = _
 have hbf (b:Bool)(u v:Note):(bif b then u else v)=(if b=true then u else v):=by cases b<;>rfl
 rw[hbf]
 simp only[Nat.blt_eq]
 split_ifs with h
 · rw[evalTail_eq,report]
   have hi:=Nat.mod_lt x (by decide:0<6)
   have hm:x %ₚ 6 = x % 6 := rfl
   rw[hm]; generalize x%6=i at *
   interval_cases i
   · exact tailFullF_eq _ _ _ _ _ _ _ _ _ tailFullGood0 h
   · exact tailFullF_eq _ _ _ _ _ _ _ _ _ tailFullGood1 h
   · exact tailFullF_eq _ _ _ _ _ _ _ _ _ tailFullGood2 h
   · exact tailFullF_eq _ _ _ _ _ _ _ _ _ tailFullGood3 h
   · exact tailFullF_eq _ _ _ _ _ _ _ _ _ tailFullGood4 h
   · exact tailFullF_eq _ _ _ _ _ _ _ _ _ tailFullGood5 h
 · rfl

end
end FastCost
end Aster71.Biv
end
end
section
set_option maxHeartbeats 6400000
set_option maxRecDepth 24000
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
def costFast(a w m:ℕ):ℕ:=
 FastCost.atom m fun m=>FastCost.atom a fun a=>FastCost.atom w fun w=>
 match FastCost.queryMain m w with
 | (t1,t2)=>match FastCost.queryTail w (Nat.sub (Nat.add w m) a) with
  | (u1,u2)=>Nat.sub (Nat.add t1 u2) (Nat.add t2 u1)
theorem costFast_orig(a w m:ℕ):
  costFast a w m = asNat (blend (evalMain m w) (invert (evalTail w (w+m-a)))) := by
 unfold costFast
 change (match FastCost.queryMain m w with | (t1,t2)=>match FastCost.queryTail w (w+m-a) with | (u1,u2)=>(t1+u2)-(t2+u1))=_
 rw[FastCost.queryMain_eq,FastCost.queryTail_eq]
 rfl
theorem cost_fast(ha:w≤a)(m:ℕ):
  Contact.cost a w w m=costFast a w m:=by
 rw[costFast_orig]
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
theorem reserve_cost:Contact.cost 144500 63000 63000 107530=0x5057340cf3590506759:=by
 rewrite [cost_fast Dp]
 decide+kernel
end Aster71.Biv
end
end
section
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
section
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
section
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
section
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
section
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
section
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
section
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
section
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
