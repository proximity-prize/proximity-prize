import ProximityPrize.SubmissionLower.EntryCoupled
import ProximityPrize.SubmissionLower.EntryLocal
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryProlong
import ProximityPrize.SubmissionLower.EntryMoving
import ProximityPrize.SubmissionLower.EntryAccess
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
namespace Aster71.Trace
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
theorem local_charge{x y:ℕ}(hx:x≤117768)(hy:y≤75334)
  (hc:x*y+117768<7729500000):
  77989*y+2207*x+117768≤6102323626:=by
 have hd:=Nat.mul_le_mul_left (75334-y) hx
 rw[Nat.sub_mul,Nat.sub_mul] at hd
 have hx':=Nat.mul_le_mul_left 75334 hx
 have hy':=Nat.mul_le_mul_right 117768 hy
 have hr:=Nat.mul_le_mul_right x hy
 rw[Nat.mul_comm y x] at hd hr
 omega

end
section
theorem local_costs{r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768<7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤6102205858/(l:ℚ)^2 ∧
  (77989/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(2207/l)≤6102205858/(l:ℚ)^2 ∧
  6102205858/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6102323626/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:77989*(r.surface:ℚ)+2207*(r.c+1:ℚ)+117768≤6102323626:=by
  exact_mod_cast local_charge hc hm hprod
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · linarith only[hv]
 · linarith only[hh]

end
end Aster71.Trace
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
theorem Trace.local_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  (h₀:M.value=0)
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 126)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hh:Heavy B₀ G T j₀ 291 126 l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤292)(hw:w₀≤128)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤251)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((6102205858/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hs₁:(scalarMotion d R).Small B₀.S 582:=by
  rw[he.first]
  exact hLaw.first Dp (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 251:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.coupled_implies_tangent he (p:=2130706433) Dp Dp
  hLaw (Motion.controlled h₁ h₂ hm) hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hπ:=hh.coupled_parallel he Dp h₁ hs₁ hm hreg'
 have hD:=hh.coupled_rate he Dp h₁ hm
 have hdm:M.D∉G:=by
  intro h'
  have hun:(1:MvPolynomial Coord E)∈G:=by
   refine hh.contains (he.ordinary_charge _) (t:=1) Dp (by simp) ?_
   intro z hz
   exact False.elim ((hm z hz).unit (by rw[←aeval_eq_eval];exact hh.sites z hz _ h'))
  exact hh.prime.one_notMem hun
 have hds:(scalarMotion d R).D∉G:=hh.prime.mul_notMem hR' hR'
 have htS:=hπ.tangent hh.prime (le_refl G) hdm ht
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:CoupledStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l 291 126 R 49000:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,htS,h'⟩
  exact hstable.closed Dp hι hd' hchar hr hn hn' rfl hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₁,hx,_⟩:=hr.bounds
 have hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G:=fun hz=>hcheck
  ((hπ.coupled_check hh.prime (le_refl G) hdm hds ht hD (Aster71.scalar_rate d R)
   h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
   (y:=r.x) (n:=n) (by omega) (by omega)).mp hz)
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_coupled hh.prime hh.dim_eq hR hR' htS he
  hU hi hu hb' hw hV hVd hVw hU' hmem
 have hgd:affineDegree G≤2234384:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:292*7652≤2234384)
 have hpd:=active_partial (hdeg.trans_lt (by decide:292<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hm z (hy hz)
 have hyc:=Trace.coupled_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ hπ hD hs₂ (fun z hz=>hreg' z (hy hz)) hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd hdeg hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheckM hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (local_costs (l:=l) hc hmax hr.charges.2.2.1).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ 291 126 l (77989/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheckM (hheavy.mid_singular hr (by omega) hj hreg₁ h₀ h₁ h₂)

end
section
theorem JetData.local_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  (h₀:M.value=0)
  (hsmall₁:M.Small (fun _=>1) 291)(hsmall₂:M.Small Fin.val 126)
  (hMotion:∀z∈T,M.Regular d (j₀ z))
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6102323626/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.local_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have h₁:M.Small B₀.S 291:=by rw[he.first];exact hsmall₁
 have h₂:M.Small B₀.T 126:=by rw[he.second];exact hsmall₂
 have hon:=M.onCurve (fun z hz=>hMotion z (hW hz))
  (by rw[h₀];exact hj.init) hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj he.pos
  h₁ h₂ he.horizontal he.vertical
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  refine(hon.mid_all hr (by omega) (by omega) ?_).mono ?_
  · simpa only[Motion.flow,eval_X,h₀] using hj.values
  · exact div_le_div_of_nonneg_right (by linarith:(r.c:ℚ)≤r.c+1) (by positivity)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6102205858/(l:ℚ)^2≤6102323626/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 126 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤251:=by omega
 have hallow:Allowed (B₀.chart E) (pderiv 3 R) (1/(l:ℚ)):=by
  have hl':=he.pos
  refine⟨l,1,hl',B₀.power (a:=291) (b:=126) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second,one_mul]
    exact(hf.index.pd 3).mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk hallow ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ 291 126 l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.local_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha h₀ h₁ h₂ (fun z hz=>hMotion z (hW (hS hz)))
  hh₁ hq hbase hi hu hb' hw' hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.coupled_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.coupled_short hu' (hu.ordinary.trans hb')) hVk

end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem JetData.smallEquation_surface[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)
  (hdQ:Q.totalDegree≤146)(hwQ:WeightCap Fin.val 62 Q)
  (heQ:∀z∈T,eval (j₀ z) Q=0)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6102441394/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.coupled_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=
  (hj.smallEquation_curve he hr (by omega) (by omega) hQ hdQ hwQ
   (fun z hz=>heQ z (hW hz))).restrict bot_le
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6102323626/(l:ℚ)^2≤6102441394/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 126 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩

 have hpQ:Q∈P:=hh₀.contains (he.ordinary_charge _) (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact heQ z (hW hz)))
 let i:=Q.vars.max' (has_variable hprime.ne_top hpQ hQ)
 have hiQ:i∈Q.vars:=max'_mem _ _
 have hL:Law Q i 146 62:=⟨hdQ,hwQ,fun _ hs=>le_max' _ _ hs⟩
 obtain⟨F,i',t,hF,_,hwF,hdF,hpF,hf⟩:=
  hL.trace hiQ (Derived.base (d:=d) (H:=Q)) (by decide:146<2130706433)
   hprime.ne_top hpQ
 obtain⟨G,w,hG,hwG,_,hpG,hg⟩:=hh₀.prolonged he hj.aligned Dp hF hdF hpF hf
 have hw:2*(w-3)+1≤126:=by omega
 let S:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 G)≠0)
 have hs:S⊆W₀:=filter_subset _ _
 have hrG (z:K) (hz:z∈S):(scalarMotion d G).Regular d (j₀ z):=
  (hj.aligned z (hs hz)).full_regular
   (by rw[←aeval_eq_eval];exact hh₀.sites z (hs hz) G hpG) (mem_filter.mp hz).2
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hg (hG.allowed he Dp hw) ?_
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 exact(hj.sub hs (le_refl 3)).local_reduced (M:=scalarMotion d G) he hι hd' hchar hr hn hn'
  hmax hl h3 ha rfl (hG.first Dp Dp) (hG.second hw) hrG
  hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hprime hdim

end
end Aster71
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.localEquation_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)(hdQ:Q.totalDegree≤146)
  (hwQ:WeightCap Fin.val 62 Q)(heQ:∀x∈T,eval (y x) Q=0)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine CoupledLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 126:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.smallEquation_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hQ hdQ hwQ (fun x hx=>heQ x (hS hx)) hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hj.smallEquation_curve hspeed g.rates (by omega) (by omega) hQ hdQ hwQ
     (fun x hx=>heQ x (hS hx)) |>.restrict bot_le |>.mono ?_)
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)

theorem Incidence.localEquation(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)(hdQ:Q.totalDegree≤146)
  (hwQ:WeightCap Fin.val 62 Q)(heQ:∀x∈T,eval (y x) Q=0)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.localEquation_aux g hp hd ha hR hm h₀ hi hb hu hQ hdQ hwQ heQ
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.localEquation_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)(hdQ:Q.totalDegree≤146)
  (hwQ:WeightCap Fin.val 62 Q)(heQ:∀x∈T,eval (y x) Q=0)

  : T.card<coupledAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=coupledTable h₀ hu hb hindex
 have hn:0<coupledAllowance u:=by
  unfold coupledAllowance
  split<;>omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.localEquation g prior (by simp) ha hR hm hn hi hb hu hQ hdQ hwQ heQ hs he

end
end Aster71.Layers
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
open Contact.JointSeed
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem JetData.plane_surface[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)
  (hdQ:Q.totalDegree≤292)(hwQ:WeightCap Fin.val 125 Q)(hpQ₀:3∉Q.vars)
  (heQ:∀z∈T,eval (j₀ z) Q=0)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6102441394/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.coupled_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=
  (hj.plane_curve he hr (by omega) (by omega) hQ hdQ hwQ hpQ₀
   (fun z hz=>heQ z (hW hz))).restrict bot_le
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:6102323626/(l:ℚ)^2≤6102441394/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ 291 126 l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩

 have hpQ:Q∈P:=hh₀.contains (he.ordinary_charge _) (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact heQ z (hW hz)))
 let i:=Q.vars.max' (has_variable hprime.ne_top hpQ hQ)
 have hiQ:i∈Q.vars:=max'_mem _ _
 have hL:Law Q i 292 125:=⟨hdQ,hwQ,fun _ hs=>le_max' _ _ hs⟩
 obtain⟨F,i',t,hF,hiF,hwF,hdF,hpF,hf⟩:=
  hL.trace hiQ (Derived.base (d:=d) (H:=Q)) (by decide:292<2130706433)
   hprime.ne_top hpQ
 have hneq:i≠3:=fun h=>hpQ₀ (h ▸ hiQ)
 obtain⟨G,hGd,hGw,hge,hee,hgz⟩:=hj.linear_law hF (by omega) (by omega)
  (fun z hz=>by rw[←aeval_eq_eval];exact hh₀.sites z hz F hpF)
 have hg:pderiv 3 G∉P:=by rwa[hge]
 have hall:Allowed (B₀.chart E) (pderiv 3 G) (1/(l:ℚ)):=by
  rw[hge]
  have hpos:=he.pos
  refine⟨l,1,hpos,B₀.power (a:=291) (b:=126) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact((WeightCap.of_total hF.ordinary).pd i').mono Dp
  · rw[he.second,one_mul]
    exact(hF.index.pd i').mono (by omega)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 let S:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 G)≠0)
 have hs:S⊆W₀:=filter_subset _ _
 have hrG (z:K) (hz:z∈S):(Stationary.fast d G).Regular d (j₀ z):=
  Stationary.regular (hj.aligned z (hs hz)) (hgz z (hs hz)) (mem_filter.mp hz).2
   (by rw[hee,map_zero])
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hg hall ?_
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 exact(hj.sub hs (le_refl 3)).local_reduced (M:=Stationary.fast d G) he hι hd' hchar hr hn hn'
  hmax hl h3 ha rfl (Stationary.ordinary d hGd Dp Dp)
  (Stationary.index d hGw Dp) hrG hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hprime hdim

end Aster71
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
section
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.planeEquation_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)(hdQ:Q.totalDegree≤292)
  (hwQ:WeightCap Fin.val 125 Q)(hpQ₀:3∉Q.vars)(heQ:∀x∈T,eval (y x) Q=0)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine CoupledLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 126:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.plane_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hQ hdQ hwQ hpQ₀ (fun x hx=>heQ x (hS hx)) hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hj.plane_curve hspeed g.rates (by omega) (by omega) hQ hdQ hwQ hpQ₀
     (fun x hx=>heQ x (hS hx)) |>.restrict bot_le |>.mono ?_)
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)

theorem Incidence.planeEquation(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)(hdQ:Q.totalDegree≤292)
  (hwQ:WeightCap Fin.val 125 Q)(hpQ₀:3∉Q.vars)(heQ:∀x∈T,eval (y x) Q=0)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.planeEquation_aux g hp hd ha hR hm h₀ hi hb hu hQ hdQ hwQ hpQ₀ heQ
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.planeEquation_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  {Q:MvPolynomial Coord E}(hQ:Q≠0)(hdQ:Q.totalDegree≤292)
  (hwQ:WeightCap Fin.val 125 Q)(hpQ₀:3∉Q.vars)(heQ:∀x∈T,eval (y x) Q=0)

  : T.card<coupledAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=coupledTable h₀ hu hb hindex
 have hn:0<coupledAllowance u:=by
  unfold coupledAllowance
  split<;>omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.planeEquation g prior (by simp) ha hR hm hn hi hb hu hQ hdQ hwQ hpQ₀ heQ hs he

end
end
section
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H D Q:MvPolynomial Coord E}{b u m:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}
 {d:Derivation ℤ E E}{U:K→E}{B:Box Coord}{l:ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
/-- On each component we may use a low equation or one motion which is
regular at some incident point. It may be singular at all the other points. -/
def Mobile(U:K→E)(y:K→ Coord→E)(T:Finset K):Prop:=
 ∀S⊆T,
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤146∧WeightCap Fin.val 62 Q ∧
   ∀z∈S,eval (y z) Q=0) ∨
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤292∧WeightCap Fin.val 125 Q ∧
   3∉Q.vars∧ ∀z∈S,eval (y z) Q=0) ∨
  (∃z∈S,movingAt U y S z)

theorem Mobile.sub(h:Mobile U y T)(hs:S⊆T):Mobile U y S:=
 fun S' hs'=>h S' (hs'.trans hs)

theorem Mobile.layer(h:CanMove U y T D)
  (ht:Mobile U y (T.filter (fun z=>eval (y z) D=0))):Mobile U y T:=by
 intro S hs
 by_cases hn:∀z∈S,eval (y z) D=0
 · exact ht S (fun z hz=>mem_filter.mpr ⟨hs hz,hn z hz⟩)
 push_neg at hn
 obtain⟨z,hz,he⟩:=hn
 obtain⟨hd,A,ha,B,hb,hab⟩:=h
 exact Or.inr (Or.inr ⟨z,hz,D,⟨hd,A,ha,B,hb,fun i hi=>hab i (hs hi)⟩,he⟩)

theorem Mobile.terminal(h:CanMove U y T D)(hn:D≠0)(hd:3∉D.vars):
  Mobile U y T:=by
 apply Mobile.layer h
 intro S hs
 have hb:=(flat_mem.mp h.1).1
 have hw:=(flat.mem_frame.mp h.1).2
 rw[flat_standard.second] at hw
 exact Or.inr (Or.inl ⟨D,hn,hb.trans Dp,hw,hd,fun z hz=>(mem_filter.mp (hs hz)).2⟩)

theorem CanMove.allowed(h:CanMove U y T D)(he:Speeds B l 291 126):
  Allowed (B.chart E) D (1/(l:ℚ)):=by
 have hd:=h.1
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hd
 have hp:=he.pos
 refine⟨l,1,hp,B.power (a:=291) (b:=126) ?_ ?_ he.horizontal he.vertical,?_⟩
 · rw[he.first,one_mul]
   exact hd.1
 · rw[he.second,one_mul]
   exact hd.2.mono Dp
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]

variable[CharP E 2130706433]

theorem CanMove.regular(h:CanMove (fun z=>d (y z 3)) y T D)
  (hj:∀z∈T,Aligned d (y z) 3):
  ∃M:Motion E Coord,M.value=0∧M.Small (fun _=>1) 291∧M.Small Fin.val 126 ∧
   ∀z∈T.filter (fun i=>eval (y i) D≠0),M.Regular d (y z):=by
 obtain⟨hd,A,hA,B,hB,he⟩:=h
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hd hA hB
 let c:=(24:E)⁻¹
 have hc:(24:E)*c=1:=by
  have hp:(24:E)≠0:=by
   simpa using (show((24:ℕ):E)≠0 by
    rw[Ne,CharP.cast_eq_zero_iff E 2130706433]
    decide)
  exact mul_inv_cancel₀ hp
 refine⟨Coupled.run d (MvPolynomial.C c*A) D (MvPolynomial.C c*B),rfl,?_,?_,?_⟩
 · exact Coupled.small d (a:=291) (b:=291) hd.1 (hA.1.scal c) (hB.1.scal c)
    le_rfl le_rfl Dp (after_one 3)
 · exact Coupled.small d (a:=125) (b:=126) hd.2 (hA.2.scal c) (hB.2.scal c)
    Dp le_rfl Dp (after_index 3)
 intro z hz
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 refine Coupled.regular (hj z hz) hn ?_ ?_
 · rw[eval_mul,eval_C,←mul_assoc,hc,one_mul]
   exact(he z hz).1
 rw[eval_mul,eval_C,←mul_assoc,hc,one_mul]
 exact(he z hz).2


theorem Mobile.affine(hd:Q.totalDegree≤292)(hw:WeightCap Fin.val 128 Q)
  (hi:3∈Q.vars)(h₀:pderiv 3 (pderiv 3 Q)=0)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  Mobile (fun z=>d (y z 3)) y T:=by
 have hm:CanMove (fun z=>d (y z 3)) y T (pderiv 3 Q):=by
  refine⟨?_, -dr d 1 (after 3) Q, ?_,0,Submodule.zero_mem _, ?_⟩
  · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
    exact⟨(WeightCap.of_total hd).pd 3,hw.pd 3⟩
  · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
    exact⟨(dr_cap d 1 (after 3) WeightCap.one (after_one 3) (WeightCap.of_total hd)).neg,
     (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg⟩
  intro z hz
  have hsub (i:Coord) (hi':i≠3):eval (y z) (after 3 i)=d (y z i):=by
   have hh:=(hj z hz).trimmed i hi'
   rw[freeze_full] at hh
   exact hh
  have hc:=Implicit.correction d (after 3) Q 3 (y z) hsub (hv z hz)
  have hzero:eval (y z) (after 3 3)=0:=by simp[after]
  simp only[map_neg,hc,hzero,h₀,map_zero,zero_mul,and_true]
  ring
 have hn:pderiv 3 Q≠0:=active_partial
  (hd.trans_lt (by decide:292<2130706433)) hi
 refine Mobile.terminal hm hn (fun hv=> ?_)
 have hh:=(flat_mem.mp hm.1).1
 exact active_partial (hh.trans_lt (by decide:291<2130706433)) hv h₀

end
end Aster71.Layers
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers
open scoped Classical Pointwise
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {n m i j:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "Coord" => Fin 4
variable{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
 {r:MidRate}{l:ℕ}{κ₀:K →+* k}
 {T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 {U V:MvPolynomial Coord E}{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
theorem JetData.mobile_curve
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 291 126)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (ht:Mobile (fun z=>d (j₀ z 3)) j₀ T):
  RateCap (B₀.chart E) ⊥ T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 rw[←load_incident]
 rcases ht W hW with ⟨Q,hq,ha,hw,hv⟩ | ⟨Q,hq,ha,hw,h₃,hv⟩ | ⟨z,hz,D,hm,hdz⟩
 · exact hj.smallEquation_curve he hr hn hl hq ha hw hv P bot_le hp hd
 · exact hj.plane_curve he hr hn hl hq ha hw h₃ hv P bot_le hp hd
 have hD:D∉P:=fun h=>hdz (by rw[←aeval_eq_eval];exact(mem_incident.mp hz).2 D h)
 rw[add_div]
 apply discard_one hj.inj hp hd hD (hm.allowed he)
 let S:=W.filter fun z=>eval (j₀ z) D≠0
 have hs:S⊆W:=filter_subset _ _
 obtain⟨M,h₀,h₁,h₂,hrM⟩:=hm.regular hj.aligned
 have hj':=hj.sub hs (le_refl 3)
 have h₁':M.Small B₀.S 291:=by rw[he.first];exact h₁
 have h₂':M.Small B₀.T 126:=by rw[he.second];exact h₂
 have hon:=M.onCurve hrM (by rw[h₀];exact hj'.init)
  hj'.constant hj'.unit hj'.char hj'.fresh hj'.inside hj'.inj he.pos
  h₁' h₂' he.horizontal he.vertical
 refine hon.mid_onPrime hr hn hl ?_ hp hd (fun _ h=>(mem_incident.mp (hs h)).2)
 simpa only[Motion.flow,eval_X,h₀] using hj'.values

theorem JetData.mobile_surface
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  (ht:Mobile (fun z=>d (j₀ z 3)) j₀ T)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6102441394/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨_,_,hend⟩:=Trace.coupled_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 rw[←load_incident]
 rcases ht W hW with ⟨Q,hQ,hQd,hQw,hQv⟩ | ⟨Q,hQ,hQd,hQw,hQ₃,hQv⟩ | ⟨z,hz,D,hm,hdz⟩
 · exact hj.smallEquation_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
    hQ hQd hQw hQv hu hi hb' hw' hq hU hu'
    ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd
 · exact hj.plane_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
    hQ hQd hQw hQ₃ hQv hu hi hb' hw' hq hU hu'
    ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd
 have hD:D∉P:=fun h=>hdz (by rw[←aeval_eq_eval];exact(mem_incident.mp hz).2 D h)
 have hcur:=hj.mobile_curve he hr (by omega) (by omega) (ht.sub hW)
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend (coeff_nonneg hd.le))
 refine hcur.discard (d:=2) (by positivity) Dp bot_le hp hd hD (hm.allowed he) ?_
 let S:=W.filter fun z=>eval (j₀ z) D≠0
 have hs:S⊆W:=filter_subset _ _
 obtain⟨M,h₀,h₁,h₂,hrM⟩:=hm.regular hj.aligned
 exact(hj.sub hs (le_refl 3)).local_reduced (M:=M) he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ h₁ h₂ hrM hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hp hd

end Aster71
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.mobile_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:Mobile (fun z=>g.d (y z 3)) y T)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine CoupledLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 126:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.mobile_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) (ht.sub hS) hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hj.mobile_curve hspeed g.rates (by omega) (by omega) (ht.sub hS) |>.restrict bot_le |>.mono ?_)
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)

theorem Incidence.mobile(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:Mobile (fun z=>g.d (y z 3)) y T)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.mobile_aux g hp hd ha hR hm h₀ hi hb hu ht
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem Incidence.mobile_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:Mobile (fun z=>g.d (y z 3)) y T)

  : T.card<coupledAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=coupledTable h₀ hu hb hindex
 have hn:0<coupledAllowance u:=by
  unfold coupledAllowance
  split<;>omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.mobile g prior (by simp) ha hR hm hn hi hb hu ht hs he

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}{Q:MvPolynomial Coord E}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
theorem Leading.not_mobile(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:95≤Raw.index H):
  ¬ Mobile (fun z=>g.d (jets z 3)) jets (hits f jets H):=by
 intro ht
 have hc:=a.incidence.mobile_table g (a.access_all g fit) a.box le_rfl hu
  a.active a.degree a.weight ht
 apply a.many.not_ge
 refine hc.le.trans ?_
 unfold coupledAllowance
 split<;>omega

theorem Leading.no_affine(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:95≤Raw.index H)
  (hd:Q.totalDegree≤292)(hw:WeightCap Fin.val 128 Q)
  (hi:3∈Q.vars)
  (hv:∀z∈hits f jets H,eval (jets z) Q=0):
  pderiv 3 (pderiv 3 Q)≠0:=by
 intro hzero
 apply a.not_mobile g fit hu
 exact Mobile.affine hd hw hi hzero (g.jets_at a.incidence.inside).aligned hv

theorem Leading.nonlinear(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hu:95≤Raw.index H):
  pderiv 3 (pderiv 3 (toE H))≠0:=
 a.no_affine g fit hu (a.incidence.degree.le.trans a.degree)
  (cap_equiv.mp (a.incidence.index.le.trans a.weight)) a.active a.incidence.vanishes

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {Q:MvPolynomial Coord E}{T S:Finset K}{y:K→ Coord→E}
 {d:Derivation ℤ E E}{U:K→E}
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
structure RigidSamples(d:Derivation ℤ E E) (y:K→ Coord→E) (S:Finset K):Prop where
 small:∀Q:MvPolynomial Coord E,Q.totalDegree≤146→ WeightCap Fin.val 65 Q →
  (∀z∈S,eval (y z) Q=0)→Q=0
 plane:∀Q:MvPolynomial Coord E,Q.totalDegree≤292→ WeightCap Fin.val 125 Q →
  3∉Q.vars→(∀z∈S,eval (y z) Q=0)→Q=0
 affine:∀Q:MvPolynomial Coord E,Q.totalDegree≤292→ WeightCap Fin.val 128 Q →
  3∈Q.vars→(∀z∈S,eval (y z) Q=0)→pderiv 3 (pderiv 3 Q)≠0
 fixed:∀z∈S, ¬ movingAt (fun i=>d (y i 3)) y S z


theorem CanMove.square(hd:Q.totalDegree≤146)(hw:WeightCap Fin.val 65 Q)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  CanMove (fun z=>d (y z 3)) y T (pderiv 3 Q*pderiv 3 Q):=by
 let B:= -dr d 1 (after 3) Q
 have h₀:=WeightCap.of_total hd
 have h₁:WeightCap (fun _=>1) 146 B:=
  (dr_cap d 1 (after 3) WeightCap.one (after_one 3) h₀).neg
 have h₂:WeightCap Fin.val 66 B:=
  (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg
 let P:=B*pderiv 3 (pderiv 3 Q)
 have hp₁:WeightCap (fun _=>1) 291 P:=
  (h₁.mul ((h₀.pd 3).pd 3)).mono Dp
 have hp₂:WeightCap Fin.val 126 P:=
  (h₂.mul ((hw.pd 3).pd 3)).mono Dp
 refine⟨?_,B*pderiv 3 Q,?_,P+P,?_,?_⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨((h₀.pd 3).mul (h₀.pd 3)).mono Dp,((hw.pd 3).mul (hw.pd 3)).mono Dp⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨(h₁.mul (h₀.pd 3)).mono Dp,(h₂.mul (hw.pd 3)).mono Dp⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨hp₁.add hp₁,hp₂.add hp₂⟩
 intro z hz
 have hsub (i:Coord) (hi':i≠3):eval (y z) (after 3 i)=d (y z i):=by
  have hh:=(hj z hz).trimmed i hi'
  rw[freeze_full] at hh
  exact hh
 have hc:=Implicit.correction d (after 3) Q 3 (y z) hsub (hv z hz)
 have hzero:eval (y z) (after 3 3)=0:=by simp[after]
 simp only[P,B,pderiv_mul,eval_add,eval_mul,map_neg,hc,hzero]
 constructor<;>ring

variable[CharP E 2130706433]

theorem Mobile.square(hn:Q≠0)(hd:Q.totalDegree≤146)
  (hw:WeightCap Fin.val 65 Q)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  Mobile (fun z=>d (y z 3)) y T:=by
 by_cases hi:3∈Q.vars
 · have hne:=active_partial (hd.trans_lt (by decide:146<2130706433)) hi
   have hb:=partial_degree _ hne
   apply Mobile.layer (CanMove.square hd hw hj hv)
   intro S hs
   refine Or.inl ⟨_,hne,by omega,hw.pd 3,?_⟩
   intro z hz
   have hm:=(mem_filter.mp (hs hz)).2
   rw[eval_mul] at hm
   exact(mul_self_eq_zero.mp hm)
 intro S hs
 exact Or.inr (Or.inl ⟨Q,hn,hd.trans Dp,hw.mono Dp,hi,
  fun i h=>hv i (hs h)⟩)


end Aster71.Layers
end
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers
open scoped Classical Pointwise
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {n m i j:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "Coord" => Fin 4
variable{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
 {r:MidRate}{l:ℕ}{κ₀:K →+* k}
 {T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 {U V:MvPolynomial Coord E}{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
/-- A prime component on which all local motions vanish. In the surface
case every curve still satisfies its bound, so Heavy.contains applies. -/
structure Bottleneck(H:MvPolynomial Coord E) (d:Derivation ℤ E E)
  (T:Finset K)(y:K→ Coord→E)(B:Box Coord)(l c:ℕ)
  (P:Ideal (MvPolynomial Coord E)):Prop where
 contains:H∈P
 prime:P.IsPrime
 rigid:RigidSamples d y (incident P T y)
 charge:
  (dim P=1∧ ¬ Cap (load P T y (fun _=>1)) 1 (((c+1:ℚ)/l)*coeff (B.chart E) P 1)) ∨
  (Heavy B P (incident P T y) y 291 126 l ((c+1:ℚ)/l) 49000 ∧
   ¬ Cap (load P T y (fun _=>1)) 2 ((6102441394/(l:ℚ)^2)*coeff (B.chart E) P 2))

theorem local_step(hj:∀z∈T,Aligned d (j₀ z) 3)(ht:¬ RigidSamples d j₀ T):
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤146∧WeightCap Fin.val 62 Q ∧
   ∀z∈T,eval (j₀ z) Q=0) ∨
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤292∧WeightCap Fin.val 125 Q ∧
   3∉Q.vars∧ ∀z∈T,eval (j₀ z) Q=0) ∨
  (∃z∈T,movingAt (fun i=>d (j₀ i 3)) j₀ T z):=by
 by_contra hn
 apply ht
 constructor
 · intro Q hd hw hv
   by_contra hh
   exact hn (Mobile.square hh hd hw hj hv T (Finset.Subset.refl _))
 · intro Q hd hw hi hv
   by_contra hh
   exact hn (Or.inr (Or.inl ⟨Q,hh,hd,hw,hi,hv⟩))
 · intro Q hd hw hi hv he
   exact hn (Mobile.affine hd hw hi he hj hv T (Finset.Subset.refl _))
 exact fun z hz h=>hn (Or.inr (Or.inr ⟨z,hz,h⟩))


theorem JetData.rigid_curve
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 291 126)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (ht:∀P, ¬ Bottleneck U d T j₀ B₀ l r.c P):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 by_cases hres:RigidSamples d j₀ W
 · by_contra hn'
   exact ht P ⟨hP (Ideal.mem_span_singleton_self U),hp,hres,Or.inl ⟨hd,hn'⟩⟩
 rw[←load_incident]
 rcases local_step hj.aligned hres with ⟨Q,hq,ha,hw,hv⟩ | ⟨Q,hq,ha,hw,h₃,hv⟩ | ⟨z,hz,D,hm,hdz⟩
 · exact hj.smallEquation_curve he hr hn hl hq ha hw hv P bot_le hp hd
 · exact hj.plane_curve he hr hn hl hq ha hw h₃ hv P bot_le hp hd
 have hD:D∉P:=fun h=>hdz (by rw[←aeval_eq_eval];exact(mem_incident.mp hz).2 D h)
 rw[add_div]
 apply discard_one hj.inj hp hd hD (hm.allowed he)
 let S:=W.filter fun z=>eval (j₀ z) D≠0
 have hs:S⊆W:=filter_subset _ _
 obtain⟨M,h₀,h₁,h₂,hrM⟩:=hm.regular hj.aligned
 have hj':=hj.sub hs (le_refl 3)
 have h₁':M.Small B₀.S 291:=by rw[he.first];exact h₁
 have h₂':M.Small B₀.T 126:=by rw[he.second];exact h₂
 have hon:=M.onCurve hrM (by rw[h₀];exact hj'.init)
  hj'.constant hj'.unit hj'.char hj'.fresh hj'.inside hj'.inj he.pos
  h₁' h₂' he.horizontal he.vertical
 refine hon.mid_onPrime hr hn hl ?_ hp hd (fun _ h=>(mem_incident.mp (hs h)).2)
 simpa only[Motion.flow,eval_X,h₀] using hj'.values

theorem JetData.rigid_surface
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  (ht:∀P, ¬ Bottleneck U d T j₀ B₀ l r.c P)
  (hu:Law U 3 b₀ w₀)
  (hi:3∈U.vars)(hb':b₀≤292)(hw':w₀≤128)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6102441394/(l:ℚ)^2):=by
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.coupled_costs (l:=l) hc hmax hr.charges.2.2.1
 intro P hP hp hd
 let W:=incident P T j₀
 have hW:W⊆T:=incident_sub
 have hj:=hjet.sub hW (le_refl 3)
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hcur:=((hjet.rigid_curve he hr (by omega) (by omega) ht).sub hW).restrict hP
 by_cases hres:RigidSamples d j₀ W
 · by_contra hbad
   apply ht P
   refine⟨hP (Ideal.mem_span_singleton_self U),hp,hres,Or.inr ⟨?_,hbad⟩⟩
   refine⟨hp,hd,fun _ hz=>(mem_incident.mp hz).2,he.pos,he.horizontal,
    he.vertical,by positivity,hcur,?_⟩
   intro hgood
   apply hbad
   rw[←load_incident]
   have hfee:6102323626/(l:ℚ)^2≤6102441394/(l:ℚ)^2:=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
   exact cap_mono hgood (fun _=>le_rfl)
    (mul_le_mul_of_nonneg_right (hcost.trans hfee) (coeff_nonneg hd.le))
 rw[←load_incident]
 rcases local_step hj.aligned hres with ⟨Q,hQ,hQd,hQw,hQv⟩ | ⟨Q,hQ,hQd,hQw,hQ₃,hQv⟩ | ⟨z,hz,D,hm,hdz⟩
 · exact hj.smallEquation_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
    hQ hQd hQw hQv hu hi hb' hw' hq hU hu'
    ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd
 · exact hj.plane_surface he hι hd' hchar hr hn hn' hmax hl h3 ha
    hQ hQd hQw hQ₃ hQv hu hi hb' hw' hq hU hu'
    ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW hz)⟩ P hP hp hd
 have hD:D∉P:=fun h=>hdz (by rw[←aeval_eq_eval];exact(mem_incident.mp hz).2 D h)
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend (coeff_nonneg hd.le))
 refine hcur.discard (d:=2) (by positivity) Dp le_rfl hp hd hD (hm.allowed he) ?_
 let S:=W.filter fun z=>eval (j₀ z) D≠0
 have hs:S⊆W:=filter_subset _ _
 obtain⟨M,h₀,h₁,h₂,hrM⟩:=hm.regular hj.aligned
 exact(hj.sub hs (le_refl 3)).local_reduced (M:=M) he hι hd' hchar hr hn hn' hmax hl h3 ha
  h₀ h₁ h₂ hrM hu hi hb' hw' hq hU hu'
  ⟨V,hV,hVd,hVw,hVk,fun z hz=>hVz z (hW (hs hz))⟩ P hP hp hd

end Aster71
end
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000


noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
section
def Unblocked(g:MidConcrete k f y)(H:MvPolynomial Coord E)(T:Finset K)
  (b u:ℕ):Prop:=
 ∀{B:Box Coord} {l:ℕ} {s:ℚ},CoupledGauge B b u l s →
  ∀P, ¬ Bottleneck H g.d T y B l g.rate.c P

theorem Incidence.unblocked_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:Unblocked g H T b u)
  (haux:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀x∈T,eval (y x) V=0)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=haux
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine CoupledLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hg e ho hw
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 291 126:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.rigid_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) (ht hg) hmodel.law hi hb hu h.prime hR hm
    ⟨V,hV,hdeg,hfw,hsf,hv⟩).sub hS
 · refine(hj.rigid_curve hspeed g.rates (by omega) (by omega) (ht hg) |>.sub hS |>.mono ?_)
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)

theorem Incidence.unblocked(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:Unblocked g H T b u)
  (hs:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (he:CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:292<2130706433)) hi
 have hh:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hp' (h.coprime hd) Dp hs
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hh.subset h.inside
 exact h.unblocked_aux g hp hd ha hR hm h₀ hi hb hu ht
  ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩ he

end
section
open Aster71.Tests
theorem Incidence.unblocked_table(h:Incidence f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:95≤u)
  (hi:3∈H.vars)(hb:b≤292)(hu:u≤128)
  (ht:Unblocked g H T b u)

  : T.card<coupledAllowance u:=by
 have hindex:=h.index_le
 obtain⟨hs,he⟩:=coupledTable h₀ hu hb hindex
 have hn:0<coupledAllowance u:=by
  unfold coupledAllowance
  split<;>omega
 have prior:Prior (1:MvPolynomial Coord E) f.labels y 144500 63000 0 0 0:=by
  exact Prior.none _ _ _ _ _
 exact h.unblocked g prior (by simp) ha hR hm hn hi hb hu ht hs he

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Leading.bottleneck(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (hu:95≤Raw.index H):
  ∃(B:Box Coord) (l:ℕ) (s:ℚ) (P:Ideal (MvPolynomial Coord E)),
   CoupledGauge B H.totalDegree (Raw.index H) l s ∧
    Bottleneck (toE H) g.d (hits f jets H) jets B l g.rate.c P:=by
 by_contra hn
 have ht:Unblocked g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=
  fun {B l s} hg P hp=>hn ⟨B,l,s,P,hg,hp⟩
 have hc:=a.incidence.unblocked_table g (a.access_all g fit) a.box le_rfl hu
  a.active a.degree a.weight ht
 apply a.many.not_ge
 refine hc.le.trans ?_
 unfold coupledAllowance
 split<;>omega

end Aster71.Contact.Entry
end
