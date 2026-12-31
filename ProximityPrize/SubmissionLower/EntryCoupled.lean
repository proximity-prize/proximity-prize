import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.EntryPulse
import ProximityPrize.SubmissionLower.Slateord7_3
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false


namespace Aster71.Trace
theorem coupled_costs{r:MidRate}{l:ℕ}(hc:r.c+1≤117768)(hm:r.surface≤75334)
  (hprod:(r.c+1)*r.surface+117768<7729500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤6102323626/(l:ℚ)^2 ∧
  (77989/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*(2207/l)≤6102323626/(l:ℚ)^2 ∧
  6102323626/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤6102441394/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117768:=by exact_mod_cast hc
 have hv:77989*(r.surface:ℚ)+2207*(r.c+1:ℚ)+117768≤6102441394:=by
  exact_mod_cast coupled_charge hc hm hprod
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · linarith only[hh]
 · linarith only[hv]
 · linarith only[hh]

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
section
theorem Trace.coupled_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l 291 126)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75334)(hl:l≤49584)(h3:3∣l)(ha:l*126≤B₀.a)
  (h₀:M.value=0)
  (hπ:Parallel d G M (scalarMotion d R))
  (hD:M.differential d M.D-M.D*M.R∈G)
  (hsmall:(scalarMotion d R).Small B₀.T 251)
  (hregS:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 126)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheckM:M.mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 (77989/(l:ℚ)):=by
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l 291 126 77989:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hregS y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.coupled_long hj h₀ hreg' h₁ h₂ hr (by omega) hmax hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheckM
 have hmD:M.D∉D:=fun hd=>(hreg y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ hd)
 have hsD:(scalarMotion d R).D∉D:=fun hd=>
  (hregS y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ hd)
 have htS:=hπ.tangent hprime hle hmD hc'
 obtain⟨hb,hx,_⟩:=hr.bounds
 have hsC:=(hπ.coupled_check hprime hle hmD hsD hc' hD (Aster71.scalar_rate d R)
  h₀ (fun i hi=>hchar i (by omega:i+1<2130706433)) b ι (ν Polynomial.X)
  (y:=r.x) (n:=n) (by omega) (by omega)).mp hc
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.coupled_closed hj (hle hR) hrd (fun z hz=>hregS z (hY hz)) hsmall htS hsC
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')

end
section
variable{b₀ w₀ w₁:ℕ}
section
theorem Trace.coupled_trim[CharP E 2130706433]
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
  Cap (load G T j₀ (fun _=>1)) 2 ((6102323626/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117768:=by have:=hr.tight;omega
 have hs₁:(scalarMotion d R).Small B₀.S 582:=by
  rw[he.first]
  exact hLaw.first (by decide) (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 251:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.coupled_implies_tangent he (p:=2130706433) (by decide) (by decide)
  hLaw (Motion.controlled h₁ h₂ hm) hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hπ:=hh.coupled_parallel he (by decide) h₁ hs₁ hm hreg'
 have hD:=hh.coupled_rate he (by decide) h₁ hm
 have hdm:M.D∉G:=by
  intro h'
  have hun:(1:MvPolynomial Coord E)∈G:=by
   refine hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by simp) ?_
   intro z hz
   exact False.elim ((hm z hz).unit (by rw[←aeval_eq_eval];exact hh.sites z hz _ h'))
  exact hh.prime.one_notMem hun
 have hds:(scalarMotion d R).D∉G:=hh.prime.mul_notMem hR' hR'
 have htS:=hπ.tangent hh.prime (le_refl G) hdm ht
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:CoupledStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l 291 126 R 49000:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,htS,h'⟩
  exact hstable.closed (by decide) hι hd' hchar hr hn hn' rfl hl h3 he.second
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
  (mul_le_mul_of_nonneg_right (coupled_costs (l:=l) hc hmax hr.charges.2.2.1).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hheavy:Heavy B₀ G Y₀ j₀ 291 126 l (77989/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheckM (hheavy.mid_singular hr (by omega) hj hreg₁ h₀ h₁ h₂)

end
section
theorem JetData.coupled_reduced[CharP E 2130706433]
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
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (6102441394/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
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
 have hdir:6102323626/(l:ℚ)^2≤6102441394/(l:ℚ)^2:=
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
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk hallow ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ 291 126 l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.coupled_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha h₀ h₁ h₂ (fun z hz=>hMotion z (hW (hS hz)))
  hh₁ hq hbase hi hu hb' hw' hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.coupled_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.coupled_short hu' (hu.ordinary.trans hb')) hVk

end
end
end Aster71
end
