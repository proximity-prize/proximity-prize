import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Scalar021
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open aaa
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
section
theorem Trace.tJS(h:Trace B₀ D T j₀ l s v₀ (Trace.tJO v₀))
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T v₀)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:=(Trace.tJP v₀).1
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[aaa.agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(Trace.tJO v₀) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.hOO hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<Trace.tJO v₀:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤Trace.tJO v₀ by exact_mod_cast hpay)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]
end
section
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
section
theorem Trace.tJR[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(amP:s≤196)(hrange:55≤v₀∧v₀<97)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)
  (ht:Tangent ((agF d R).differential d) G)
  (h₁:(agF d R).Small B₀.S s)(h₂:(agF d R).Small B₀.T v₀)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.tJH d G R U V L)
  (hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G):
  aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 ((Trace.tJO v₀)/(l:ℚ)):=by
 have hpos:0<Trace.tJO v₀:=lt_of_lt_of_le Dp (Trace.tJP v₀).1
 intro D hle hprime hdim
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 3)
 rw[←agp]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.tJO v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(agr.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.agI y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hbudget,hspan⟩:=Trace.tJQ hrange amP
 obtain⟨hc,hc'⟩:=h.tJK hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv
  (Trace.tJP v₀) hbudget hspan hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.tJS hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end
section
variable{b₀ w₀ w₁:ℕ}
section
theorem Trace.tJV[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(amP:s≤196)(hrange:55≤v₀∧v₀<97)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤229)(hw:w₀≤98)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:abo Fin.val 3284 V)
  {cut:Bool}(hcut:cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧abo Fin.val 110 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.tJM v₀ cut)/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have h₁:(agF d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.agv hb
 have h₂:(agF d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.tJ0 he (p:=2130706433) Dp Dp
  hLaw hb hw' hjet.aeW hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed Dp hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (af8 hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.tJZ hh.prime hh.dim_eq hR hR' ht he (hv.trans hs) hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hcut hU' hmem
 have hgd:affineDegree G≤1982000:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:229*7652≤1982000)
 have hpd:=aoT (hdeg.trans_lt (by decide:229<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.tJR hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' amP hrange hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (tJT v₀ cut (l:=l) hc hmax hr.af7.2.2.1.le).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hplus:0<Trace.tJO v₀:=lt_of_lt_of_le Dp (Trace.tJP v₀).1
 have hheavy:afQ B₀ G Y₀ j₀ s v₀ l ((Trace.tJO v₀)/(l:ℚ)) r.agK:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.agI z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)
end
section
theorem afR.tJU[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(amP:s≤196)(hrange:55≤v₀∧v₀<97)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤229)(hw':w₀≤98)(hq:Prime U)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)
  {cut:Bool}(haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧abo Fin.val 3284 V ∧
   (cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧abo Fin.val 110 V) ∧
   aeU k V∧ ∀z∈T,eval (j₀ z) V=0):
  aeR (B₀.aeX E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((Trace.tJN v₀ cut)/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩:=haux
 have hc':=hr.aay.2.2.2.1
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 obtain⟨ad3,_,hend⟩:=Trace.tJT v₀ cut (l:=l) hc hmax hr.af7.2.2.1.le
 intro P hP hprime hdim
 let W₀:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.aeX E) P 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=ago
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(agr.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←agp]
 have hdir:(Trace.tJM v₀ cut)/(l:ℚ)^2≤(Trace.tJN v₀ cut)/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (ad3.trans hdir) hm)
 have hh₀:afQ B₀ P W₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aeW (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hh₁:afQ B₀ P S₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.tJV (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' amP hrange
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.tJ1 hd' hU hu' (hu.agv.trans hb'))
  (hU.tJ1 hu' (hu.agv.trans hb')) hVk
end
end
end
end aaa
end
noncomputable section
namespace ce2.aeP
open aaa.aeP
open aaa.aae
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem Gate.aEz(h:Gate a w b u r t z n m s f κ ε τ σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)
  (hg:Gauge B b u l s)
  (ht:aCP B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<aD7 B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.aCQ ht hp hS hD (h.fit hg hτ he ht.agx) h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,aCu] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[aru,center,hg.volume_eq,hg.aDD] at h₁
 exact h₂.not_ge h₁
theorem aEj.aEz(h:aEj a w b u r t z n f σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},aB3 B H b u (aDT b u) (ajQ u) l →
   ∀e:J→ℕ,(∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
    B.aeS H S y e (f/(l:ℚ)^2) (117765/(l:ℚ))):False:=by
 obtain⟨B,l,m,s,κ,ε,τ,hm,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.aAQ (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).afN.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:aCP B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).adO) hsum,fun x _=>he x,hv,
   (hg.aDD _ _).le.trans ha'.cap⟩
 exact ha'.aEz hh hp hε hτ hm hg ht hS hn hS' hD
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 {R:MvPolynomial Coord (Polynomial k)}{p:ℕ}
theorem aFe(h:avX Fin.val n m R):
  avX Fin.val n m (pderiv 3 R):=by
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
theorem aFg(h:aeU k F):aeU k (pderiv 3 F):=by
 obtain⟨R,n,m,hs,hn,rfl⟩:=h
 exact⟨_,n,m,aFe hs,hn,pderiv_map⟩
theorem aEA[CharP E p](h:Prime H)(hd:pderiv 3 H≠0)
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
 exact afh hd (Ideal.mem_span_singleton.mpr hs)
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def aEs(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧abo Fin.val 3284 F∧aeU k F∧ ∀x∈T,F∈afE (y x) j
def aux(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧abo Fin.val 3284 F∧aeU k F∧ ∀x∈T,eval (y x) F=0
theorem aEs.lower(h:aEs k T y a (j+1) F):aEs k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>al0 _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem aEs.diff(h:aEs k T y a (j+1) F):aEs k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),aFg h.2.2.1,fun x hx=>aBG 3 (h.2.2.2 x hx)⟩
 exact acP (((abo.acJ h.1).pd _).mono (Nat.sub_le ..))
theorem aEs.extract(h:aEs k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  aux k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←afF]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (aEA hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem aCO.aEn(h:aCO T y a w a (aEs k T y a) σ)
  (hp:aB4 D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(aDE a w b u r t z a:ℚ)<σ):
  aux k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
theorem aux.subset(h:aux k T y a H)(hS:S⊆T):
  aux k S y a H:=by
 obtain⟨F,hF,h₁,h₂,h₂',h₃⟩:=h
 exact⟨F,hF,h₁,h₂,h₂',fun x hx=>h₃ x (hS hx)⟩
end
end ce2.aeP
end
noncomputable section
namespace ce2
open Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open aaa.aae
open ce2.aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def aFb(b u:ℚ)(s v:ℕ)(hit:Bool):=
 let w:=if hit then (3:ℕ) else 2
 (tJF s v:ℚ)*((6*u+6*w*b-11*u*w)*v+12*u*w*s)*v/36
theorem TypeCap.aEU{hit:Bool}
  (hc:TypeCap R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlist:∀ ⦃z⦄,z∈f.aaR→(f.g z).natDegree≤131071)
  (hr:r.Valid b.d)(hd:afT k d ι n)(h₀:aeU k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)(h2:hit=false→2∉R.vars)
  (hb:b₀≤y)(hdeg:y≤229)(hs:2*(y-1)≤ s)
  (hv:∀i:Coord,i∈R.vars→active R i→0< i.val→2*(u₀-i.val)+1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤aFb y u₀ s v₀ hit:=by
 obtain⟨i,hi,ha⟩:=hc.aB7
 have hi':=hc.aCK hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 have hpos:=hv i hi ha hi'
 let B₀:=aox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:af0 B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 let j:Coord:=if hit then 3 else 2
 have hij:i<j:=by
  unfold j
  split
  · exact h₃
  · rename_i hh
    have hne:i≠2:=by
     rintro rfl
     exact h2 (by cases hit<;>first | rfl | exact False.elim (hh rfl)) hi
    omega
 have hl:=(hc.model hR).tJD hj @hlist hr hd h₀ hi ha h₃ ht he hsp (by omega)
  (hv i hi ha hi') (by omega) hij
 refine hl.trans ?_
 change ((tJF s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 j.val≤_
 have hjv:j.val=(if hit then (3:ℕ) else 2):=by cases hit<;>rfl
 rw[hjv]
 unfold mixed aFb
 dsimp only
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 have hle:=mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ)))
  (Nat.cast_nonneg (tJF s v₀):(0:ℚ)≤_)
 cases hit<;>norm_num<;>linarith only[hle]
end aae
end ce2
end
noncomputable section
namespace ce2.aeP
open aaa.aeP
open aaa.aae
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def aES:ℚ:=108593493564593317213554324/47205
def aFf:ℚ:=39807622824859078509/47205
structure Setup(f:Family) (y:K→ Coord→E) where
 basis:f.Basis
 rate:aeQ
 afn:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:afR f ι base d y f.aaR 3 2130706433
 abd:aCO f.aaR y 148213 63000 148213 (fun _ _=>True) aES
structure Concrete(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends Setup f y where
 ggZ:∀{z},z∈f.aaR→(f.g z).natDegree≤131071
 aj4:base=algebraMap (Polynomial k) E Polynomial.X
 properties:afT k d ι 2130706433
 supply':aCO f.aaR y 7619 3284 7619 (aEs k f.aaR y 7619) aFf
structure Incidence(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop extends TypeCap H b u where
 inside:S⊆f.aaR
 nonempty:S.Nonempty
 afN:∀z∈S,eval (y z) H=0
structure Full(f:Family) (y:K→ Coord→E)
  (H:MvPolynomial Coord E)(b u:ℕ)(S:Finset K):Prop
  extends Incidence f y H b u S where
 active:3∈H.vars
 small:b≤229
theorem Concrete.afc(g:Concrete k f y)(hS:S⊆f.aaR):
  afR f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.aj4]
 exact g.jets.sub hS le_rfl
theorem Incidence.apx{hit:Bool}(h:Incidence f y H b u T)(g:Concrete k f y)
  (hpoly:ayJ k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(h2:hit=false→2∉H.vars)(hb:b≤ m)(hm:m≤229)
  (hw:v<2*(m-1))
  (hv:∀i:Coord,i∈H.vars→active H i→0< i.val→2*(u-i.val)+1≤v):
  (T.card:ℚ)≤ce2.aae.aFb m u (↑(2*(m-1):ℕ)) v hit:=
 ce2.aae.TypeCap.aEU h.toTypeCap (g.afc h.inside) (fun {_} hz=>g.ggZ hz) g.afn g.properties
  (hpoly.short hq (h.degree.le.trans (hb.trans (hm.trans (by decide:229≤251)))))
  h.nonempty h.afN hu h₀ h2 hb hm le_rfl hv hw
namespace Full
variable(h:Full f y H b u T)
include h
theorem low:3≤u:=h.mem_index h.active
theorem derivative:pderiv 3 H≠0:=
 aoT (h.degree.le.trans_lt (h.small.trans_lt (by decide:229<2130706433))) h.active
theorem unit(g:Setup f y)(hg:Gauge B b u l s):
  B.aeS H T y (fun _=>1) (117765^2/(l:ℚ)^2) (117765/(l:ℚ)):=
 let hb:=hg.band h.toTypeCap h.active
 let hj:=g.jets.sub h.inside le_rfl
 hb.aCF g.afn Dp hj
  (fun z hz=>by rw[afF,aeval_eq_eval];exact h.afN z hz)
  (by simpa using card_pos.mpr h.nonempty) (by positivity)
  ((hb.agv g.afn Dp hj).mono (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
end Full
end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def slice(b u a w:ℕ):ℚ:=
 (117765^2/720)*aC6 b u (ajL b u) a w
def discard(b u:ℕ):ℚ:=slice b u b u
theorem Gauge.convert(h:Gauge B b u l (ajL b u))(a w:ℕ):
  (117765^2/(l:ℚ)^2)*mixed B.a B.b b u a w=slice b u a w:=by
 rw[slice,←h.aDD,←aDN h.speed.pos]
 ring
namespace Full
variable(h:Full f y H b u T)
include h
theorem singular(g:Setup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤discard b u:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 exact((h.model hg.toRoom).aCb (h.unit g hg) h.derivative).trans_eq
  (Gauge.convert hg ..)
theorem intersection(g:Setup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ slice b u a w:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[←aCa hg.toStandard] at hG
 have he:=(h.model hg.toRoom).aCA (h.unit g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,Gauge.convert hg] at he
 exact he
theorem aE7(g:Setup f y)
  (hh:slice b u a w<((z:ℚ)+1)*((T.card:ℚ)-discard b u)):
  aB4 H f.aaR y a w b u z:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 apply aB4.aCt (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
 rw[Gauge.convert hg,Gauge.convert hg]
 exact hh
theorem aCm(g:Concrete k f y)(hF:aeU k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:aBn m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→aBR m v≤A):
  (T.card:ℚ)≤524000000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 let q:aaa.bhy:=
  ⟨f.r,f.g,f.aaR,f.many,f.mass,fun hz=>(g.ggZ hz).trans Dp,f.inj⟩
 obtain⟨L⟩:=q.basis
 obtain⟨r,hr⟩:=aaa.bjX.valid L.range
 have hp:aaa.afT k g.d g.ι 2130706433:=
  ⟨g.properties.inclusion,g.properties.deriv,g.properties.char,by decide,le_rfl⟩
 have hj:aaa.bj1 q g.ι (ν Polynomial.X) g.d y T 3 2130706433:=by
  have j:=g.afc h.inside
  exact⟨j.constant,j.unit,j.char,j.ae6,j.inside,j.values,j.init,j.aeW⟩
 have law:=(h.model hg.toRoom).law
 have hq:aaa.Law H 3 b (v+2):=⟨law.agv,law.index,law.upper⟩
 have small:aaa.tJJ k H:=by
  obtain⟨P,N,c,⟨hh,hm⟩,hl,he⟩:=hF
  refine⟨P,N,c,⟨?_,hm⟩,hl,he⟩
  intro u hu
  exact(Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide:131076≤132080)) _).trans (hh u hu)
 obtain⟨G,heq,hb⟩:=aaa.aBs hq hv hv' hw hy
 let p:=fun z=>eval (y z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (y z) G.law=0:=
  fun z hz=>heq.symm ▸ h.afN z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (y z) G.A≠0:=by
  intro z hz
  rw[←G.azc]
  exact(mem_filter.mp hz).2
 rw[←heq] at h₂ small
 have hh':G.a≠0→3≤v→aaa.aae.aBR m v≤A:=by
  rw[G.azc] at h₂
  exact h₂
 have bound:=aaa.Graph.tJL hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans Dp) (by omega) hh ha small h₁ hh'
 have hd:=h.singular g.toSetup
 rw[←heq] at hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add bound hd
end Full
end
section
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def aEk(b u r t z n:ℕ):=
 aEj 148213 63000 b u r t z n (117765^2) aES
def tJW(u:ℕ):ℕ:=
 if 30≤u∧u≤40 then tJI.ae6 (ajQ u) else 7732000000
theorem tJY(u:ℕ):0<(tJW u:ℚ):=by
 unfold tJW
 unfold tJI.ae6
 split_ifs<;>norm_num
theorem tJX(u:ℕ):
  Trace.tJN (ajQ u) false≤tJI.ae6 (ajQ u):=le_rfl
def aEf(b u r t z n:ℕ):=
 aEk b u r t z n ∨
  ((aDE 7619 3284 b u r t z 7619:ℚ)<aFf ∧
   aEj 148213 63000 b u r t z n (tJW u) aES)
theorem Incidence.coprime(h:Incidence f y H b u T)
  (hd:∀z∈T,eval (y z) D≠0):IsRelPrime D H:=by
 apply IsRelPrime.symm
 apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
 rintro ⟨G,rfl⟩
 obtain⟨z,hz⟩:=h.nonempty
 exact hd z hz (by rw[map_mul,h.afN z hz,zero_mul])
namespace Full
variable(h:Full f y H b u T)
include h
theorem plain(g:Setup f y)(hp:aB4 D f.aaR y 148213 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:aEk b u r t z n):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine aEj.aEz he g.abd hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.aCF g.afn Dp hj ho hw (by positivity)
  ((hb.agv g.afn Dp hj).mono (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)))
theorem aEm(g:Concrete k f y)(hp:aB4 D f.aaR y 148213 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:ayJ k m H)
  (hm:m≤1100000000)(hsmall:b≤99)(h₀:0<n)(he:aEf b u r t z n):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.plain g.toSetup hp hd ha h₀ he
 have hx:=aCO.aEn g.supply' (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine aEj.aEz he g.abd hp h.toTypeCap h.active h.derivative ha
  (tJY u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.afc (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.aCF g.afn Dp hj ho hw (tJY u).le ?_
 unfold tJW
 split
 · rename_i hu
   obtain⟨κ₀,hι⟩:=g.properties.inclusion
   have hn':=g.properties.length
   have hx':=g.afn.aay.2.2.1
   have hcap:=h.small
   refine(hj.tJU (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.afn
    (by omega) g.properties.upper g.afn.af6 hb.scale hb.auB
    (hb.speed.vertical.trans hb.agE.flat.le)
    (by unfold aDT ajQ;omega) (by unfold ajQ;omega) (by unfold aDT ajQ;omega)
    (by unfold aDT ajQ;omega) (by unfold ajQ;omega)
    hb.law hb.deg hb.aCo (by unfold aDT ajQ;omega) hb.active hcap (by omega) hb.prime hR hm
    ⟨F,hF,hdeg.trans Dp,hfw,(by simp),hsf,hv⟩).mono ?_
   exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (tJX u)) (by positivity)
 exact hb.solid g.afn g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end
end ce2.aeP
end
