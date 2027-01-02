import ProximityPrize.SubmissionLower.FixedShiftFinal19
import ProximityPrize.SubmissionLower.FrontUse16v19
import ProximityPrize.SubmissionLower.ClaimNarrow19
import ProximityPrize.SubmissionLower.FixedManySpot19
import ProximityPrize.SubmissionLower.FixedManyStackOne19
import ProximityPrize.SubmissionLower.FixedShiftPair19
import ProximityPrize.SubmissionLower.FixedPair19
import ProximityPrize.SubmissionLower.OrchardAdvance19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 600000000
set_option maxRecDepth 38000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
namespace aaa.aeP
def gi9:=gyX ++ gSb
end aaa.aeP
end
section
namespace aaa.aeP.gjC
open Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
theorem stack(p:gjC D H b u m see)(hh:2≤D.card)(wide:Bool):
  ∃A∈gSb,A.covers wide D H b u m see:=by
 classical
 by_cases h:∃i∈D,25≤u i
 · have hk:Flag D u true:=⟨fun _=>h,fun _=>rfl⟩
   refine hPK.hPB p hh hk ?_ wide
   intro hs
   obtain⟨h₁,h₂,h₃,h₄⟩:=hs.2.2.2.2.2.2.2.1 rfl
   exact⟨h₁,h₃,h₂,h₄⟩
 have hk:Flag D u false:=⟨by simp,fun ha=>(h ha).elim⟩
 refine hPH.hPB p hh hk ?_ wide
 intro hs
 exact⟨hs.1,hs.2.2.1,hs.2.1,hs.2.2.2.1⟩
theorem hPw(p:gjC D H b u m see)(wide:Bool):
  ∃A∈gi8,A.covers wide D H b u m see:=by
 have h₀:=card_pos.mpr p.prev
 by_cases h:D.card=1
 · obtain⟨A,ha,hc⟩:=p.hPL h wide
   exact⟨A,List.mem_append.mpr (Or.inl ha),hc⟩
 obtain⟨A,ha,hc⟩:=p.stack (by omega) wide
 exact⟨A,List.mem_append.mpr (Or.inr ha),hc⟩
theorem hPA(p:gjC D H b u m see)(wide:Bool):
  ∃A∈gi9,A.covers wide D H b u m see:=by
 have h₀:=card_pos.mpr p.prev
 by_cases h:D.card=1
 · obtain⟨A,ha,hc⟩:=p.single h wide
   exact⟨A,List.mem_append.mpr (Or.inl ha),hc⟩
 obtain⟨A,ha,hc⟩:=p.stack (by omega) wide
 exact⟨A,List.mem_append.mpr (Or.inr ha),hc⟩
end aaa.aeP.gjC
end
section
set_option backward.isDefEq.respectTransparency false
/- Adapted from PlaneCurve.  A linear top equation bounds the reduced surface
degree by 335.  At degree at least 40000, the intermediate section therefore
needs 4000 derivatives when the test degree is 400000. -/
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem pIO{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤335)(hm:a≤1*m)(hb:40000≤b)
  (hv:25≤v)(hr:75000≤r)(hx:b≤120000*a):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 refine⟨400000,min m 4000,32000,4000,by omega,by omega,by decide,
  min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 right
 refine⟨by omega,?_⟩
 rcases le_total m 4000 with h|h
 · rw[min_eq_left h];push_cast;linarith
 rw[min_eq_right h];push_cast;linarith
theorem pIN[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤1)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤335)
  (hz:40000≤affineDegree P)(hv:25≤v)(hfee:75000≤r)
  (hx:affineDegree P≤120000*affineDegree I)
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤1*p.totalDegree:=by
  apply(pID hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  pIO (affineDegree_pos hi.ne_top) ha hbound hz hv hfee hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (pIC hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
section PlaneCurve
set_option backward.isDefEq.respectTransparency false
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.pIK{budget:ℕ}(h:Trace B₀ D T j₀ l s v₀ budget)(hfee:77270≤budget)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (htop:MvPolynomial.X 3∈D)(hlaw:R∈D)(hsep:pderiv 2 R∉D)
  (hreg:∀z∈T,(f3u d R).Regular d (j₀ z))
  (hsp:(f3u d R).Small B₀.T v₀)
  (htan:Tangent ((f3u d R).differential d) D)
  (hsing:(f3u d R).bpv d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((f3u d R).bpv d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (f3u d R).D≠0:=by
  have h₀:φ (pderiv 2 R)≠0:=hsep
  simpa only[f3u,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[f3A,map_mul])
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
  exact_mod_cast (show T.card*l≤budget from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:dP4 φ b ι (ν Polynomial.X) (f3u d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (f3u d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply agw
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.agI z hz _ htop)
    rw[offset,hx,map_zero,sub_zero]
    exact hA htop
  exact he i (g.orbit.f3x i (by omega))
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.f3z hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv htop hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) htop ?_ hS hA (hV z hz)
  simp
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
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
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hc:(135:ℚ)≤budget:=by exact_mod_cast (show 135≤budget by omega)
 linarith only[mul_le_mul_of_nonneg_right hc (show 0≤L*(w:ℚ) by positivity)]
end aaa
end
end PlaneCurve
section PlaneTrace
set_option backward.isDefEq.respectTransparency false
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.pIL[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ 77270)
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75541)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤668)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤335)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤1)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.bpv d b ι u n r.x∉G):
  M.bpv d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.bpv d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.bpv _ _ _ _ h' hn,h₂.bpv _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 generalize hδ:(18880:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:1729*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75541*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:af1 (M.differential d) D (1729*t) H:=
  h.agJ hfee ht' (by omega) (hjet.bpv hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.agM (hreg z hz).acz _) hc.deriv
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.pIE hc hz (hv.trans hs) hv (by decide) (by omega) hjet.values
 by_cases hmid:affineDegree D≤120000*affineDegree G
 · exact h.pIN hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hv (by decide) hmid hs
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤1729*t*120000:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((1729*t*120000:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((1729*t:ℕ):ℚ)*(120000*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
theorem Trace.pIM[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤668)
  (hp:G.IsPrime)(hd:dim G=2)(htop:MvPolynomial.X 3∈G)
  (ht:Tangent ((f3u d R).differential d) G)
  (h₁:(f3u d R).Small B₀.S s)(h₂:(f3u d R).Small B₀.T v₀)
  (hreg:∀z∈T,(f3u d R).Regular d (j₀ z))
  (hR:R∈G)(hpR:Prime R)(hdeg:R.totalDegree≤335)
  (hRk:aeU k R)(hact:active R 2)(hneq:∀z∈T,eval (j₀ z) (pderiv 2 R)≠0)
  (hcheck:(f3u d R).bpv d b ι (ν Polynomial.X) n r.x∉G):
  aeR (B₀.aeX E) G T j₀ (fun _=>1) 1 (77270/(l:ℚ)):=by
 have ho:MvPolynomial.X 3∉Ideal.span {R}:=aae.aCv hpR (hact.silent (by decide))
 have hg:affineDegree G≤335:=by
  refine(Trace.bpu hd hpR hR ho htop).trans ?_
  rw[totalDegree_X,Nat.cast_one,mul_one]
  exact_mod_cast (show R.totalDegree≤335 by omega)
 intro D hle hprime hdim
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 2)
 rw[←agp]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ 77270:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(agr.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hrd:pderiv 2 R∉D:=fun h'=>hneq y (hY hy)
  (by rw[←aeval_eq_eval];exact h.agI y hy _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hpd:pderiv 3 (MvPolynomial.X (R:=E) 3:MvPolynomial Coord E)∉G:=by
  rw[pderiv_X_self]
  exact hp.one_notMem
 obtain⟨hc,hc'⟩:=h.pIL hj rfl hreg' h₁ h₂ hr (by omega) hr.af6 hs hv hs' hl hp hd hg hle
  ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
 refine h.pIK (by decide) hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
  ⟨R,hle hR,hact,fun z hz=>hneq _ (hY hz)⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck'
 have hju:=hgen _ (hle hR) hRk
 have hjv:=hgen _ (hle htop) (Plane.f3B k)
 have hjdim:=axv hpR hju ho hjv
 by_contra! hdim'
 have hj2:dim J=2:=by omega
 have hjg:J≤G:=by
  intro F hF
  obtain⟨n',q,hq₂,he⟩:=Trace.pIv (A:=1) (Z₀:=0) (by simp[active]) (by simp[active]) F
  have hshift (I:Ideal (MvPolynomial Coord E)) (hI:MvPolynomial.X 3∈I):q-F∈I:=by
   apply Ideal.Quotient.eq.mp
   simpa using he I (by simpa using hI)
  have hm:=Plane.bpj hjp hj2 hjv hpR hju hact (show q∈J from by
   simpa using J.add_mem (hshift J hjv) hF) hq₂
  have hqg:q∈G:=(Ideal.span_singleton_le_iff_mem _).mpr hR hm
  simpa using G.sub_mem hqg (hshift G htop)
 exact hcheck (hjg hcheck')
end aaa
end
end PlaneTrace
end
section
set_option backward.isDefEq.respectTransparency false
/- The frozen-coordinate and incidence reductions follow EntryPlane and
MinorPlane19. On a regular sheet PlateCurve19 reduces the curve charge
to 77270. The fixed price also pays for the discarded singular points. -/
section f3k
section
noncomputable section
namespace aaa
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def pI0(s v:ℕ):ℕ:=
 5853100000
theorem pI1(s v:ℕ):0<pI0 s v:=by
 unfold pI0
 decide
theorem pI4(hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hr:r.Valid b.d)(hd:afT k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hsp:v₀≤ s∧25≤v₀∧s≤668)(hdeg:b₀≤335)(hR:aeU k R):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((pI0 s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 have hx:=hr.aay.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/6
 let A:=(5852900000:ℚ)/6^2
 have hc':(r.c:ℚ)+1≤118040:=by exact_mod_cast (show r.c+1≤118040 by have:=hr.anE;omega)
 have ha':C₀*(49584/6)≤A:=by
  unfold A C₀
  linarith only[hc']
 have hent:A+C₀*(1/6)≤(pI0 s v₀:ℚ)/6^2:=by
  unfold pI0 A C₀
  push_cast
  linarith only[hc']
 have hdirect:A≤(pI0 s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.aeX E) P 2
 have hm₀:0≤M:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=ago
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(agr.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.boq hl hvar (by omega:b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←agp]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:afQ B₀ P U j₀ s v₀ 6 C₀ 49584:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.avy _) (t:=1) Dp
  · rw[totalDegree_X];omega
  intro z hu
  rw[afF,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  afh (aoT (hl.agv.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ h' (acB ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':afQ B₀ P S j₀ s v₀ 6 C₀ 49584:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':=h.sub hS le_rfl
  have hreg (z:K) (hu:z∈S):(f3u d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:an8 2 (j₀ z)=j₀ z:=by
    funext i
    unfold an8
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aeW z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(f3u d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.agv hb
  have h₂:(f3u d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have amP:6*v₀≤B₀.a:=hs.vertical.trans hm.agE.flat.le
  have hneq:(f3u d R).bpv d b ι (ν Polynomial.X) n r.x∉P:=by
   intro hsing
   have hg:f3j P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index Dp
    Dp hs.second ?_ hs.vertical hR
    (af8 hbase hR hm.prime (aCv hm.prime (ha.silent Dp)) h₃
     (Or.inl (Plane.f3B k)))
   intro i
   rw[hs.first,mul_one]
   exact amP
  apply hneq
  have hc₂:=Trace.pIM hj' hs hι hd.deriv hd.char hr (by omega) hd.upper Dp
   Dp amP hsp.1 hsp.2.1 hsp.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
   (hm.law.agv.trans hdeg) hR ha (fun z hz=>(mem_filter.mp hz).2) hneq
  have hm':(77270/(6:ℚ))*(r.agK/6)≤A:=by
   unfold A
   linarith only[show(r.agK:ℚ)≤75541 by exact_mod_cast hr.af6]
  have agl:afQ B₀ P S j₀ s v₀ 6 (77270/(6:ℚ)) r.agK:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
    by norm_num,hc₂,fun h₀=>h' (af5 h₀ (fun _=>le_rfl)
     (mul_le_mul_of_nonneg_right hm' hm₀))⟩
  exact agl.ajH hr (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC Dp le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact af5 he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)
theorem Model.pI5
  (hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:afT k d ι n)(hR:aeU k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hsp:v₀≤ s∧25≤v₀∧s≤668)(hdeg:b₀≤335):
  (T.card:ℚ)≤((pI0 s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have hn:=hd.length
 have h₀:=aCl hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hc:=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.aeS R T (an8 i₀ ∘ j₀) (fun _=>1)
   (((pI0 s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.agE.toStandard,?_,?_,?_,?_,by have:=pI1 s v₀;positivity,by positivity⟩
  · intro z hz
    rw[afF,aeval_eq_eval,Function.comp_apply,aoh (aca.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact pI4 hm h₀ hr hd hvar ha hi
     (by intro z _ i hi';simp[an8,hi'.not_ge]) hs hb hw hsp hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.boq hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.azZ,hs.first,hs.second]
  exact⟨abo.var _,abo.var _⟩
 have hh:=hm.aCA hscene (aCv hm.prime (ha.silent hi)) hf
 simpa[an8,hi.not_ge] using hh
end aae
end aaa
end
end
end f3k
noncomputable section
namespace aaa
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
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def pIZ(b u:ℚ)(s v:ℕ):=
 (pI0 s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4
theorem TypeCap.pI2
  (hc:TypeCap R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:afT k d ι n)(h₀:aeU k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)
  (hb:b₀≤y)(hdeg:y≤335)(hs:2*(y-1)≤ s)
  (hv:2*u₀-1≤v₀)(hw:v₀<s)(hst:25≤v₀)(hsu:s≤668):
  (T.card:ℚ)≤pIZ y u₀ s v₀:=by
 obtain⟨i,hi,ha⟩:=hc.aB7
 have hi':=hc.aCK hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 let B₀:=aox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:af0 B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 have hl:=(hc.model hR).pI5 hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) ⟨hw.le,hst,hsu⟩ (by omega)
 refine hl.trans ?_
 change ((pI0 s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3≤_
 unfold mixed pIZ
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 linarith only[mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (pI0 s v₀):(0:ℚ)≤_)]
end aae
end aaa
end
noncomputable section
namespace aaa.aeP
section
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
theorem Incidence.pI3(h:Incidence f y H b u T)(g:bGa k f y)
  (hpoly:ayJ k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(hb:b≤ m)(hm:m≤335)(hst:13≤u)
  (hw:2*u-1<2*(m-1)):
  (T.card:ℚ)≤pIZ m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)):=
 h.toTypeCap.pI2 (g.afc h.inside) g.afn g.properties
  (hpoly.f3r hq (h.degree.le.trans (hb.trans (hm.trans Dp))))
  h.nonempty h.afN hu h₀ hb hm le_rfl le_rfl hw (by omega) (by omega)
end
section
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H:MvPolynomial Coord E}{b u m n:ℕ}
 {f:Family}{T:Finset K}{y:K→ Coord→E}
/-- Cost at the factor's own degree, as in Piece18. -/
def pIQ(b u:ℕ):=
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 nco (5853100000*((2*m-u)*v^2+2*u*v*(2*s-v))) (4*dNi)
theorem pIQ.sound(b u:ℕ):
  pIZ (max b (u+1):ℕ) u (2*(max b (u+1)-1)) (2*u-1) ≤
   ((dNi*pIQ b u:ℕ):ℚ):=by
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 have h₁:u≤2*m:=by unfold m;omega
 have h₂:v≤2*s:=by unfold v s m;omega
 have hx:5853100000*((2*m-u)*v^2+2*u*v*(2*s-v))≤4*dNi*pIQ b u:=
  nco.mul _ _ Dp
 have hx':=(Nat.cast_le (α:=ℚ)).mpr hx
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂] at hx'
 push_cast at hx'
 rw[Nat.cast_mul]
 change pIZ m u s v≤_
 unfold pIZ pI0
 rw[Nat.cast_ofNat]
 linarith only[hx']
theorem Incidence.pIY(h:Incidence f y H b u T)(g:bGa k f y)
  (hp:ayJ k m H)(hm:m≤1100000000)(hu:13≤u)
  (hi:3∉H.vars)(hb:b≤335)(hw:u≤145):
  T.card≤dNi*pIQ b u:=by
 have ht:=h.pI3 g hp hm (by omega) hi (le_max_left b (u+1)) (by omega) hu (by omega)
 exact Nat.cast_le.mp (ht.trans (pIQ.sound ..))
def pIP(b u:ℕ):=if 13≤u then pIQ b u else ncl b u
theorem pIP.le(b u:ℕ):pIP b u≤ncl b u:=by
 unfold pIP
 split
 · unfold pIQ ncl nco
   exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide:5853100000≤7770000000)) _) _)
 exact le_rfl
theorem Incidence.pIU(h:Incidence f y H b u T)(g:bGa k f y)
  (hp:ayJ k m H)(hm:m≤1100000000)(hu:0<u)
  (hi:3∉H.vars)(hb:b≤335)(hw:u≤145):
  T.card≤dNi*pIP b u:=by
 unfold pIP
 split
 · exact h.pIY g hp hm (by assumption) hi hb hw
 exact h.ndt g hp hm hu hi hb hw
end
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aae bo9
variable{b u n:ℕ}
private def pIR(b u:ℚ):=
 (2*b-u)*(2*u-1)^2+2*u*(2*u-1)*(4*(b-1)-(2*u-1))
private def slope(b u:ℚ):=12*u*(2*b-u)-15*b-4*u+5
private theorem atEnd{m x y:ℚ}(hm:147≤ m)(hx:2≤x)(hy:x≤y)
  (hy':y≤145):pIR m x≤x*slope m y:=by
 have h₁:=mul_nonneg (by linarith:0≤ m) (sub_nonneg.mpr hx)
 have h₂:=mul_nonneg (sub_nonneg.mpr hy) (show 0≤24*m-12*(x+y)-4 by linarith)
 have h₃:=mul_nonneg (by linarith:0≤x) h₂
 unfold pIR slope
 linarith only[h₁,h₃]
private theorem line{m x y:ℚ}(hm:147≤ m)(hx:2≤x)(hy:x≤y)
  (hy':y≤145)(he:58531*y*slope m y≤40000000*(114*m+979*y)):
  58531*pIR m x≤40000000*(114*m+979*x):=by
 have hf:=atEnd hm hx hy hy'
 have h₀:=mul_nonneg (sub_nonneg.mpr hy) (by linarith:0≤ m)
 apply le_of_mul_le_mul_left _ (show 0<y by linarith)
 linarith only[mul_le_mul_of_nonneg_left he (show 0≤x by linarith),
  mul_le_mul_of_nonneg_left hf (show 0≤y by linarith),h₀]
private theorem pIS(hu:13≤u)(hb:u+1≤b)
  (h:58531*pIR b u≤40000000*(n:ℚ)):pIP b u≤n:=by
 rw[pIP,if_pos hu,pIQ,max_eq_left hb]
 let s:=2*(b-1)
 let v:=2*u-1
 have h₁:u≤2*b:=by omega
 have h₂:v≤2*s:=by unfold v s;omega
 have h₃:1≤b:=by omega
 have h₄:1≤2*u:=by omega
 have hx:5853100000*((2*b-u)*v^2+2*u*v*(2*s-v))≤4*dNi*n:=by
  apply(Nat.cast_le (α:=ℚ)).mp
  rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂]
  unfold s v dNi
  push_cast [Nat.cast_sub h₃,Nat.cast_sub h₄]
  unfold pIR at h
  linarith only[h]
 change nco (5853100000*((2*b-u)*v^2+2*u*v*(2*s-v))) (4*dNi)≤n
 unfold nco
 have hp:0<4*dNi:=by decide
 rw[←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by decide:0<4*dNi),Nat.succ_mul n,mul_comm n]
 omega
theorem pIP.corner(hu:0<u)(hw:u≤145)(hb:b≤335)
  (h:nGu b u<pIP b u):315≤b∧135≤u:=by
 have hp:=h.trans_le (pIP.le b u)
 have h₀:13≤u:=by
  by_contra! h'
  have hh:=ncl.two (b:=b) hu hw (by omega)
  unfold nGu at hp
  omega
 have h₁:147≤b:=by
  by_contra! h'
  exact hp.not_ge (nFs.nFA hu hw (by omega) (by omega))
 have hm:147≤(b:ℚ):=by exact_mod_cast h₁
 have hm':(b:ℚ)≤335:=by exact_mod_cast hb
 have hx:2≤(u:ℚ):=by exact_mod_cast (show 2≤u by omega)
 have hy:(u:ℚ)≤145:=by exact_mod_cast hw
 have hb₀:pIP b u≤1400*u:=by
  apply pIS h₀ (by omega)
  have he:58531*slope b 145≤40000000*1400:=by unfold slope;linarith only[hm']
  push_cast
  linarith only[atEnd hm hx hy le_rfl,mul_le_mul_of_nonneg_right he (show(0:ℚ)≤u by positivity)]
 by_contra hbad
 have hb₁:pIP b u≤114*b+979*u:=by
  apply pIS h₀ (by omega)
  push_cast
  by_cases hc:b≤314
  · apply line hm hx hy le_rfl
    unfold slope
    linarith only[show(b:ℚ)≤314 by exact_mod_cast hc]
  apply line hm hx (show(u:ℚ)≤134 by exact_mod_cast (show u≤134 by omega)) (by norm_num)
  unfold slope
  linarith only[hm']
 unfold nGu at h
 omega
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
open adI ProximityPrize.Benchmark abk.asb adI.nFt
open aaq Raw
variable{E:Type} [Field E][Infinite E][CharP E primeK]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{j:K→J→E}{H:Poly E}
  {wide:Bool}{base:bGa k f j}{I:Finset (Poly E)}
private theorem pIX:∀r:Fin 21, ∀z:Fin 11,
  pIP (335-r.val) (145-z.val)+1250*r.val+7200*z.val≤254309:=by
 decide+kernel
theorem pIW{b u x y d:ℕ}(hb:315≤b)(hu:135≤u)
  (hx:x+b≤335)(hy:y+u≤145):
  pIP b u+(1250*x+7200*y)<target (x+b) (y+u) d:=by
 have hh:pIP b u+1250*(335-b)+7200*(145-u)≤254309:=by
  have:=pIX ⟨335-b,by omega⟩ ⟨145-u,by omega⟩
  dsimp only at this
  rwa[show 335-(335-b)=b by omega,show 145-(145-u)=u by omega] at this
 unfold target
 dsimp only
 split_ifs<;>omega
private theorem pIT:
  (region f.aaR j I).card≤ ∑A∈I,(gWq f.aaR j A).card:=by
 apply le_trans _ (card_biUnion_le (s:=I) (t:=fun A=>gWq f.aaR j A))
 apply card_le_card
 intro x hx
 obtain⟨ht,A,hA,he⟩:=nGj.mp hx
 exact mem_biUnion.mpr ⟨A,hA,mem_filter.mpr ⟨ht,he⟩⟩
namespace Branch
variable(p:Branch base I wide)
include p
theorem pIV(hh:H∈I)(hi:3∉H.vars):
  315≤H.totalDegree∧135≤ idx H ∧
  (gWq f.aaR j H).card≤dNi*pIP H.totalDegree (idx H):=by
 obtain⟨_,hu,hb⟩:=p.atoms H hh
 obtain⟨ha,hw⟩:=p.cap hh
 have hc:=(p.full hh).pIU base hb (by decide) hu hi ha hw
 have hg:=(p.toShort.floor p.toBundle hh).trans_le hc
 have he:=pIP.corner hu hw ha (Nat.lt_of_mul_lt_mul_left hg)
 exact⟨he.1,he.2,hc⟩
theorem nKB{limit:ℕ→ℕ→ℕ}
  (hl:∀{b u},b≤20→u≤10→3≤u→u≤3*b→limit b u≤1250*b+7200*u)
  (hc:∀A∈I,3∈A.vars→ A.totalDegree≤20→idx A≤10 →
   (gWq f.aaR j A).card≤dNi*limit A.totalDegree (idx A))
  (hh:H∈I):3∈H.vars:=by
 by_contra hi
 obtain⟨h₁,h₂,hH⟩:=p.pIV hh hi
 obtain⟨hb,hu,_⟩:=unpair (singleton_subset_iff.mpr hh)
 simp only[sdiff_singleton_eq_erase,nFu,kYI,sum_singleton] at hb hu
 have hw:=p.degree
 have ht:=p.order
 unfold nFu at hw
 unfold kYI at ht
 have cost (A) (hA:A∈I.erase H):(gWq f.aaR j A).card ≤
   dNi*(1250*A.totalDegree+7200*idx A):=by
  have ha:=(mem_erase.mp hA).2
  have h₃:=single_le_sum (f:=fun P:Poly E=>P.totalDegree) (fun _ _=>Nat.zero_le _) hA
  have h₄:=single_le_sum (f:=fun P:Poly E=>idx P) (fun _ _=>Nat.zero_le _) hA
  have hx:A.totalDegree≤20:=by omega
  have hy:idx A≤10:=by omega
  have hz:3∈A.vars:=by
   by_contra hh'
   have:=(p.pIV ha hh').1
   omega
  exact(hc A ha hz hx hy).trans (Nat.mul_le_mul_left _ (hl hx hy (p.data ha hz).low (aCn _)))
 have hs:=sum_le_sum cost
 rw[←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hs
 have hp:=p.aaS.trans (pIT (I:=I) (f:=f) (j:=j))
 have ht₀:=(hp.trans_eq (sum_erase_add I (fun A=>(gWq f.aaR j A).card) hh).symm)
 have ho:=ht₀.trans (add_le_add hs hH)
 rw[add_comm (dNi*_) (dNi*_),←Nat.mul_add] at ho
 have he:=Nat.le_of_mul_le_mul_left ho (by decide:0<dNi)
 rw[hb] at hw
 rw[hu] at ht
 have hp':=pIW (d:=ati I) h₁ h₂ hw ht
 have hm:nFy I:=by
  refine⟨H,hh,?_⟩
  by_contra hn
  have:=(dLY.small hn (by omega) (aCn H)).1
  omega
 rw[asW,if_pos hm] at he
 unfold nFu kYI at he
 rw[hb,hu] at he
 exact hp'.not_ge he
end Branch
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.aeP
private theorem pI6:∀b:Fin 21, ∀u:Fin 11,3≤u.val→u.val≤3*b.val →
  dLT b.val u.val≤1250*b.val+7200*u.val:=by decide+kernel
theorem dLT.narrow{b u:ℕ}(hb:b≤20)(hu:u≤10)(hl:3≤u)
  (he:u≤3*b):dLT b u≤1250*b+7200*u:=
 pI6 ⟨b,by omega⟩ ⟨u,by omega⟩ hl he
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq Raw
variable{wide:Bool}{base:bGa k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:ahI k}{W:Finset (ahI k)}
open aap
local notation "jets" => ajD E ρ f
variable{env:bGa k f (ajD E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:ahI k}
namespace nFU
variable(p:nFU E ρ f F₀ env I wide)
include p
theorem nKD(cb:dNj)(hh:H∈I)(h:aaa.bo9.minor H):
  (gWq f.aaR jets H).card≤dNi*dLT H.totalDegree (idx H):=by
 have hi:=(p.data hh h.1).low
 obtain⟨hm,hu⟩:=dLY.small h.2 hi (aCn _)
 obtain⟨q,hq,hp⟩:=dNk cb ⟨hi,aCn _,hm,hu⟩ h.2
 exact(p.narrow hh h.1 h.2 hp).trans (Nat.mul_le_mul_left _ hq)
theorem nKC(cb:dNj)(hs:¬nFx I)(hh:H∈I):
  aaa.bo9.minor H:=by
 have hi:3∈H.vars:=p.nKB (limit:=dLT) dLT.narrow
  (fun A ha hm _ _=>p.nKD cb ha ⟨hm,fun h=>hs ⟨A,ha,hm,h⟩⟩) hh
 exact⟨hi,fun h=>hs ⟨H,hh,hi,h⟩⟩
end nFU
end aaa.bo9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.giX
open aaq Finset
open scoped Classical
variable{α:Type*} [DecidableEq α]{P R D H S:Finset α}{b u:α→ℕ}{m n:α→ℚ}
 {see:α→Bool}{wide:Bool}
def simple(R:Finset α)(b u:α→ℕ)(m:α→ℚ):=
 ∀i∈R,m i≤(gjc 200 1500 (b i) (u i):ℚ)
def gate(b u:ℕ):ℚ:= ↑(giF*(200*b+1500*u+7000))
structure gjw(R H:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 sub:H⊆R
 nonempty:H.Nonempty
 size:H.card≤2
 start:∀i∈H,(gjc 200 1500 (b i) (u i):ℚ)< m i∧25≤u i
 asH:H.card=2→ ∃i∈H,m i≤gate (b i) (u i)
 adu:simple (R \ H) b u m
structure gjv(R D H:Finset α) (b u:α→ℕ) (m:α→ℚ) (see:α→Bool):Prop where
 sub:D⊆R
 prev:D.Nonempty
 gjx:H⊆R \ D
 size:H.card≤1
 start:∀i∈D,(gjc 200 1500 (b i) (u i):ℚ)< m i
 high:∀i∈D,25≤u i→see i=true∧H.Nonempty ∧
   (D.card=1→ gate (b i) (u i)≤ m i)
 keep:∀i∈H,(gjc 200 1500 (b i) (u i):ℚ)< m i∧25≤u i
 adu:simple ((R \ D) \ H) b u m
/-- If two exceptional factors have high order, choose any one without a witness first. -/
theorem cut
  (blind:∀i∈R,25≤u i→see i≠true →
   ∀a∈R,25≤u a→a≠i→see a=true):
  simple R b u m∨(∃H,gjw R H b u m)∨(∃D H,gjv R D H b u m see):=by
 let A:=R.filter fun i=>(gjc 200 1500 (b i) (u i):ℚ)< m i
 have hit {i} (hi:i∈A):=(mem_filter.mp hi).2
 have sub:A⊆R:=filter_subset ..
 have tiny:simple (R \ A) b u m:=by
  intro i hi
  exact le_of_not_gt fun h=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
 by_cases ha:A.Nonempty
 · right
   by_cases hh:∃i∈A,25≤u i
   · have pick:∃i∈A,25≤u i∧ ∀a∈A,25≤u a→a≠i→see a=true:=by
      by_cases hn:∃i∈A,25≤u i∧see i≠true
      · obtain⟨i,hi,hu,hs⟩:=hn
        exact⟨i,hi,hu,fun a h=>blind i (sub hi) hu hs a (sub h)⟩
      obtain⟨i,hi,hu⟩:=hh
      exact⟨i,hi,hu,fun a h hv _=>by_contra fun h₀=>hn ⟨a,h,hv,h₀⟩⟩
     obtain⟨i,hi,hu,hs⟩:=pick
     let D:=A.erase i
     have key {a} (h:a∈D):a≠i∧a∈A:=mem_erase.mp h
     have split {a} (h:a∈A):a=i∨a∈D:=
      or_iff_not_imp_left.mpr fun h₀=>mem_erase.mpr ⟨h₀,h⟩
     by_cases hd:D.Nonempty
     · by_cases gap:∀a∈D,25≤u a→D.card=1→ gate (b a) (u a)≤ m a
       · right
         refine⟨D,{i},(erase_subset _ _).trans sub,hd,?_,by simp,?_,?_,?_,?_⟩
         · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨sub hi,notMem_erase _ _⟩)
         · exact fun a h=>hit (key h).2
         · exact fun a h hv=>⟨hs a (key h).2 hv (key h).1,singleton_nonempty _,gap _ h hv⟩
         · simpa only[mem_singleton,forall_eq] using And.intro (hit hi) hu
         · intro a h
           obtain⟨h₁,h₂⟩:=mem_sdiff.mp h
           obtain⟨h₃,h₄⟩:=mem_sdiff.mp h₁
           exact tiny _ (mem_sdiff.mpr ⟨h₃,fun h'=>h₄ ((split h').resolve_left
            (fun h₅=>h₂ (mem_singleton.mpr h₅)))⟩)
       · left
         push Not at gap
         obtain⟨a,ha',hv,hcard,hgap⟩:=gap
         have hd':D={a}:=by
          obtain⟨x,hx⟩:=card_eq_one.mp hcard
          rw[hx,mem_singleton] at ha'
          rw[hx,ha']
         have hx:A.card=2:=by
          change (A.erase i).card=1 at hcard
          rw[card_erase_of_mem hi] at hcard
          omega
         refine⟨A,sub,ha,hx.le,?_,fun _=>⟨a,(key ha').2,hgap.le⟩,tiny⟩
         intro x h
         refine⟨hit h,?_⟩
         rcases split h with rfl|h'
         · exact hu
         · rw[hd',mem_singleton] at h'
           exact h' ▸ hv
     · left
       have he:A={i}:=eq_singleton_iff_unique_mem.mpr ⟨hi,fun a h=>
        (split h).resolve_right fun h'=>hd ⟨a,h'⟩⟩
       refine⟨A,sub,ha,by simp[he],?_,by simp[he],tiny⟩
       rw[he]
       exact fun a h=>by rw[mem_singleton.mp h];exact⟨hit hi,hu⟩
   · right
     refine⟨A,∅,sub,ha,empty_subset _,by simp,fun _ h=>hit h,?_,by simp,?_⟩
     · exact fun i hi hu=>(hh ⟨i,hi,hu⟩).elim
     · rwa[sdiff_empty]
 · left
   rwa[not_nonempty_iff_eq_empty.mp ha,sdiff_empty] at tiny
end aaa.aeP.giX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.giX
open aaq Finset
open scoped Classical
variable{α:Type*} [DecidableEq α]{P R D H S:Finset α}{b u:α→ℕ}{m n:α→ℚ}
 {see:α→Bool}{wide:Bool}
/-- The numerical tables enter only through these six tariffs. -/
structure gi6(α:Type*) (wide:Bool):Prop where
 one:∀{j g c v t t'} {S:Finset α} {b u m},gi0 j g c v t t' S b u m →
  gjn wide j g c v t t' S b u m
 gjl:∀{j g c v d w t t' z} {S:Finset α} {b u m},
  gi1 j g c v d w t t' z S b u m→ gjb wide j g c v d w t t' z S b u m
 pair:∀{j g c v t t'} {H S:Finset α} {b u m},gi7 j g c v t t' H S b u m →
  gjm wide j g c v t t' H S b u m
 gjh:∀{I H S:Finset α} {b u m},gi3 I H S b u m →
  gjd wide I H S b u m
 aef:∀{j g t} {D H S:Finset α} {b u m see},
  gi5 j g t D H S b u m see →
  (∃A∈gi8,A.covers wide D H b u m see) →
  gjj wide j g t D H S b u m see
 shared:∀{P D H S:Finset α} {b u m see},
  gi4 P D H S b u m see →
  (∃A∈gi9,A.covers wide D H b u m see) →
  gji wide P D H S b u m see
/-- Totals valid for either distribution of the sample points. -/
structure Profile(P R:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 main:P.Nonempty
 deg:(∑i∈P,b i)+(∑i∈R,b i)≤335
 ord:(∑i∈P,u i)+(∑i∈R,u i)≤145
 diff:(∑i∈P,(u i-b i))+(∑i∈R,(u i-b i))≤81
 first:∀i∈P,gi2 (b i) (u i) (m i)
 adu:∀i∈R,Frugal19 (b i) (u i) (m i)
 agx:∀i∈R,m i≤((giF*dLT (b i) (u i):ℕ):ℚ)
 mass:((giF*gjk ((∑i∈P,b i)+∑i∈R,b i)
  ((∑i∈P,u i)+∑i∈R,u i)
  ((∑i∈P,(u i-b i))+∑i∈R,(u i-b i)):ℕ):ℚ) ≤
   (∑i∈P,m i)+∑i∈R,m i
theorem Profile.high(p:Profile P R b u m){i:α}(hi:i∈R)
  (st:(gjc 200 1500 (b i) (u i):ℚ)< m i)(hu:25≤u i):
  b i≤33∧m i≤((giF*gja (b i) (u i):ℕ):ℚ):=by
 have hf:giY (b i) (u i) (m i):=⟨p.adu i hi,st,p.agx i hi⟩
 obtain⟨hb,hq⟩:=dLT.high hf.valid.2.2.2 hu
 exact⟨hb,by rw[←hq];exact hf.top⟩
theorem gjg{A:Type*} [AddCommMonoid A](f:α→ A)(h:H⊆R):
  (∑i∈H,f i)+(∑i∈R \ H,f i)= ∑i∈R,f i:=by
 rw[add_comm,sum_sdiff h]
theorem gje{A:Type*} [AddCommMonoid A](f:α→ A)(h:H⊆R)
  (a:A):a+(∑i∈H,f i)+(∑i∈R \ H,f i)=a+∑i∈R,f i:=by
 rw[add_assoc,gjg f h]
theorem gjf{A:Type*} [AddCommMonoid A](f:α→ A)(h:H⊆R \ D)
  (hd:D⊆R)(a:A):
  a+(∑i∈H,f i)+(∑i∈(R \ D) \ H,f i)+(∑i∈D,f i)=a+∑i∈R,f i:=by
 rw[gje f h,add_assoc,sum_sdiff hd]
end aaa.aeP.giX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.giX
open aaq Finset
open scoped Classical
variable{α:Type*} [DecidableEq α]{P R D H S:Finset α}{b u:α→ℕ}{m n:α→ℚ}
 {see:α→Bool}{wide:Bool}
theorem Profile.direct(p:Profile P R b u m)(d:gjw R H b u m)(tab:gi6 α wide):
  gjd wide P H (R \ H) b u m:=by
 have hb:=(gje b d.sub _).le.trans p.deg
 have hu:=(gje u d.sub _).le.trans p.ord
 have hd:=(gje (fun i=>u i-b i) d.sub _).le.trans p.diff
 have mass:((giF*gjk ((∑i∈P,b i)+(∑i∈H,b i)+∑i∈R \ H,b i)
   ((∑i∈P,u i)+(∑i∈H,u i)+∑i∈R \ H,u i)
   ((∑i∈P,(u i-b i))+(∑i∈H,(u i-b i))+∑i∈R \ H,(u i-b i)):ℕ):ℚ) ≤
   (∑i∈P,m i)+(∑i∈H,m i)+∑i∈R \ H,m i:=by
  rw[gje b d.sub,gje u d.sub,gje (fun i=>u i-b i) d.sub,
   gje m d.sub]
  exact p.mass
 have first:=p.first
 have high (i) (hi:i∈H):Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
   (gjc 200 1500 (b i) (u i):ℚ)≤ m i ∧
   m i≤((giF*gja (b i) (u i):ℕ):ℚ):=by
  obtain⟨hr,hg⟩:=d.start i hi
  obtain⟨hx,hy⟩:=p.high (d.sub hi) hr hg
  exact⟨p.adu _ (d.sub hi),hx,hg,hr.le,hy⟩
 have extra (i) (hi:i∈R \ H):=And.intro (p.adu i (mem_sdiff.mp hi).1) (d.adu i hi)
 by_cases many:3≤P.card
 · exact tab.gjh ⟨hb,hu,hd,many,first,d.nonempty,d.size,high,d.asH,extra,mass⟩
 by_cases two:P.card=2
 · obtain⟨i,a,hne,rfl⟩:=Finset.card_eq_two.mp two
   have hx:i∉({a}:Finset α):=by simpa only[mem_singleton] using hne
   simp only[sum_insert hx,sum_singleton] at hb hu hd mass
   obtain⟨μ,ν,ρ,σ,hq,hi,ha,hH,hS⟩:=tab.pair (H:=H) (S:=R \ H) (b:=b) (u:=u) (m:=m)
    ⟨hb,hu,hd,first i (mem_insert_self ..),first a (mem_insert_of_mem (mem_singleton_self _)),
     d.nonempty,d.size,high,d.asH,extra,mass⟩
   refine⟨fun x=>if x=i then μ else ν,ρ,σ,?_,?_,?_,?_⟩
   · simpa only[sum_insert hx,sum_singleton,ite_true,if_neg hne.symm,add_assoc] using hq
   · intro x hh
     rcases mem_insert.mp hh with rfl|h
     · simpa only[sum_insert hx,sum_singleton,ite_true] using hi
     · rw[mem_singleton.mp h]
       simpa only[sum_insert hx,sum_singleton,if_neg hne.symm] using ha
   · simpa only[sum_insert hx,sum_singleton] using hH
   · simpa only[sum_insert hx,sum_singleton] using hS
 have card:=Finset.card_pos.mpr p.main
 obtain⟨i,rfl⟩:=Finset.card_eq_one.mp (show P.card=1 by omega)
 have hi:=first i (mem_singleton_self _)
 by_cases ht:H.card=2
 · obtain⟨a,ha,low⟩:=d.asH ht
   obtain⟨j,hj⟩:=Finset.card_eq_one.mp
    (show(H.erase a).card=1 by rw[card_erase_of_mem ha,ht])
   have hj':j∈H.erase a:=hj.symm ▸ mem_singleton_self j
   have hne:=(mem_erase.mp hj').1
   have he:H={j,a}:=by rw[pair_comm,←hj,insert_erase ha]
   have hx:j∉({a}:Finset α):=by simpa only[mem_singleton] using hne
   obtain⟨hr,hc,hg,hm,hcap⟩:=high j (mem_erase.mp hj').2
   obtain⟨hr',hc',hg',hm',_⟩:=high a ha
   subst H
   simp only[sum_singleton,sum_insert hx,←add_assoc] at hb hu hd mass
   obtain⟨μ,ν,κ,ρ,hq,hi',hj'',ha',hS⟩:=tab.gjl (S:=R \ {j,a}) (b:=b) (u:=u) (m:=m)
    ⟨hb,hu,hd,hi,hr,hc,hg,hm,hcap,hr',hc',hg',hm',low,extra,mass⟩
   refine⟨fun _=>μ,fun x=>if x=j then ν else κ,ρ,?_,?_,?_,?_⟩
   · simpa only[sum_insert hx,sum_singleton,ite_true,if_neg hne.symm,←add_assoc] using hq
   · simpa only[sum_insert hx,sum_singleton,←add_assoc,mem_singleton,forall_eq] using hi'
   · intro x hh
     rcases mem_insert.mp hh with rfl|h
     · simpa only[sum_insert hx,sum_singleton,←add_assoc,ite_true] using hj''
     · rw[mem_singleton.mp h]
       simpa only[sum_insert hx,sum_singleton,←add_assoc,if_neg hne.symm] using ha'
   · simpa only[sum_insert hx,sum_singleton,←add_assoc] using hS
 have hH:=Finset.card_pos.mpr d.nonempty
 have hH':=d.size
 obtain⟨a,rfl⟩:=Finset.card_eq_one.mp (show H.card=1 by omega)
 obtain⟨hr,hc,hg,hm,hcap⟩:=high a (mem_singleton_self _)
 simp only[sum_singleton] at hb hu hd mass
 obtain⟨μ,ν,ρ,hq,hi',ha',hS⟩:=tab.one (S:=R \ {a}) (b:=b) (u:=u) (m:=m)
  ⟨hb,hu,hd,hi,hr,hc,hg,hm,hcap,extra,mass⟩
 refine⟨fun _=>μ,fun _=>ν,ρ,?_,?_,?_,?_⟩
 · simpa only[sum_singleton] using hq
 · simpa only[sum_singleton,mem_singleton,forall_eq] using hi'
 · simpa only[sum_singleton,mem_singleton,forall_eq] using ha'
 · simpa only[sum_singleton] using hS
end aaa.aeP.giX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.giX
open aaq Finset
open scoped Classical
variable{α:Type*} [DecidableEq α]{P R D H S:Finset α}{b u:α→ℕ}{m n:α→ℚ}
 {see:α→Bool}{wide:Bool}
def gjE(α:Type*)(wide:Bool)(dQN:List gjB):Prop:=
 ∀(D H:Finset α) (b u:α→ℕ) (m:α→ℚ) (see:α→Bool),
  gjC D H b u m see→ ∃A∈dQN,A.covers wide D H b u m see
structure gjD(D R:Finset α) (b u:α→ℕ) (m n:α→ℚ):Prop where
 gjF:∀i∈D,m i≤n i
 lowers:∀i∈R \ D,n i≤ m i
 bio:(∑i∈D,n i)≤((giF*gjk (∑i∈D,b i) (∑i∈D,u i)
   (∑i∈D,(u i-b i)):ℕ):ℚ)
theorem Profile.shift(p:Profile P R b u m)(q:Profile P R b u n)
  (d:gjv R D H b u m see)(v:gjD D R b u m n)(tab:gi6 α wide)
  (f₁:gjE α wide gi8)(f₂:gjE α wide gi9):
  gji wide P D H ((R \ D) \ H) b u n see:=by
 have hb:=(gjf b d.gjx d.sub _).le.trans q.deg
 have hu:=(gjf u d.gjx d.sub _).le.trans q.ord
 have hd:=(gjf (fun i=>u i-b i) d.gjx d.sub _).le.trans q.diff
 let S:=(R \ D) \ H
 have mass:((giF*gjk
   ((∑i∈P,b i)+(∑i∈H,b i)+(∑i∈S,b i)+∑i∈D,b i)
   ((∑i∈P,u i)+(∑i∈H,u i)+(∑i∈S,u i)+∑i∈D,u i)
   ((∑i∈P,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))+∑i∈D,(u i-b i)):ℕ):ℚ) ≤
   (∑i∈P,n i)+(∑i∈H,n i)+(∑i∈S,n i)+∑i∈D,n i:=by
  unfold S
  rw[gjf b d.gjx d.sub,gjf u d.gjx d.sub,
   gjf (fun i=>u i-b i) d.gjx d.sub,gjf n d.gjx d.sub]
  exact q.mass
 have first:=q.first
 have leading (i) (hi:i∈D):giY (b i) (u i) (n i):=
  ⟨q.adu _ (d.sub hi),(d.start i hi).trans_le (v.gjF i hi),q.agx _ (d.sub hi)⟩
 have people (i) (hi:i∈D):=
  And.intro (leading i hi).toFrugal19 (And.intro (leading i hi).start (leading i hi).top)
 have high (i) (hi:i∈D) (hg:25≤u i):
   see i=true∧H.Nonempty∧(D.card=1→ gate (b i) (u i)≤n i):=
  let x:=d.high i hi hg
  ⟨x.1,x.2.1,fun he=>(x.2.2 he).trans (v.gjF i hi)⟩
 have second (i) (hi:i∈H):Frugal19 (b i) (u i) (n i)∧b i≤33∧25≤u i ∧
   n i≤((giF*gja (b i) (u i):ℕ):ℚ):=by
  have hr:=d.gjx hi
  have hu:=(mem_sdiff.mp hr).1
  obtain⟨ht,hg⟩:=d.keep i hi
  obtain⟨hx,hy⟩:=p.high hu ht hg
  exact⟨q.adu _ hu,hx,hg,(v.lowers _ hr).trans hy⟩
 have extra (i) (hi:i∈S):=And.intro (q.adu i (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
  ((v.lowers _ (mem_sdiff.mp hi).1).trans (d.adu i hi))
 have fg:gjC D H b u n see:=by
  obtain⟨a,ha⟩:=p.main
  have ht:=p.first _ ha
  have hb₀:=ht.aaS.trans (single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) ha)
  have hu₀:=ht.us.trans (single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) ha)
  refine⟨d.prev,by omega,by omega,by omega,leading,high,v.bio,?_⟩
  rintro ⟨a,ha⟩
  obtain⟨ht,_,h₀,_⟩:=second a ha
  have hb₁:=single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) ha
  have hu₁:=h₀.trans (single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) ha)
  have hw:=ht.ux
  constructor<;>omega
 by_cases hm:2≤P.card
 · exact tab.shared ⟨d.prev,d.size,hb,hu,hd,hm,first,people,high,second,extra,v.bio,mass⟩
    (f₂ _ _ _ _ _ _ fg)
 have hc:=Finset.card_pos.mpr p.main
 obtain⟨i,rfl⟩:=Finset.card_eq_one.mp (show P.card=1 by omega)
 simp only[sum_singleton] at hb hu hd mass
 obtain⟨μ,η,ν,ξ,hq,hi,hH,hS,hD⟩:=tab.aef (S:=S)
  ⟨d.prev,d.size,hb,hu,hd,first i (mem_singleton_self _),people,high,second,extra,v.bio,mass⟩
  (f₁ _ _ _ _ _ _ fg)
 refine⟨fun _=>μ,η,ν,ξ,?_,?_,?_,?_,hD⟩
 · simpa only[sum_singleton] using hq
 · simpa only[sum_singleton,mem_singleton,forall_eq] using hi
 · simpa only[sum_singleton] using hH
 · simpa only[sum_singleton] using hS
end aaa.aeP.giX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.giX
open aaq Finset
open scoped Classical
variable{α:Type*} [DecidableEq α]{P R D H S:Finset α}{b u:α→ℕ}{m n:α→ℚ}
 {see:α→Bool}{wide:Bool}
variable{I:Finset α}
theorem collect{L:α→ℚ→ Prop}{x y:α→ℚ}(sub:H⊆R)
  (hx:∀i∈H,L i (x i))(hy:∀i∈R \ H,L i (y i)):
  ∃z:α→ℚ,(∑i∈R,z i)=(∑i∈H,x i)+(∑i∈R \ H,y i) ∧
   ∀i∈R,L i (z i):=by
 let z:=fun i=>if i∈H then x i else y i
 refine⟨z,?_,?_⟩
 · rw[←gjg z sub]
   exact congrArg₂ (·+·) (sum_congr rfl fun i h=>if_pos h)
    (sum_congr rfl fun i h=>if_neg (mem_sdiff.mp h).2)
 intro i hi
 by_cases h:i∈H
 · rw[show z i=x i from if_pos h]
   exact hx i h
 rw[show z i=y i from if_neg h]
 exact hy i (mem_sdiff.mpr ⟨hi,h⟩)
theorem gjp(sub:H⊆R)
  (h:gjd wide P H (R \ H) b u m):gju wide P R b u m:=by
 unfold gjd at h
 dsimp only at h
 rw[gje b sub,gje u sub] at h
 obtain⟨μ,η,ν,hq,hP,hH,hS⟩:=h
 obtain⟨ρ,he,hr⟩:=collect (L:=fun i a=>giE wide (b i) (u i)
  ((∑i∈P,b i)+∑i∈R,b i) ((∑i∈P,u i)+∑i∈R,u i) 0 0 (m i) a) sub hH hS
 exact⟨μ,ρ,by rw[he,←add_assoc];exact hq,hP,hr⟩
theorem gjq(B U F G:ℕ):
  dLX 144500 63000 B U F G 0=dLX 144500 63000 (B+F) (U+G) 0 0 0:=by
 simp only[dLX,gjo,Nat.min_zero,Nat.zero_min,aRY,aRH,headI,zero_mul,
  Nat.sub_zero,add_zero,ite_true,Nat.zero_le,aae.aRt]
def aKV(wide:Bool)(see:α→Bool)(D J:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:= ∑i∈J,b i
 let U:= ∑i∈J,u i
 let F:= ∑i∈D,b i
 let G:= ∑i∈D,u i
 ∃x y:α→ℚ,
  (dLX 144500 63000 B U F G 0:ℚ)+(∑i∈J,y i)+(∑i∈D,x i)≤gjs ∧
  (∀i∈D,gjr wide (see i) (b i) (u i) F G 0 0 (m i) (x i)) ∧
  (∀i∈J,gjr wide (see i) (b i) (u i) B U F G (m i) (y i))
theorem gjt(sub:R⊆I)(hd:D⊆R)(hh:H⊆R \ D)
  (h:gji wide (I \ R) D H ((R \ D) \ H) b u m see):
  aKV wide see D (I \ D) b u m:=by
 have hs:R \ D⊆I \ D:=sdiff_subset_sdiff sub (Subset.refl _)
 have he:(I \ D) \ (R \ D)=I \ R:=by
  ext i
  simp only[mem_sdiff]
  exact⟨fun x=>⟨x.1.1,fun h₀=>x.2 ⟨h₀,x.1.2⟩⟩,fun x=>
   ⟨⟨x.1,fun h₀=>x.2 (hd h₀)⟩,fun h₀=>x.2 h₀.1⟩⟩
 have total (f:α→ℕ):
   (∑i∈I \ R,f i)+(∑i∈H,f i)+∑i∈(R \ D) \ H,f i= ∑i∈I \ D,f i:=by
  rw[gje f hh, ←he,sum_sdiff hs]
 unfold gji at h
 dsimp only at h
 rw[total b,total u] at h
 obtain⟨μ,η,ν,ξ,hq,hP,hH,hS,hD⟩:=h
 let L:=fun i a=>giE wide (b i) (u i) (∑i∈I \ D,b i) (∑i∈I \ D,u i)
  (∑i∈D,b i) (∑i∈D,u i) (m i) a
 obtain⟨ρ,hr,fr⟩:=collect (L:=L) hh hH hS
 obtain⟨τ,ht,ft⟩:=collect (L:=L) (x:=ρ) (y:=μ) hs fr (by rw[he];exact hP)
 refine⟨ξ,τ,?_,hD,fun i hi=>(ft i hi).witness _⟩
 rw[gjq,ht,he,hr,add_comm ((∑i∈H,η i)+_),←add_assoc,←add_assoc]
 exact hq
end aaa.aeP.giX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
section
local notation "h" => gwS.fork false
local notation "v" => gwS.fork true
local notation "t" => gwS.pay
local notation "o" => gwS.skip
private def gxE:gwS:=
 (h (h (v o (h (v o (t 655606848721638445315404249686357907460)) (v (t 261384773673704693388) (t 176078211441318010056)))) (v (h (v (h o (v o (h o (v o (t 464875638451996237448))))) (h (v o (h (v o (t 191625951138565398540)) (v (h (v (h o (v o (h (t 165110883950675927048) (t 166263550780841271304)))) (t 212965073657357966476)) (v (h (v o (t 168569356681528680456)) (v o (t 211811916857206676616))) (t 218729130462374337672))) (t 206036829068158148620)))) (v (h (v (h (t 253872659825382138892) (t 261370696219251024396)) (t 155884697577847398924)) (v (t 278087659737868182028) (t 163378001262372594184))) (h (v (h (v (h (v (t 208929736928216161416) (t 216423352186923162760)) (v (t 211811740660426316936) (t 219305372136933694600))) (t 226799257325809671304)) (v (h (v (t 214693804453473459336) (t 222187449124123516040)) (t 179521451955354705928)) (t 232563384911903956104))) (h (t 213530155017799114764) (t 246398160117752437896))) (v (h (v (t 184709340615669358600) (t 240633554656302996616)) (v (t 237175121095561321608) (t 246397872870271196296))) (t 230823399518525693960)))))) (v (h (v o (t 222171160967871144972)) (v o (t 233122055987030336520))) (h (v (h (v (t 287310237652260463112) (t 525982360833245158536)) (v (t 511571155386548198536) (t 535781442518343556232))) (h (v (h (v (t 244668830637412883592) (t 254468072026613292168)) (v (t 251009489894327491720) (t 260808774714247552136))) (h (t 270032268934361095304) (t 244661970649587654152))) (v (h (v (t 552498219944573344904) (t 268302554899738041480)) (v (t 558262479746972392584) o)) (h (t 285019700799889939592) o)))) (v (h (v (t 520217297287654579336) (t 546157104527663406216)) (v (t 528863654280774425736) (t 556532941909129698440))) (h (v (h (t 572673785386690321544) o) o) o))))) (h (v (t 163397997387182218380) (t 528014475706062246314852503390386787840)) (v (t 494284010700761439372) o)))) (h (v (h (v (h (v o (t 500618185451013741704)) (v o (t 516181395271962369160))) (h (v (h (v (t 538086428320600071304) o) o) o) o)) o) o) o))
private def gxF:gwS:=
 (v (t 495412475500407726664) (t 555371770358790790728))
private def gxG:gwS:=
 (v (t 212379920030908816904) (t 150704786282168622600))
private theorem gxU:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨0,0,335,72⟩:=
 gxp.dLS ⟨9464997,102614672,44833,1196683687,0,78434,1357507⟩ gxE gxF gxG Kq
private def gxH:gwS:=
 (v (v (h (v o (h o (v o (h o (t 550193622407452957836))))) (v (h o (v (h o (v o o)) (h (v (h o (t 245806076821912035340)) (t 167412969515444805644)) (v (t 268287379994979246088) (t 182404658688863936008))))) (h (v (h o (v (h o (t 201425866388967857676)) (t 244082369553887632908))) (t 444132226791499406476)) (v (h (v (t 226212932581758770700) (t 568056555356583468040)) (t 584197004796570541068)) (t 471803163960420047496))))) (h (v (h (v (h (v o (t 260809137967635668620)) (v (t 255043509822689615500) (t 275223958607279201416))) (t 466614797703923179208)) (t 485639725325481188556)) (t 453365428052333109004)) (t 484493497095209261836))) (v (t 539266088706681477421) o))
private def gxI:gwS:=
 (v (h (v (t 283830458586447291464) (t 462554109125408464968)) (v (t 271737204794234774088) (t 244661575100185255432))) (h (t 483316304015956320329) (t 530593606497160633352)))
private def gxJ:gwS:=
 (t 150129212975546834960)
private theorem gxW:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨0,73,167,145⟩:=
 gxp.dLS ⟨1705211,12591966,3853,207384507,-35102942,421978,1258750⟩ gxH gxI gxJ Kq
private def gxK:gwS:=
 (h (v (h (v o (h (v o (h (v (t 256773451181395910284) (t 285596483299007635084)) (v (t 276373140124339969676) (t 150137229924758232712)))) (v (h (v o (t 552497865079258357388)) (v (h o (t 543274534411538439820)) (t 566332946499168181896))) (t 169160498659899809420)))) (v (h (v (h o (v o (h o (v o (t 472946002397682835080))))) (h (v o (h o (v (t 182400846822875537932) (t 536933275645765852812)))) (v (h (t 163379073836221211148) (t 174331747453301334540)) (t 234285234556737822732)))) (v (t 241194523161523364876) (h (v (t 195660625139063038476) (t 588818433175390067852)) (v (t 559419013697893571720) (t 456240832926496922764))))) (h (v (h (t 445285068308763745932) (t 463731201328740474508)) (t 533995297192581206449727277764422014976)) (v (t 497169442711044365452) (t 531754610786400771208))))) (h (v (t 462013312127881583884) (t 455681480982927677708)) (v (t 623715862511677005161202780787603544068) (t 518717123248804972554554163168093607428)))) (v (h (v (h (v (t 275205554302955693064) (t 458536926982542106636)) (v (t 455069903216724911112) (t 500049167292545703052))) (h (t 566342200399255739532) (t 449331488111313492620))) (v (h (v (t 536339041157060305992) (t 528874355688265063052)) (v (t 468347138605595269768) (t 555389302617041574540))) (h (v (t 447023539674269588108) o) o))) (h (v (t 668909523411936012721574889640489588228) o) o)))
private def gxL:gwS:=
 (v (h (t 554201040893326762568) (t 529421776147564307016)) (t 574394518612491476552))
private def gxM:gwS:=
 (v (t 221025705554871361544) (t 157621756485039136776))
private theorem gxY:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨168,73,335,109⟩:=
 gxp.dLS ⟨4984559,36105692,15415,534233656,0,179739,1987254⟩ gxK gxL gxM Kq
private def gxN:gwS:=
 (v (h (v (h o (v (h o (v o (h o (v (h o (v o (t 246381186961297678344))) (h (t 157612688262874505228) (t 165106612759300546572)))))) (h (v (h o (v o (h o (t 220447230082321161740)))) (h (t 559418629004023601804) (t 576712325953892883084))) (v (h (v (h o (v o (t 206036780137731563020))) (t 246964116412632505868)) (v (h (v (t 186438365529067920904) (t 214683565528171519496)) (t 223330429671150591500)) (t 577287525016302623372))) (t 459122214195390913164))))) (h (v (h (v (h (v o (t 266572735449412541580)) (v o (t 574402674237639990408))) (t 467194132026255940296)) (v (t 446441794807409678988) (t 479875788090235361992))) (t 452214259577700784908)) (v (t 524838136875709569740) (t 478728774810621516552)))) (v (h (v (h (v (h (v o o) (v o o)) (h (v (t 265404427246569103372) (t 177788628638545944584)) (v (t 281545214099267395592) (t 192204480070586277384)))) (v (t 173168664676419773448) (t 219870241566458060812))) (h (v (h (v (t 244659286191308414476) (t 585350547662834179080)) (v (t 555371488333991026184) (t 457968387380181703304))) (t 486214971664754711180)) (v (t 466608095904076143628) (t 508119938055484086920)))) (v (h (v (t 195650536846890017800) (t 528857407683144785416)) (t 532312838479062573070)) (h (t 524260488100809087628) (t 548471398380968057484)))) (h (t 524270932772273428748) (t 577879403530201012492)))) (h (v (t 538116720959794353964) (t 572550644588111540516117311792432387588)) (v (t 551281903940474966432059656491168011268) o)))
private def gxO:gwS:=
 (v (h (v (t 286138816452083720776) (t 463707301794987679304)) (v (t 272888593441828086344) (t 540960356554590690824))) (h (t 487928898639226772552) (t 532900527850512882184)))
private def gxP:gwS:=
 (v (t 221602875352757313032) (t 157622284248598814216))
private theorem gx0:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨168,110,251,145⟩:=
 gxp.dLS ⟨1875746,13286581,4349,229959961,-67385839,459948,2756525⟩ gxN gxO gxP Kq
private def gxQ:gwS:=
 (v (h (v (h (v o (h o (v o (h (t 547887103333718465164) (t 571522025101930732172))))) (v (h (v o (h o (t 167416690536410783244))) (v (t 165098136628583605256) (t 210074519850108788236))) (h (v (h (v (t 205459625181108641292) (t 555957401583569640076)) (t 566903090555664014348)) (t 465461663302031678092)) (t 491978575745750407820)))) (h (v (h (v (h (v o (h (h (v o (t 562298532943401982604)) (v o (t 566333762745012492936))) (t 573251314037769345676))) (v (t 562875040837277686412) (t 585357007840648436360))) (t 480449461717336824524)) (t 496590349037934058188)) (t 463744051865363978508)) (v (t 585368481517802756300) (t 517351946891378202888)))) (v (h (v (t 539230328748909535246) (h (t 526565983526826580620) (t 561153476520074222220))) (v (h (t 474090040125392068686) (v (t 491374563854006199368) (t 531177538703339068042))) (t 463163927404151839374))) (h (v (t 491413527372813441228) (t 451067231452528941324)) (v (h (t 517930206445133535436) (t 544445448455413504204)) (h (t 474127284009750959884) (v (h (t 448186151857914779404) (t 456255881660118865676)) (h (t 489116889195821733132) o))))))) (h (v (h (v (t 570386404135591352588) (t 501222250948257552140)) (t 563478748857865770764)) (h (v (h (v (t 546760963454110897932) (t 464914094823091737900)) (t 473561539096031728940)) (t 573882476653286953527216835982767756292)) (t 591827287685693007599128269328437777412))) (v (h (t 457420898890731754764) (v (h (t 555270463396758344609444054579538105348) o) o)) o)))
private def gxR:gwS:=
 (v (h (v (t 288444232575806153288) (t 464858845336318484040)) (v (t 274041317996367651400) (t 541536306033865301512))) (h (t 491960103677564230728) (t 535205190258834774536)))
private def gxS:gwS:=
 (v (h (v (h (t 172601140060972752392) (t 179518548417183915528)) (t 217568162182148594696)) (t 230249996367054183432)) (h (v (t 262530581886139702280) (t 155316748688249854984)) (t 164539943428812381192)))
private theorem gx1:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨252,110,335,145⟩:=
 gxp.dLS ⟨1813204,10624243,3892,175559124,-38888362,401339,2271250⟩ gxQ gxR gxS Kq
end
private theorem gxZ:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨168,110,335,145⟩:=
 gxp.join gx0 gx1 (by intro x y hv;unfold giA.has at *;dsimp only at *;omega)
private theorem gxX:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨168,73,335,145⟩:=
 gxp.join gxY gxZ (by intro x y hv;unfold giA.has at *;dsimp only at *;omega)
private theorem gxV:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨0,73,335,145⟩:=
 gxp.join gxW gxX (by intro x y hv;unfold giA.has at *;dsimp only at *;omega)
private theorem gxT:gxp.{l} ⟨3,1,0,0⟩ [gx2] ⟨0,0,335,145⟩:=
 gxp.join gxU gxV (by intro x y hv;unfold giA.has at *;dsimp only at *;omega)
theorem gi3.gjz{α:Type l}{I H S:Finset α}{b u:α→ℕ}{m:α→ℚ}
  (h₀:gi3 I H S b u m)(wide:Bool):gjd wide I H S b u m:=by
 have hf:gxD.{l} 3 [gx2]:=gxp.batch gxT Kq
 exact h₀.reduce wide (hf _ (by simp))
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
theorem gyH:gxD.{l} 2 gi9:=
 gxD.join gyI gyJ
theorem gi4.gjA{α:Type l}{I D H S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  (h:gi4 I D H S b u m see)
  (wide:Bool)(ha:∃A∈gi9,A.covers wide D H b u m see):
  gji wide I D H S b u m see:=
 gyH.gjz h wide ha
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.giX
open aaq Finset
open scoped Classical
variable{α:Type*} [DecidableEq α]{P R D H S:Finset α}{b u:α→ℕ}{m n:α→ℚ}
 {see:α→Bool}{wide:Bool}
theorem afn(α:Type*)(wide:Bool):gi6 α wide:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · intro j g c v t t' S b u m h
   exact gi0.gjz h wide
 · intro j g c v d w t t' z S b u m h
   exact gi1.gjz h wide
 · intro j g c v t t' H S b u m h
   exact gi7.gjz h wide
 · intro I H S b u m h
   exact gi3.gjz h wide
 · intro j g t D H S b u m see h hf
   exact gi5.gjz h hf
 · intro P D H S b u m see h hf
   exact gi4.gjA h wide hf
end aaa.aeP.giX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
open adI ProximityPrize.Benchmark abk.asb adI.nFt aaq Raw
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E:Type} [Field E][Infinite E][CharP E primeK]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{j:K→J→E}{wide:Bool}{base:bGa k f j}
  {I D:Finset (Poly E)}{M M₀:Poly E→ℚ}
namespace Branch
variable[CharP k primeK](p:Branch base I wide)
include p
theorem nGe(hg:nFx I)
  (hsmall:∀H∈I,aaa.bo9.minor H →
   (gWq f.aaR j H).card≤dNi*dLT H.totalDegree (idx H))
  (d₀:Distributed f.aaR j I M):
  giX.Profile (I \ nF3 I) (nF3 I) totalDegree idx M:=by
 obtain⟨hp,_,hr⟩:=p.nGb hg
 obtain⟨hb,hu,hd⟩:=unpair hr.1
 refine⟨hp,hb.ge.trans p.degree,hu.ge.trans p.order,hd.ge.trans p.defect,?_,?_,?_,?_⟩
 · intro H hh
   obtain⟨hi,hq⟩:=cf1.mp hh
   exact p.item d₀ hi ⟨p.agu hg H hi,hq⟩
 · intro H hh
   obtain⟨hi,hq⟩:=nF6.mp hh
   exact⟨(p.data hi (p.agu hg H hi)).low,aCn _,hq,(p.cheap d₀ hi).le⟩
 · intro H hh
   obtain⟨hi,hq⟩:=nF6.mp hh
   exact(d₀.single hi).trans (Nat.cast_le.mpr (hsmall H hi ⟨p.agu hg H hi,hq⟩))
 · rw[sum_sdiff hr.1,sum_sdiff hr.1,sum_sdiff hr.1,sum_sdiff hr.1,Nat.cast_mul]
   exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nF8 I)) (Nat.cast_nonneg _)) (p.mass d₀)
/-- There cannot be two different missing witnesses of order at least 25. -/
theorem nGi(hg:nFx I){H A:Poly E}(hi:H∈nF3 I)
  (hu:25≤ idx H)(hs:nFS k f.aaR j H≠true)
  (ha:A∈nF3 I)(hv:25≤ idx A)(hne:A≠H):
  nFS k f.aaR j A=true:=by
 by_contra hn
 have hsub:({A,H}:Finset (Poly E))⊆I:=by
  simp only[Finset.insert_subset_iff,singleton_subset_iff]
  exact⟨(nF6.mp ha).1,(nF6.mp hi).1⟩
 have hx:∀Z₁∈({A,H}:Finset (Poly E)), ¬ witness k f.aaR j Z₁:=by
  intro Z₁ hX he
  rcases mem_insert.mp hX with rfl|h'
  · exact hn (decide_eq_true he)
  · rw[mem_singleton.mp h'] at he
    exact hs (decide_eq_true he)
 have hc:=p.nGa hsub (fun Z₁ hX=>p.agu hg Z₁ (hsub hX)) hx
 have hmem:A∉({H}:Finset (Poly E)):=by simpa only[mem_singleton] using hne
 simp only[nFu,kYI,sum_insert hmem,sum_singleton] at hc
 have hw:=add_le_add (aCn A) (aCn H)
 have bound:=(dLY.small hc (by omega) (by omega)).2
 omega
theorem nGg(hg:nFx I)(hd:D⊆nF3 I)
  (v:nFE base I D wide M₀ M):
  giX.gjD D (nF3 I) totalDegree idx M₀ M:=by
 have hs:=(p.nGb hg).2.2
 have hi:D⊂I:=⟨hd.trans hs.1,fun he=>hs.2 (he.trans hd)⟩
 refine⟨v.nFJ,fun H h=>v.smaller _ (sdiff_subset_sdiff hs.1 (Subset.refl _) h),?_⟩
 have hm:¬ nFy D:=by
  rintro ⟨H,hH,hp⟩
  exact(nF6.mp (hd hH)).2 hp
 have hj:=(p.smaller D hi).le
 rw[asW,if_neg hm] at hj
 exact(v.part _ hi.1).trans (Nat.cast_le.mpr hj)
theorem nGf(hd:D⊆I)(v:nFE base I D wide M₀ M)
  (h₀:giX.aKV wide (nFS k f.aaR j) D (I \ D) totalDegree idx M):False:=by
 obtain⟨hb,hu⟩:=p.equation hd
 obtain⟨hB,hU⟩:=p.equation (show I \ D⊆I from sdiff_subset)
 apply v.failure
 unfold nFR
 dsimp only
 rw[hb,hu,hB,hU]
 exact h₀
theorem nGc(hg:nFx I)
  (hsmall:∀H∈I,aaa.bo9.minor H →
   (gWq f.aaR j H).card≤dNi*dLT H.totalDegree (idx H))
  (hf₁:giX.gjE (Poly E) wide gi8)
  (hf₂:giX.gjE (Poly E) wide gi9):False:=by
 obtain⟨M₀,g₀,d₀⟩:=p.normal hg
 have h0:=p.nGe hg hsmall d₀.toDistributed
 have hR:nF3 I⊆I:=filter_subset ..
 have direct (h:gj0 wide I M₀):False:=by
  obtain⟨μ,hq,hp⟩:=h
  exact d₀.direct ⟨μ,hq,fun H hh=>(hp _ hh).witness _⟩
 have tab:=giX.afn (Poly E) wide
 rcases giX.cut (R:=nF3 I) (b:=totalDegree) (u:=idx) (m:=M₀)
   (see:=nFS k f.aaR j) (fun _ hi hu hs _ ha hv hne=>p.nGi hg hi hu hs ha hv hne)
   with low|⟨H,c⟩|⟨D,H,c⟩
 · refine direct (p.nGd hg d₀.toDistributed ⟨by simp,?_⟩)
   exact fun i hi=>low _ (mem_sdiff.mp hi).1
 · exact direct (p.nF7 hR (giX.gjp c.sub (h0.direct c tab)))
 · have hd:=c.sub.trans hR
   have hn:(I \ D).Nonempty:=by
    obtain⟨i,hi⟩:=h0.main
    exact⟨i,sdiff_subset_sdiff (Subset.refl _) c.sub hi⟩
   obtain⟨M,d⟩:=p.advance hg d₀ hd c.prev hn
   have h1:=p.nGe hg hsmall d.toDistributed
   exact p.nGf hd d (giX.gjt hR c.sub c.gjx
    (h0.shift h1 c (p.nGg hg c.sub d) tab hf₁ hf₂))
end Branch
end aaa.bo9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq Raw
variable{wide:Bool}{base:bGa k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:ahI k}{W:Finset (ahI k)}
open aap
local notation "jets" => ajD E ρ f
variable{env:bGa k f (ajD E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:ahI k}
def nKE:Prop:=
 ∀{k E:Type} [Field k] [Field E] [Infinite k] [Infinite E] [IsAlgClosed k]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP k primeK][CharP E primeK]{ρ:K →+* k}{f:Family}{F₀:ahI k}
  {base:bGa k f (ajD E ρ f)}{I:Finset (Poly E)}{wide:Bool},
  nFU E ρ f F₀ base I wide→(∀H∈I,minor H) →
  (∀H∈I,(gWq f.aaR (ajD E ρ f) H).card ≤
    dNi*dLT H.totalDegree (idx H))→False
theorem nHc(cb:dNj)(hm:nKE):dGH:=by
 intro k E _ _ _ _ _ _ _ _ _ ρ f P env I wide p
 by_cases hg:nFx I
 · refine p.nGc hg (fun _ hi h=>p.nKD cb hi h) ?_ ?_
   · exact fun _ _ _ _ _ _ hf=>hf.hPw wide
   exact fun _ _ _ _ _ _ hf=>hf.hPA wide
 have hs:∀H∈I,minor H:=fun _ hh=>p.nKC cb hg hh
 exact hm p hs (fun _ hh=>p.nKD cb hh (hs _ hh))
end aaa.bo9
end
end
