import ProximityPrize.SubmissionLower.EntryOrbit
import ProximityPrize.SubmissionLower.FlexibleHalt
import ProximityPrize.SubmissionLower.Arc117
import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71
section
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
variable[Algebra k F][Infinite E]

theorem MidReconstruction.graph_old(g:MidReconstruction φ b ι (ν Polynomial.X)
  (G.motion d) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37233):
  OldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:baseMap (Graph.jets φ g.deriv)=baseMap φ:=
  RingHom.ext fun c=>Graph.jet_C c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.graph_jet g.orbit Dp
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.physical hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.jet_X]

theorem MidReconstruction.graph_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.motion d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':ShortEq k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ₀:=newPoint E H g.num g.den
 let θ:=θ₀.comp G.changeLast
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.graph_old hd hc hι hf hp hr.bounds.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.changeLast R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.law_jet g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.pd_law,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.motion d) d δ:=
  Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.motion d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0))=_
  rw[G.change_X,ite_eq_right Dp,newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.changeLast G.eqn)=0
 rw[G.change_eqn,map_mul,hgen,mul_zero]
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}

theorem Bounded.mid_test[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤19)
  (h₀:2000000<p)
  (hh:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,(G.motion d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.motion d).mid_check d basis ι u n r.x∉I):
  Tangent ((G.motion d).differential d) P ∧
   (G.motion d).mid_check d basis ι u n r.x∈P:=by
 have h₁:(G.motion d).Small B.S s:=by rw[hB];exact h.ordinary d
 have h₂:(G.motion d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.mid_singular_graph hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 Dp⟩
 have hq:=base_dim hh.prime hh.dim_eq hG (by rwa[G.pd_eqn])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=prime_surface hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.bounds
 by_cases hdeg:2*q.totalDegree+1000≤r.graph
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have hcost:Tariff B s v (Projection.lower E q) (2*q.totalDegree):=by
    have hb:(Projection.lower E q).totalDegree≤q.totalDegree:=totalDegree_rename_le _ _
    constructor
    · rw[hB]
      exact(weight_ordinary (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(weight_ordinary (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) Dp (by omega)
   intro z hz
   exact(Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.transverse hh.prime hG hu he ((h.ordinary d).mid_check _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤r.graph*18468:=by
  have hw:=hr.charges.2.1
  unfold MidRate.wt at hw
  exact(Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
 have hmax:=Nat.mul_le_mul hn' hs
 omega
end Graph
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

theorem JetData.mid_assemble
  (h:JetData f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.mid_check d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.mid_pair (b:=b) h.constant h.unit
  h.char h.fresh hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
end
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
namespace Graph
open MvPolynomial

def mid_price(r:MidRate)(m:ℕ):=((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m

theorem mid_price_ge(hr:r.Valid b.d)(m:ℕ):95000/2*(64000/2:ℚ)^m≤ mid_price r m:=by
 have hc:(95000:ℚ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hg:(64000:ℚ)≤r.graph:=by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
 exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  (by positivity) (by positivity)

theorem mid_one_le_price(hr:r.Valid b.d)(m:ℕ):1≤ mid_price r m:=
 le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ (by norm_num))) (mid_price_ge hr m)
end Graph
end
end Aster71
end
namespace Aster71.Graph
theorem mid_price_max{d:ℕ}{r:MidRate}(hr:r.Valid d):
  ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2≤569750000000000/8:=by
 have hh:(r.c+1:ℚ)*r.graph*r.graph≤569750000000000:=by
  exact_mod_cast hr.charges.2.2.2.1
 linarith only[hh]
end Aster71.Graph
noncomputable section
namespace Aster71
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

theorem mid_graph_load_five(hb:PhysicalBase k d ι n)
  (g:MidReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
  (h:JetData f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.motion d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤5)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':ShortEq k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)):=by
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (G.motion d) g.deriv (j₀ z):=
  fun z hz=>Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.bounds.2.2.1
 have hg:=g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=5/4*L) (by change L<5/4*L;linarith)
  (a:=(5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine graph_load_five_aux hx.pos hv hl h₂ ?_ hc
   refine Box.grow_coeff (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.pd_eqn];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact regular_two hp hm (hs z hz) hG hsep
 exact⟨0,regular_three (hs z hz) hG hsep⟩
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
namespace Graph
open MvPolynomial
section

structure MidBoardFive(k:Type) [Field k] [Algebra (Polynomial k) E]
  {f:Family}(b:f.MidBasis)(ι:K →+* E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(n:ℕ)(r:MidRate)(G:Graph E)
  (B:Box Coord)(s v:ℕ)(R:MvPolynomial Coord E):Prop where
 physical:PhysicalBase k d ι n
 jet:JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
 rate:r.Valid b.d
 bounds:G.Bounded s v
 deg:s≤19
 index:v≤5
 horiz:B.S=four s
 vert:B.T=three v
 left:2*s≤B.a
 right:2*v≤B.b
 regular:∀z∈T,(G.motion d).Regular d (j z)
 sites:∀z∈T,j z∈zeroLocus E (Ideal.span {R})
 prime:G.Component R
 short:ShortEq k G.law
namespace MidBoardFive
variable(h:MidBoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem first:(G.motion d).Small B₀.S s:=by rw[h.horiz];exact h.bounds.ordinary d

theorem second:(G.motion d).Small B₀.T v₀:=by rw[h.vert];exact h.bounds.index d

theorem length:2*r.x≤n:=by
 have hn:=h.physical.length
 have hx:=h.rate.bounds.2.2.1
 omega

theorem curve:
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/2):=by
 have hJ:=h.jet
 have H:=(G.motion d).onCurve h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
  hJ.inside hJ.inj (by decide:0<2) h.first h.second h.left h.right
 have hh:=h.rate.bounds
 have ht:=h.physical.length
 have hv:Set.InjOn (fun z=>eval (j₀ z) ((G.motion d).flow d 0)) (T:Set K):=
  by simpa only[Motion.flow,eval_X,motion] using hJ.values
 have hr:=H.mid_all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
 refine hr.mono ?_
 push_cast
 linarith

theorem singular{U:Finset K}(hu:U⊆T)
  (hD:Ideal.span {R}≤D)(hp:D.IsPrime)(hd:dim D=m+1)
  (hh:m=1∨m=2)(ht:1<U.card)
  (hs:∀z∈U,j₀ z∈zeroLocus E D)
  (htan:Tangent ((G.motion d).differential d) D)
  (hch:(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤D →
   G.eqn∈I→(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1):
  Cap (load D U j₀ (fun _=>1)) (m+1) (mid_price r m*coeff (B₀.chart E) D (m+1)):=by
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 have hJ:=h.jet.sub hu (le_refl 2)
 have hr (z:K) (hz:z∈U):=h.regular z (hu hz)
 have hv:(G.motion d).differential d (G.motion d).D-
   (G.motion d).D*(G.motion d).R∈D:=by
  rw[G.diff_denom,sub_right_comm,sub_self,zero_sub]
  exact D.neg_mem hG
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=hJ.mid_assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
 exact mid_graph_load_five h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
  hG h.short hs hcut hd hh (mid_price_ge h.rate m)

theorem surface[CharP E 2130706433]
  (hf:(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (mid_price r 1):=by
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hs (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 by_cases ht:U.card≤1
 · exact load_unit hd (le_trans (by exact_mod_cast ht) (mid_one_le_price h.rate 1))
 obtain⟨z,hz⟩:=card_pos.mp (show 0<U.card by omega)
 have hA:G.A∉D:=by
  intro hA
  have he:=hs z hz _ hA
  rw[aeval_eq_eval] at he
  exact(h.regular z (hu hz)).unit he
 have hG:=hD (Ideal.mem_span_singleton.mpr h.prime.factor)
 by_contra hh
 have hb:Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph:=by
  refine⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
  simpa[mid_price,U] using hh
 obtain⟨htan,hch⟩:=h.bounds.mid_test h.horiz h.vert h.deg (p:=2130706433) Dp
  hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz=>h.regular z (hu hz)) hG hA
  ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
 apply hh
 apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
 intro I hi hi' hg hF
 exact prime_second h.prime.prime (h.prime.minimal I hi (fun e=>hA (hi' e)) hg) hf hF
end MidBoardFive
end
section
namespace MidBoardFive
variable(h:MidBoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem dim_eq:dim (Ideal.span {R})=3:=by
 have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
  (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hd
 exact Nat.succ.inj hd

theorem volume[CharP E 2130706433]:
  Cap (load (Ideal.span {R}) T j₀ (fun _=>1)) 3
   (mid_price r 2*coeff (B₀.chart E) (Ideal.span {R}) 3):=by
 have hp:=Ideal.isPrime_span_singleton_of_prime h.prime.prime
 by_cases ht:T.card≤1
 · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (mid_one_le_price h.rate 2))
 by_cases hf:(G.motion d).mid_check d b ι (ν Polynomial.X) n r.x∈Ideal.span {R}
 · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
    (by omega) h.sites (h.prime.fixed d) hf
   intro I hi _ he _
   have hh:G.eqn≠0:=by
    intro hh
    apply h.prime.unit
    rw[←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
   exact prime_first hi hh he
 have hh:=h.surface hf
 obtain⟨hd,hx,_⟩:=h.rate.bounds
 have h':b.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B₀ s v₀ ((G.motion d).mid_check d b ι (ν Polynomial.X) n r.x) (r.wt b.d):=
  ⟨h.first.mid_check _ _ _ _ h' h.length,h.second.mid_check _ _ _ _ h' h.length⟩
 have hw:18830<r.x:=by omega
 have hc:=h.rate.charges.2.1
 generalize hδ:(18830:ℕ)=δ₁ at hw hc
 have hcheck:=h.jet.mid_check h.regular rfl b hδ hw.le h.length
 have hs:mid_price r 1*((r.wt b.d:ℚ)/2)≤ ↑(r.x-δ₁:ℕ)*mid_price r 2:=by
  have h₀:mid_price r 2=mid_price r 1*((r.graph:ℚ)/2):=by unfold mid_price;ring
  rw[h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (mid_one_le_price h.rate 1))
  rw[←mul_div_assoc,←Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw[mul_comm];omega))
   (by norm_num)
 exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (mid_one_le_price h.rate 1)) Dp
  le_rfl hp h.dim_eq hf (hfee.allowed (by decide:0<2) h.left h.right)
  (fun z hz=>Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count[CharP E 2130706433]:
  (T.card:ℚ)≤569750000000000/8*coeff (B₀.chart E) (Ideal.span {R}) 3*6:=by
 apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
 rw[show Nat.factorial 3=6 by decide,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (mid_price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)
end MidBoardFive
end
section
open Census

theorem mid_regular_count_five[CharP E 2130706433]
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤19)(hv:v₀≤5)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:ShortEq k G.law)
  (h₁:firstCost s v₀≤e)
  (h₂:G.a≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤569750000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold firstCost
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.eval_eqn (he _ hz)) (hd _ hz)
 let B₀:=graphBox s v₀ hb.pos hb.wide
 have hh:Doubled B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:MidBoardFive k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.chart E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.first_cost hR hx).trans h₁
  exact(hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end
end Graph
section
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}

theorem mid_graph_countC_five[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤17)(hv:0<v₀)(hv':v₀≤5)(ht:Clipped.endWeight R≤1)(hmix:pderiv 2 (pderiv 3 R)=0)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e):
  (T.card:ℚ)≤569750000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decompC hm.law hv ht hmix hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at hmix
  exact fun h _=>(h hmix).elim
 have hg:=Graph.mid_regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans Dp) hv' hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
end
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
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h

theorem mid_graph_countC_five(g:MidConcrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤5)(ht:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)=0)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A):
  (T.card:ℚ)≤569750000000000*A+mid_discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[mid_discard,←hg.mid_convert]
 exact(h.model hg.toRoom).mid_graph_countC_five g.properties (g.jets_at h.inside)
  g.rates (h.mid_unit g.toMidSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁
end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem MidInvariant.closed(h:MidInvariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:MidRate}{basis:family.MidBasis}
theorem mid_simple_curve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 5)
  (hs:Speeds B₁ l s 3)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=active_of_cap (hm.index.pd 3)
 have hx:=fun z hz=>simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
 have h₂:(simple H d₀).Small B₁.T 3:=by
  rw[hs.second]
  exact simple_small hm.index (after_index 3) Dp Dp
 have hc:=(simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.mid_all hr hn hl ?_
 simpa only[Motion.flow,simple,eval_X] using hj.values
end Aster71.Coast
end
namespace Aster71
def mid_freshRate(b s:ℕ):=freshRate b s+120

theorem mid_freshRate_floor(b s:ℕ):87923≤ mid_freshRate b s:=
 (freshRate_floor b s).trans (Nat.le_add_right ..)

end Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
section
open MvPolynomial
variable{b₀ w₀:ℕ}
section

/-- A surface rate is valid if the tangent test fits in the reserve assigned to it. -/
structure MidReserveFresh(r:MidRate) (d b s price extra steps:ℕ):Prop where
 upper:(r.c+1)*(r.surface+extra)≤price^2
 room:r.wt d+steps≤(r.x-18830)*(r.surface+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*((37233*37233+2*37233)*s)≤ steps*83000

theorem mid_reserve_fresh_wide(hr:r.Valid b.d)(hb:b₀≤39)(hs:s≤76):
  ∃extra steps,MidReserveFresh r b.d b₀ s (mid_freshRate b₀ s) extra steps:=by
 have hc:=hr.bounds.2.2.2.2.1
 have hp:=hr.charges.2.2.1
 have hc_tight:=hr.tight
  -- Interpolate the zero surcharge and the reserved 21 million steps.
 unfold mid_freshRate freshRate
 by_cases h:b₀≤10∧s≤18
 · rw[if_pos h]
   refine⟨178,3007072,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤11∧s≤20
 · rw[if_pos h]
   refine⟨218,3675310,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤12∧s≤22
 · rw[if_pos h]
   refine⟨261,4410372,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤13∧s≤24
 · rw[if_pos h]
   refine⟨308,5212258,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤14∧s≤26
 · rw[if_pos h]
   refine⟨360,6080968,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤15∧s≤28
 · rw[if_pos h]
   refine⟨415,7016501,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤18∧s≤34
 · rw[if_pos h]
   refine⟨604,10224044,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.charges.1
     rw[Nat.mul_comm r.surface] at h₁
     have h₂:=hr.fresh_cost
     rw[Nat.mul_add] at h₂ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤25∧s≤48
 · rw[if_pos h]
   refine⟨1240,21000000,?_,hr.fresh_cost,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤28∧s≤54
 · rw[if_pos h]
   refine⟨1602,25400000,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤29∧s≤56
 · rw[if_pos h]
   refine⟨1744,27130470,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤30∧s≤58
 · rw[if_pos h]
   refine⟨1903,29068360,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤31∧s≤60
 · rw[if_pos h]
   refine⟨2068,31073075,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤32∧s≤62
 · rw[if_pos h]
   refine⟨2238,33144613,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤33∧s≤64
 · rw[if_pos h]
   refine⟨2413,35282975,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤34∧s≤66
 · rw[if_pos h]
   refine⟨2594,37488161,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤35∧s≤68
 · rw[if_pos h]
   refine⟨2781,39760171,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤36∧s≤70
 · rw[if_pos h]
   refine⟨2973,42099004,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤37∧s≤72
 · rw[if_pos h]
   refine⟨3171,44504662,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 by_cases h:b₀≤38∧s≤74
 · rw[if_pos h]
   refine⟨3374,46977143,?_,?_,by decide,by decide,?_⟩
   · rw[Nat.mul_add]
     omega
   · have h₁:=hr.fresh_cost
     have h₂:=hr.bounds.2.1
     rw[Nat.mul_add] at h₁ ⊢
     omega
   · exact(Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans Dp
 rw[if_neg h]
 refine⟨3582,49516448,?_,?_,by decide,by decide,?_⟩
 · rw[Nat.mul_add]
   omega
 · have h₁:=hr.fresh_cost
   have h₂:=hr.bounds.2.1
   rw[Nat.mul_add] at h₁ ⊢
   omega
 · exact(Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans Dp

theorem mid_reserve_fresh(hr:r.Valid b.d)(hb:b₀≤28)(hs:s≤54):
  ∃extra steps,MidReserveFresh r b.d b₀ s (mid_freshRate b₀ s) extra steps:=
 mid_reserve_fresh_wide hr (hb.trans Dp) (hs.trans Dp)
variable{steps extra price:ℕ}

theorem MidReserveFresh.money(h:MidReserveFresh r b.d b₀ s price extra steps):
  ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l)≤(price:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper

theorem Heavy.mid_weakerFresh{c:ℚ}(h:Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)):
  Heavy B₀ D T j₀ s v₀ l c r.surface:=by
 refine⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
 intro h'
 apply h.excess
 exact cap_mono h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.mid_poleFresh[CharP E 2130706433]
  (spec:MidReserveFresh r b.d b₀ s price extra steps)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hs:Speeds B₀ l s v₀)(h₁:(scalarMotion d R).Small B₀.S s)
  (h₂:(scalarMotion d R).Small B₀.T v₀)
  (hv:7≤v₀)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤39)
  (hsep:pderiv 3 R∉D)
  (hf:(scalarMotion d R).mid_check d b ι u n r.x∉Ideal.span {R}):
  MidInvariant D T b ι u d j₀ n r B₀ l s v₀ R:=by
 let M₀:=scalarMotion d R
 let Q:=M₀.mid_check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hw:18830<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18830:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.mid_check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨h.mid_weakerFresh,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by unfold M₀;rw[scalar_fixed];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤83000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤83000:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 41500:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37233*37233+2*37233)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.bounds.2.2.1
  have hw':r.wt b.d≤37233*37233+2*37233:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*83000:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end
section

theorem JetData.mid_ambientFreshWide
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:13700000000000*v₀^2*R.totalDegree<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(scalarMotion d R).Small Fin.val v₀)(hv₀:0<v₀):
  (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 intro hc
 have hp:=Ideal.isPrime_span_singleton_of_prime hq
 have hd:dim (Ideal.span {R})=3:=by
  have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  exact Nat.succ.inj hh
 have hs (z:K) (hz:z∈T):j₀ z∈zeroLocus E (Ideal.span {R}):=by
  intro F hF
  rw[aeval_eq_eval]
  exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
 have hm (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z hz).full_regular (hv z hz) (ha z hz)
 have ht':Tangent ((scalarMotion d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _)
 have hn:=hb.length
 have hx:=hr.bounds.2.2.1
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.mid_assemble rfl hm hr (by omega) hp ht₀ hs ht'
  (by rw[scalar_rate,sub_self];exact Ideal.zero_mem _) hc
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ e
  exact point_le fun i=>e i (g.orbit.lower i)
 have hG:R∈RingHom.ker φ:=he ▸ Ideal.mem_span_singleton_self R
 have hd':dim (RingHom.ker φ)=3:=he ▸ hd
 have hg:=g.covered (lifted E) hbase h rfl hm hseen (by rwa[←he]) hx (by omega)
 let L:=(affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hl:0<L:=leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hu:=g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  hW (fun i hi=>by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
  (e:=11*L/10) (by change L<11*L/10;linarith)
  (a:=7700000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 have hu':=hg.mass (RingHom.ker_isPrime φ) hd' Dp
  (fun z hz=>⟨0,regular_three (by rw[←he];exact hs z hz) hG (ha z hz)⟩) hu
  (b:=13700000000000*(v₀:ℚ)^2*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hu'
 have hh:=cap_points (by simp) hs hu'
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 norm_num[Nat.factorial] at hh
 have hh':(T.card:ℚ)≤13700000000000*(v₀:ℚ)^2*R.totalDegree:=by
  rw[←he']
  convert hh using 1<;>ring
 exact(not_lt_of_ge hh') (by exact_mod_cast ht)

theorem JetData.mid_ambientFresh
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card∧(v₀≤7∨90000000000000000≤T.card))
  (hq:Prime R)(hdeg:R.totalDegree≤28)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(scalarMotion d R).Small Fin.val v₀)(hv₀:0<v₀)
  (hmax:v₀≤15∨v₀≤17∧R.totalDegree≤21∨v₀≤19∧R.totalDegree≤15):
  (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 refine h.mid_ambientFreshWide hb hr (by have:=ht.1;omega) ?_ hq hR hv ha hW hv₀
 rcases ht with ⟨ht,hv₇|ht'⟩
 · rw[Nat.mul_assoc]
   exact(Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hv₇ 2) hdeg)).trans_lt
    (lt_of_lt_of_le (by decide:13700000000000*(7^2*28)<60000000000000000) ht)
 have hbnd:v₀^2*R.totalDegree≤6300:=by
  rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans Dp
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans Dp
  · exact(Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans Dp
 rw[Nat.mul_assoc]
 exact(Nat.mul_le_mul_left _ hbnd).trans_lt
  (lt_of_lt_of_le (by decide:13700000000000*6300<90000000000000000) ht')
end
section

theorem JetData.mid_pole_surfaceFresh[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:13700000000000*v₀^2*b₀<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ l s v₀)(hl:l≤49584)(h3:3∣l)
  (hdeg:Law R 3 b₀ w₀)(hi:3∈R.vars)(hmax:b₀≤39)
  (hb₀:2*(b₀-1)≤ s)(hw₀:2*(w₀-3)+1≤v₀)
  (hv₀:7≤v₀)(hs':v₀≤ s)(hmax':s≤76):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_freshRate b₀ s:ℚ)^2/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have ht':=(Nat.mul_le_mul_left (13700000000000*v₀^2) hdeg.ordinary).trans_lt ht
 have hf:=h.mid_ambientFreshWide hb hr ht₀ ht' hq hR hv ha (hdeg.second (d:=d) hw₀) hs.index
 have h₁:(scalarMotion d R).Small B₀.S s:=
  by rw[hs.first];exact hdeg.first hs.ordinary hb₀
 have h₂:(scalarMotion d R).Small B₀.T v₀:=
  by rw[hs.second];exact hdeg.second hw₀
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=h.mid_curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
 obtain⟨extra,steps,spec⟩:=mid_reserve_fresh_wide hr hmax hmax'
 refine RateCap.mono ?_ spec.money
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   (hcurve.restrict hD).sub hu,hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hI:=hH.mid_poleFresh spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs'
  hD' hq hdeg.ordinary hmax hsep hf
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end
end
section
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
include h

theorem mid_poleFresh(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (ht₀:1<T.card)(ht:13700000000000*v₀^2*b₀<T.card)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hb:b₀≤39)(hv₀:7≤v₀)(hs:v₀≤ s)(hs':s≤76):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_freshRate b₀ s:ℚ)^2/(l:ℚ)^2):=by
 exact hj.mid_pole_surfaceFresh hp hr ht₀ ht h.prime hR hv ha h.speed
  h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hs hs'
end Band
end Census
end
end Aster71
end
