import ProximityPrize.SubmissionLower.EntryOrbit
import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.CommonAux
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.CoupledSeed
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.Bentcrop6_15
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
set_option linter.all false
section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false

section
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}

theorem PolyBox.mid_short (h:PolyBox k w₀ R)
  (hw:w₀≤1100000000) (ht:R.totalDegree≤593):ShortEq k R:=by
 obtain ⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support :=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤593 :=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine ⟨F,2372,1180000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (593*3) (MvPolynomial.map ν F) :=
    (weight_ordinary (k:=3) (fun j:Coord => by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
end Aster71
end
end
end
noncomputable section
namespace Aster71

section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]

theorem MidReconstruction.plane_old(h:MidReconstruction φ b ι (ν Polynomial.X)
  (planeMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37233)
  (hx:φ (MvPolynomial.X 3)=0):
  PlaneOld k φ h.deriv h.num h.den:=by
 refine⟨h.physical hc' he.var hf hn hs,hc,?_,?_⟩
 · intro c
   have hd:h.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=h.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 intro i
 split
 · subst i
   exact hx
 exact h.orbit.plane_lower i (by omega)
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
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]

theorem MidReconstruction.plane_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(planeMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hz:φ (MvPolynomial.X 3)=0)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((planeMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=planePoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.plane_old hd hc hι hf hp hr.bounds.2.2.1 hz
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (planeMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change planePoint E H _ _ (MvPolynomial.X 0)=_
  rw[planePoint_var,ite_eq_right (by decide:(0:Fin 4)≠3)]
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
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end

section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}

structure MidPlaneStable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(p₀:ℕ):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) p₀
 jets:JetData f ι u d j S 2 n
 top:MvPolynomial.X 3∈P
 law:Q∈P
 sep:pderiv 2 Q∉P
 regular:∀z∈S,(planeMotion d Q).Regular d (j z)
 speed₁:(planeMotion d Q).Small B.S s
 speed₂:(planeMotion d Q).Small B.T v
 tangent:Tangent ((planeMotion d Q).differential d) P
 singular:(planeMotion d Q).mid_check d basis ι u n r.x∈P
variable{p₀:ℕ}

theorem MidPlaneStable.reconstruct(h:MidPlaneStable P T basis ι u d j n r B l s v Q p₀)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤p₀):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (planeMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (planeMotion d Q).D≠0:=by
  have h₀:φ (pderiv 2 Q)≠0:=h.sep
  simpa only[planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[plane_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(p₀:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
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
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{p₀:ℕ}

theorem MidPlaneStable.closed(h:MidPlaneStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
  (ht:49584≤p₀)(hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((planeMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (planeMotion d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply point_le
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.heavy.sites z hz _ h.top)
    rw[offset,hx,map_zero,sub_zero]
    exact hA h.top
  exact he i (g.orbit.plane_lower i (by omega))
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.plane_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.top h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.top
  simp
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
end
end Aster71
end

section PlaneCap
section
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
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]

def mid_planeFee(s v:ℕ):ℕ:=
 7729500000

theorem mid_planeFee_pos(s v:ℕ):0< mid_planeFee s v:=by
 unfold mid_planeFee
 decide

theorem mid_thin_surface(hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤593)(hR:ShortEq k R):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_planeFee s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/6
 let A:=C₀*((r.surface:ℚ)/6)
 have hc':(r.c:ℚ)+1≤117768:=by exact_mod_cast (show r.c+1≤117768 by have:=hr.tight;omega)
 have ha':C₀*(49584/6)≤A:=by
  unfold A
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (by exact_mod_cast (show 49584≤r.surface from ht)) (by norm_num)) (by unfold C₀;positivity)
 have hent:A+C₀*(1/6)≤(mid_planeFee s v₀:ℚ)/6^2:=by
  unfold mid_planeFee A
  exact hr.scalar_end (l:=6)
 have hdirect:A≤(mid_planeFee s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.chart E) P 2
 have hm₀:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(mem_incident.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.mid_curve hl hvar (by omega:b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←load_incident]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:Heavy B₀ P U j₀ s v₀ 6 C₀ 49584:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (cap_mono h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.ordinary_charge _) (t:=1) Dp
  · rw[totalDegree_X];omega
  intro z hu
  rw[thick_one,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  partial_out (active_partial (hl.ordinary.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ h' (active_pd ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B₀ P S j₀ s v₀ 6 C₀ 49584:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (cap_mono h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':=h.sub hS le_rfl
  have hreg (z:K) (hu:z∈S):(planeMotion d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:freeze 2 (j₀ z)=j₀ z:=by
    funext i
    unfold freeze
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aligned z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(planeMotion d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.ordinary hb
  have h₂:(planeMotion d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have hwidth:6*v₀≤B₀.a:=hs.vertical.trans hm.room.flat.le
  have hneq:(planeMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉P:=by
   intro hsing
   have hg:MidPlaneStable P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index Dp
    Dp hs.second ?_ hs.vertical hR
    (chart_two hbase hR hm.prime (outside hm.prime (ha.silent Dp)) h₃
     (Or.inl (Plane.short_top k)))
   intro i
   rw[hs.first,mul_one]
   exact hwidth
  apply hneq
  have heavy:Heavy B₀ P S j₀ s v₀ 6 C₀ r.surface:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact heavy.mid_singular hr (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC Dp le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact cap_mono he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)

theorem Model.mid_thin
  (hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(hR:ShortEq k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤593):
  (T.card:ℚ)≤((mid_planeFee s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have hn:=hd.length
 have h₀:=frozen hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hc:=hr.bounds.2.2.2.1
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.Scene R T (freeze i₀ ∘ j₀) (fun _=>1)
   (((mid_planeFee s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by have:=mid_planeFee_pos s v₀;positivity,by positivity⟩
  · intro z hz
    rw[thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact mid_thin_surface hm h₀ hr hd hvar ha hi
     (by intro z _ i hi';simp[freeze,hi'.not_ge]) hs hb hw hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.mid_curve hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.mem_frame,hs.first,hs.second]
  exact⟨WeightCap.var _,WeightCap.var _⟩
 have hh:=hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
 simpa[freeze,hi.not_ge] using hh
end Census
end Aster71
end
end
end PlaneCap

section
noncomputable section
section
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
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]

def mid_projectedCost(b u:ℚ)(s v:ℕ):=
 (mid_planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4

theorem TypeCap.mid_lower_count
  (hc:TypeCap R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(h₀:ShortEq k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)
  (hb:b₀≤y)(hdeg:y≤593)(hs:2*(y-1)≤ s)
  (hv:2*u₀-1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤ mid_projectedCost y u₀ s v₀:=by
 obtain⟨i,hi,ha⟩:=hc.active_last
 have hi':=hc.variable_pos hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 let B₀:=scalarBox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:Speeds B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 have hl:=(hc.model hR).mid_thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
 refine hl.trans ?_
 change ((mid_planeFee s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3≤_
 unfold mixed mid_projectedCost
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 linarith only[mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (mid_planeFee s v₀):(0:ℚ)≤_)]
end Census
end Aster71
end

section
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

theorem Incidence.mid_projected(h:Incidence f y H b u T)(g:MidConcrete k f y)
  (hpoly:PolyBox k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(hb:b≤ m)(hm:m≤593)
  (hw:2*u-1<2*(m-1)):
  (T.card:ℚ)≤ mid_projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)):=
 h.toTypeCap.mid_lower_count (g.jets_at h.inside) g.rates g.properties
  (hpoly.mid_short hq (h.degree.le.trans (hb.trans hm)))
  h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw
end Aster71.Layers
end
end
end
end
noncomputable section
namespace Aster71.Layers
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Contact Contact.JointSeed.Common
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {H:MvPolynomial Coord E}{b u m:ℕ}
 {f:Family}{T:Finset K}
set_option maxHeartbeats 1600000
theorem Incidence.small_count_tight(h:Incidence f (fieldJet E ρ f) H b u T)
  (g:MidConcrete k f (fieldJet E ρ f))
  (fit:∀{z},z∈f.labels→(f.g z).natDegree≤132125)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hi:3∈H.vars)(hb:b≤150)(hu:u≤65)(hu':19≤u):
  T.card<(2012+12*(b-146))*u*1000000000000:=by
 have hd:=active_partial ((h.degree.le.trans hb).trans_lt (by decide:150<2130706433)) hi
 refine h.small_table g ha hR hm hi hb hu hu' ?_
 by_cases hm':51≤u
 · obtain⟨V,hV,h₁,h₂,h₃,h₄⟩:=shorter ρ f fit h.toTypeCap hd hm'
   exact⟨V,hV,h₁.trans Dp,h₂.mono Dp,fun _=>⟨h₁,h₂⟩,h₃,
    fun x hx=>h₄ x (h.inside hx)⟩
 obtain⟨V,hV,h₁,h₂,h₃,h₄⟩:=longer g h.toTypeCap hd hu'
 exact⟨V,hV,h₁.trans Dp,h₂,fun h=>(hm' h).elim,h₃,fun x hx=>h₄ x (h.inside hx)⟩

theorem Incidence.small_count(h:Incidence f (fieldJet E ρ f) H b u T)
  (g:MidConcrete k f (fieldJet E ρ f))
  (fit:∀{z},z∈f.labels→(f.g z).natDegree≤132125)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hi:3∈H.vars)(hb:b≤150)(hu:u≤65)(hu':19≤u):
  T.card<(if b≤146 then 2038 else 2069)*u*1000000000000:=by
 exact lt_of_lt_of_le (h.small_count_tight g fit ha hR hm hi hb hu hu')
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by split<;>omega)))

end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
private theorem projected_cap{u c:ℕ}(hu:u≤128)(hc:1740≤c):
  mid_projectedCost 292 u (2*(292-1)) (2*u-1)≤((c*u*1000000000000:ℕ):ℚ):=by
 let w:ℚ:=((2*u-1:ℕ):ℚ)
 have hw:w≤2*(u:ℚ):=by
  unfold w
  exact_mod_cast (show 2*u-1≤2*u by omega)
 have hu':(u:ℚ)≤128:=by exact_mod_cast hu
 have hc':(1740:ℚ)≤c:=by exact_mod_cast hc
 have wn:0≤w:=by unfold w;positivity
 have he:0≤2*(582:ℚ)-w:=by linarith
 have hn:0≤2*(292:ℚ)-u:=by linarith
 unfold mid_projectedCost mid_planeFee
 simp only[show 2*(292-1:ℕ)=582 from rfl,Nat.cast_mul,Nat.cast_ofNat]
 change (7729500000:ℚ)*((2*292-u)*w^2+2*u*w*(2*582-w))/4≤c*u*1000000000000
 calc
  _≤(7729500000:ℚ)*((2*292)*(2*u)^2+2*u*(2*u)*(2*582))/4:=by
   gcongr<;>linarith
  _=(7729500000:ℚ)*1748*u*u:=by ring
  _≤7729500000*1748*128*(u:ℚ):=by gcongr
  _≤1740*(u:ℚ)*1000000000000:=by linarith [Nat.cast_nonneg (α:=ℚ) u]
  _≤_:=by gcongr

structure Leading(ρ:K →+* k) (f:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](F H:Form k)(c:ℕ):Prop
  extends Atom F H where
 incidence:Incidence f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) H) H.totalDegree (Raw.index H)
  (hits f (fieldJet E ρ f) H)
 degree:H.totalDegree≤292
 weight:Raw.index H≤128
 box:PolyBox k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H)
 active:3∈(MvPolynomial.map (algebraMap (Polynomial k) E) H).vars
 short:ShortEq k (MvPolynomial.map (algebraMap (Polynomial k) E) H)
 many:c*Raw.index H*1000000000000<(hits f (fieldJet E ρ f) H).card

theorem leading_factor(g:MidConcrete k f jets)(hn:F≠0)
  (hb:F.totalDegree≤292)(hu:Raw.index F≤128)
  {d:ℕ}(hh:altitude d F≤1100000000)
  (hc:1740≤c)
  (hpaid:F.totalDegree+c*Raw.index F*1000000000000<(hits f jets F).card):
  ∃H,Leading ρ f E F H c:=by
 let W:Trial:=⟨c,0,0,0,[]⟩
 by_contra! no
 apply hpaid.not_ge
 refine spread W hn g.jets.values ?_
 intro H h
 by_contra! hi
 change c*Raw.index H*1000000000000<(hits f jets H).card at hi
 have deg:=(degree_factor hn h.divides).trans hb
 have wt:=(index_factor hn h.divides).trans hu
 have ic:Incidence f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨h.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hi),
   fun _ hz=>(mem_filter.mp hz).2⟩
 have box:PolyBox k 1100000000 (toE H):=
  polyBox_map (altitude_iff.mp ((altitude_factors _ hn h.divides).trans hh))
 refine no H ⟨h,ic,deg,wt,box,?_,box.mid_short le_rfl (ic.degree.le.trans (by omega)),hi⟩
 by_contra hs
 have bound:=ic.mid_projected g box le_rfl h.positive hs deg Dp (by omega)
 exact hi.not_ge ((Nat.cast_le (α:=ℚ)).mp (bound.trans (projected_cap wt hc)))

private theorem small_pair{n m:ℕ}(hb:n≤75)(hu:m≤32):
  mid_discard n m≤2069*(2*(m:ℚ))*1000000000000:=by
 have hv:(vRate m:ℚ)≤59:=by
  exact_mod_cast (show vRate m≤59 by unfold vRate;omega)
 have hr:(originRate n m:ℚ)≤3000:=by
  exact_mod_cast (show originRate n m≤3000 by unfold originRate vRate;omega)
 have hm:(m:ℚ)≤32:=by exact_mod_cast hu
 have hn:(n:ℚ)≤75:=by exact_mod_cast hb
 have hw:(0:ℚ)≤ m:=Nat.cast_nonneg _
 have hp:6*(m:ℚ)*n+6*m*n-11*m*m≤12*75*m:=by
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hn)]
 have hs:12*(m:ℚ)*m≤12*m*32:=by gcongr
 unfold mid_discard mid_slice costM
 dsimp only
 calc
  _≤117768^2/720*((vRate m:ℚ)*(20*vRate m*(12*75*(m:ℚ)) +
     12*m*m*originRate n m)):=by
   gcongr
  _≤117768^2/720*(59*(20*59*(12*75*(m:ℚ))+12*m*32*3000)):=by
   gcongr<;>first | assumption | positivity | linarith | nlinarith
  _≤_:=by linarith

open Aster71.Factors

theorem Leading.access(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (hc:2069≤c)(hb:H.totalDegree≤150)(hu:Raw.index H≤65):
  Accessible (Ideal.span {toE H}):=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have h:Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.incidence,a.active,by omega⟩
 refine Accessible.of_map (L:=L) h.prime ?_ h.derivative
 by_contra hn
 obtain⟨P,hP,hp⟩:=first_factor (L:=L) h.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,nd⟩:=paired h.toTypeCap ht hp hn
 have hg:=Factors.full h ht hp hb'
 obtain⟨D,hD⟩:=extend_jets L g.jets
 let g':MidSetup f (extended L jets):=
  ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
 have fee:=hg.mid_intersection g' (flat_mem.mpr ⟨hQ.degree.le,hQ.index.le⟩) nd
  (fun z hz=>through h.prime hQ.prime hq (h.vanishes z hz))
 have total:=fee.trans (small_pair (n:=P.totalDegree) (m:=idx P) (by omega) (by omega))
 apply a.many.not_ge
 refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu'))
 exact_mod_cast total

theorem Leading.low(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hc:2069≤c)(hb:H.totalDegree≤150)(hu:Raw.index H≤65):
  Raw.index H≤18:=by
 by_contra! high
 have ht:=a.incidence.small_count g (fun {_} hx=>fit _ hx) (a.access g hc hb hu) a.box le_rfl a.active hb hu high
 refine a.many.not_ge (ht.le.trans ?_)
 apply Nat.mul_le_mul_right
 apply Nat.mul_le_mul_right
 split<;>omega

theorem pick_leading(g:MidConcrete k f jets)(fit:Fits f 132125)
  (hc:f.labels.card=264940000000000000):
  ∃F H,JointSeed.Ordinary.RawSeed ρ f F∧Leading ρ f E F H 2069:=by
 obtain⟨F,hF⟩:=JointSeed.Ordinary.seed (JointSeed.Ordinary.ranked ρ f)
 have hx:hits f jets F=f.labels:=
  filter_true_of_mem fun _ hz=>hF.hits fit hz
 obtain⟨H,h⟩:=leading_factor g hF.ne hF.degree hF.order (hF.height.le.trans Dp)
  (by decide:1740≤2069) (by rw[hx,hc];have:=hF.order;have:=hF.degree;omega)
 exact⟨F,H,hF,h⟩

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Finset Module
open scoped Classical
section
variable{k ι:Type} [Field k]
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
def sliceSpace(pin msg:ι→k)(a w:ℕ)(frame:Cuts)(L m d n:ℕ):=
 facetCollect k a w frame L d n⊓vault pin msg m a w frame.zBound d n

variable{a w L m d n:ℕ}{frame:Cuts}{pin msg:ι→k}
instance slice_finite:Module.Finite k (sliceSpace pin msg a w frame L m d n):=by
 letI:IsNoetherian k (facetCollect k a w frame L d n):=
  isNoetherian_of_isNoetherianRing_of_finite k (facetCollect k a w frame L d n)
 exact Module.Finite.of_injective (Submodule.inclusion (inf_le_left:
   sliceSpace pin msg a w frame L m d n≤facetCollect k a w frame L d n))
  (Submodule.inclusion_injective _)

theorem slice_volume[Fintype ι](pin msg:ι→k)(cutFrame:Cuts)
  (a w L m d n:ℕ):
  volume a w cutFrame L d n≤Fintype.card ι*bill a w cutFrame L m +
   finrank k (sliceSpace pin msg a w cutFrame L m d n):=by
 rw[show volume a w cutFrame L d n=finrank k (facetCollect k a w cutFrame L d n)
  from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=facetCollect k a w cutFrame L d n)
  (W:=sliceSpace pin msg a w cutFrame L m d n) (fun i=>channel (pin i) (msg i) m)
  (fun _ hF he=>⟨hF,mem_vault.mpr
   ⟨facetPhysical le_rfl hF,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)


theorem slice_lower[Fintype ι](pin msg:ι→k)(hf:Fintype.card ι=262144)
  {c:ℕ}(hb:bill a w frame L m=c)(d n:ℕ):
  volume a w frame L d n≤262144*c+finrank k (sliceSpace pin msg a w frame L m d n):=by
 have h:=slice_volume pin msg frame a w L m d n
 rw[hf,hb] at h
 exact h


end
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
def cutSQ:Cuts:=⟨47,53,79,84,95,106,by decide,by decide,by decide,by decide⟩

theorem SQVolumeA:Tilt.volume 430 190 47 84 95 541 132125 (319*178305-0)=1474025413139895:=
 facetVolume Dp Dp Dp Kq

theorem SQVolumeB:Tilt.volume 430 190 53 79 106 541 132125 (319*178305-0)=1531120350103785:=
 facetVolume Dp Dp Dp Kq

theorem SQVolumeI:Tilt.volume 430 190 47 79 95 541 132125 (319*178305-0)=1463018352202420:=
 facetVolume Dp Dp Dp Kq

theorem SQVolume:volume 430 190 cutSQ 541 132125 (319*178305-0)=1542127411041260:=by
 have h:=volumeSplit 430 190 cutSQ 541 132125 (319*178305-0)
 rw[show cutSQ.z=47 from rfl,show cutSQ.zBound=53 from rfl,
  show cutSQ.p=79 from rfl,show cutSQ.P=84 from rfl,
  show cutSQ.r=95 from rfl,show cutSQ.R=106 from rfl,
  SQVolumeA,SQVolumeB,SQVolumeI] at h
 exact splitSolve h Kq

theorem SQCountA:Tilt.volume 430 190 47 84 95 541 0 (319*1-318)=63670306:=
 facetVolume Dp Dp Dp Kq

theorem SQCountB:Tilt.volume 430 190 53 79 106 541 0 (319*1-318)=66078698:=
 facetVolume Dp Dp Dp Kq

theorem SQCountI:Tilt.volume 430 190 47 79 95 541 0 (319*1-318)=63178876:=
 facetVolume Dp Dp Dp Kq

theorem SQCount:volume 430 190 cutSQ 541 0 (319*1-318)=66570128:=by
 have h:=volumeSplit 430 190 cutSQ 541 0 (319*1-318)
 rw[show cutSQ.z=47 from rfl,show cutSQ.zBound=53 from rfl,
  show cutSQ.p=79 from rfl,show cutSQ.P=84 from rfl,
  show cutSQ.r=95 from rfl,show cutSQ.R=106 from rfl,
  SQCountA,SQCountB,SQCountI] at h
 exact splitSolve h Kq

theorem SQFee319A:Tilt.bill 430 190 47 84 95 541 319=5613733707:=by
 have hg:Guards 430 190 47 84 95 79 319:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 430 190 47 84 95 319:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=5613733707) (C:=273871591) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 430+190-79=541 from rfl] at hbill
 exact hbill

theorem SQFee319B:Tilt.bill 430 190 53 79 106 541 319=5829520127:=by
 have hg:Guards 430 190 53 79 106 79 319:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 430 190 53 79 106 319:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=5829520127) (C:=84110841) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 430+190-79=541 from rfl] at hbill
 exact hbill

theorem SQFee319I:Tilt.bill 430 190 47 79 95 541 319=5572187776:=by
 have hg:Guards 430 190 47 79 95 79 319:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 430 190 47 79 95 319:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=5572187776) (C:=259886940) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 430+190-79=541 from rfl] at hbill
 exact hbill

theorem SQFee319:bill 430 190 cutSQ 541 319=5871066058:=by
 have h:=billSplit 430 190 cutSQ 541 319
 rw[show cutSQ.z=47 from rfl,show cutSQ.zBound=53 from rfl,
  show cutSQ.p=79 from rfl,show cutSQ.P=84 from rfl,
  show cutSQ.r=95 from rfl,show cutSQ.R=106 from rfl,
  SQFee319A,SQFee319B,SQFee319I] at h
 exact splitSolve h Kq

theorem sq_size:(tiles 430 190 cutSQ 541).card=66570128:=by
 simpa only[volume,zero_mul,Nat.sub_zero,sum_const,smul_eq_mul,
  show(319:ℕ)*1-318=1 by decide,mul_one] using SQCount
end
end Aster71.Bevel.Tilt.Mix
end
noncomputable section
namespace Aster71.Contact.JointSeed.Common
open Finset Module
open scoped Classical
variable{E V I:Type} [Field E][AddCommGroup V][Module E V]
set_option maxHeartbeats 500000
theorem sample_zeros(T:Finset I)(W:Submodule E (T→E)):
  ∃U⊆T,U.card≤finrank E W∧ ∀v∈W,
   (∀z:T,z.val∈U→v z=0)→ ∀z,v z=0:=by
 let g:T→ W →ₗ[E] E:=fun z=>(LinearMap.proj z).comp W.subtype
 let M:=Submodule.span E (Set.range g)
 obtain⟨l,h,hl,_⟩:=Submodule.exists_fun_fin_finrank_span_eq E (Set.range g)
 choose a ha using h
 let u:Fin (finrank E M)→I:=fun i=>(a i).val
 refine⟨univ.image u,?_,?_,?_⟩
 · intro z hz
   obtain⟨i,_,rfl⟩:=mem_image.mp hz
   exact(a i).property
 · refine card_image_le.trans ?_
   rw[card_univ,Fintype.card_fin]
   have h₁:=Submodule.finrank_le M
   rw[Module.finrank_linearMap_self] at h₁
   exact h₁
 intro v hv hU z
 let v':W:=⟨v,hv⟩
 have h₀:g z∈Submodule.span E (Set.range l):=by
  rw[hl]
  exact Submodule.subset_span ⟨_,rfl⟩
 change g z v'=0
 refine Submodule.span_induction (p:=fun r _=>r v'=0) ?_ ?_ ?_ ?_ h₀
 · rintro _ ⟨i,rfl⟩
   rw[←ha i]
   exact hU (a i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
 · rfl
 · intro a b _ _ ha hb
   rw[LinearMap.add_apply,ha,hb,add_zero]
 intro c a _ ha
 rw[LinearMap.smul_apply,ha,smul_zero]

def onLabels(T:Finset I):(I→E) →ₗ[E] (T→E):=
 LinearMap.pi fun z:T=>LinearMap.proj z.val

theorem sample_labels(T:Finset I)(W:Submodule E (I→E)){N:ℕ}
  (hc:finrank E (W.map (onLabels T))≤N):
  ∃U⊆T,U.card≤N∧ ∀v∈W,
   (∀z∈U,v z=0)→ ∀z∈T,v z=0:=by
 obtain⟨U,hU,hn,hv⟩:=sample_zeros T (W.map (onLabels T))
 refine⟨U,hU,hn.trans hc,?_⟩
 intro v hv' h z hz
 exact hv _ ⟨v,hv',rfl⟩ (fun i hi=>h _ hi) ⟨z,hz⟩

end Aster71.Contact.JointSeed.Common
end
noncomputable section
namespace Aster71.Contact.JointSeed.Stationary
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{F G H:Form k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{m a w:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
/-- The second separant already vanishes to order m at every marked point.
Its last 2(A-d) coefficients therefore suffice. -/
def lastCoeffs(P:Polynomial k)(m:ℕ):Form k →ₗ[k] (Fin 92360→k) where
 toFun F j:=(eval (state P) (pderiv 3 (pderiv 3 F))).coeff (m*178305+j.val)
 map_add' F G:=by
  funext j
  rw[map_add (pderiv 3),map_add (pderiv 3),eval_add,Polynomial.coeff_add,Pi.add_apply]
 map_smul' c F:=by
  funext j
  rw[inner_smul,pderiv_C_mul,pderiv_C_mul,eval_mul,eval_C,
   Polynomial.coeff_C_mul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem height{P:Polynomial k}(hp:P.natDegree≤132125)
  (hh:altitude 132125 F<(m+2)*178305)
  (hne:eval (state P) (pderiv 3 (pderiv 3 F))≠0):
  (eval (state P) (pderiv 3 (pderiv 3 F))).natDegree< m*178305+92360:=by
 have h₂:pderiv 3 (pderiv 3 F)≠0:=fun h=>hne (by rw[h,map_zero])
 have h₁:pderiv 3 F≠0:=fun h=>h₂ (by rw[h,map_zero])
 have h₃:=read_degree hp (pderiv 3 (pderiv 3 F))
 have h₄:=partial_height _ h₁ 132125
 have h₅:=partial_height _ h₂ 132125
 omega

variable[CharP k 2130706433]

theorem force(hf:F∈vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305))
  (fit:Fits fam 132125)(hz:z∈fam.labels)
  (hc:lastCoeffs ((fam.g z).map ρ) m F=0):
  eval (state ((fam.g z).map ρ)) (pderiv 3 (pderiv 3 F))=0:=by
 by_contra he
 obtain⟨hp,ha⟩:=mem_vault.mp hf
 have hh:=((physical_iff (by positivity)).mp hp).2
 have ht:=height ((Polynomial.natDegree_map_le ..).trans (fit z hz)) hh he
 obtain⟨J,hJ,hcJ⟩:=chosen ρ fam hz
 have hr:=roots_bound (grid_inj ρ) he (J:=J) (μ:=fun _=>m)
  (fun i hi=>read_order (hcJ i hi) (by
   simpa only[Nat.add_sub_cancel,show m+2-1=m+1 by omega] using
    partial_drop (partial_drop (ha i))))
 rw[sum_const,smul_eq_mul,hJ,mul_comm] at hr
 let Q:=eval (state ((fam.g z).map ρ)) (pderiv 3 (pderiv 3 F))
 change m*178305≤Q.natDegree at hr
 change Q.natDegree< m*178305+92360 at ht
 have hcoef:Q.coeff (m*178305+(Q.natDegree-m*178305))=0:=
  congrFun hc ⟨Q.natDegree-m*178305,by omega⟩
 rw[Nat.add_sub_of_le hr,Polynomial.coeff_natDegree] at hcoef
 exact Polynomial.leadingCoeff_ne_zero.mpr he hcoef

theorem cut{U:Finset K}(V:Submodule k (Form k))[Module.Finite k V]
  (L:K→Form k →ₗ[k] (Fin 92360→k))(hr:U.card*92360<finrank k V):
  ∃F∈V,F≠0∧ ∀z∈U,L z F=0:=by
 letI:AddCommGroup ↥V:=Module.addCommMonoidToAddCommGroup k
 let M:V →ₗ[k] (↥U→Fin 92360→k):=
  (LinearMap.pi (fun z:U=>L z.val)).comp V.subtype
 have hn:LinearMap.ker M≠ ⊥ := by
  intro h
  have he:=M.finrank_range_add_finrank_ker
  rw[h,finrank_bot,add_zero] at he
  have h':=Submodule.finrank_le (LinearMap.range M)
  rw[Module.finrank_pi_fintype] at h'
  simp only[Module.finrank_pi,Fintype.card_fin,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at h'
  exact hr.not_ge (he.symm.trans_le h')
 obtain⟨F,hF,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
 refine⟨F.1,F.2,fun hz=>hne (Subtype.ext hz),fun z hz=> ?_⟩
 exact congrFun (LinearMap.mem_ker.mp hF) ⟨z,hz⟩

theorem pick(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {U:Finset K}(hu:U⊆fam.labels)(fit:Fits fam 132125)
  (hr:U.card*92360<finrank k
   (vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305))):
  ∃F∈vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305),
   F≠0∧ ∀z∈U,eval (fieldJet E ρ fam z)
    (pderiv 3 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) E) F)))=0:=by
 obtain⟨F,hf,hn,hc⟩:=cut _ (fun z=>lastCoeffs ((fam.g z).map ρ) m) hr
 refine⟨F,hf,hn,fun z hz=> ?_⟩
 rw[pderiv_map,pderiv_map,fieldJet,read_zero]
 exact force hf fit (hu hz) (hc z hz)

def readings(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  (ρ:K →+* k)(fam:Family)(F:Form k)(z:K):=
 eval (fieldJet E ρ fam z) (pderiv 3 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) E) F)))

def sliceRank(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  (ρ:K →+* k)(fam:Family)(T:Finset K)(V:Submodule k (Form k)):=
 finrank E ((Submodule.span E (readings E ρ fam '' (V:Set (Form k)))).map (Common.onLabels T))

theorem reserve(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {T:Finset K}(ht:T⊆fam.labels)(fit:Fits fam 132125)
  (hr:sliceRank E ρ fam T (vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305))
   * 92360<finrank k (vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305))):
  ∃F∈vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305),
   F≠0∧ ∀z∈T,readings E ρ fam F z=0:=by
 let V:=vault (grid ρ) (word ρ fam) (m+2) a w w 132125 ((m+2)*178305)
 let W:=Submodule.span E (readings E ρ fam '' (V:Set (Form k)))
 obtain⟨U,hu,hn,hq⟩:=Common.sample_labels T W (N:=sliceRank E ρ fam T V) le_rfl
 obtain⟨F,hf,hne,hc⟩:=pick E (hu.trans ht) fit ((Nat.mul_le_mul_right _ hn).trans_lt hr)
 exact⟨F,hf,hne,hq _ (Submodule.subset_span ⟨F,hf,rfl⟩) hc⟩

theorem seed(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {T:Finset K}(ht:T⊆fam.labels)(fit:Fits fam 132125)
  (hr:sliceRank E ρ fam T (Ordinary.left ρ fam)≤331218):
  ∃F:Form k,Ordinary.RawSeed ρ fam F∧ ∀z∈T,readings E ρ fam F z=0:=by
 have hd:30591335921≤finrank k (Ordinary.left ρ fam):=Ordinary.ranked ρ fam
 have hu:=(Nat.mul_le_mul_right 92360 hr).trans_lt
  ((show 331218*92360<30591335921 by decide).trans_le hd)
 obtain⟨F,hf,hne,hx⟩:=reserve E (m:=215) (a:=292) (w:=128) (ρ:=ρ) ht fit hu
 exact⟨F,Ordinary.to_raw hf hne,hx⟩
end Aster71.Contact.JointSeed.Stationary
end
noncomputable section
namespace Aster71.Contact.JointSeed.Common
section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset Module MvPolynomial Koala73.Geometry Koala73.Loom Census Layers Raw
open scoped Classical
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
variable(E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem height_rank_cut(V:Submodule k (Form k))[Module.Finite k V]{a w d n Δ:ℕ}
  (hv:V≤physical k a w w d n):
  finrank k V≤Δ*finrank E (Submodule.span E (toE '' (V:Set (Form k)))) +
   finrank k (V⊓physical k a w w d (n-Δ):Submodule k (Form k)):=by
 let M:=Submodule.span E (toE '' (V:Set (Form k)))
 have hm:M≤flat.frame E a w:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  change toE F∈flat.frame E a w
  rw[flat_mem,base_degree,base_index]
  exact full_box.mp (phys_le (hv hF))
 letI:Module.Finite E M:=Submodule.finiteDimensional_of_le hm
 let U:=fun j=>V⊓physical k a w w d j
 have hs (j:ℕ):finrank k (U (j+1))≤finrank E M+finrank k (U j):=by
  let S:=U (j+1)
  let W:=S.map (boundaryRow k d j)
  have hfall (R) (hR:R∈S) (he:boundaryRow k d j R=0):R∈U j:=by
   refine⟨hR.1,phys_mem.mpr fun x hx=> ?_⟩
   obtain⟨hb,hh⟩:=phys_mem.mp hR.2 _ hx
   refine⟨hb,?_⟩
   by_contra hn
   have h₀:(R.coeff x).coeff (j-d*x.degree)=0:=congrFun he x
   rw[show j-d*x.degree=(R.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
   exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀
  refine(cut_dim (boundaryRow k d j) hfall).trans (Nat.add_le_add_right ?_ _)
  let B:=Module.finBasis k W
  have hw (i:Fin (finrank k W)):
    ∃p∈S,boundaryRow k d j p=(B i).val:=(B i).property
  choose p hp he using hw
  have hi:LinearIndependent k (fun i=>boundaryRow k d j (p i)):=by
   simp_rw [he]
   exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hj:=boundary_independent (E:=E) (fun i=>(hp i).2) hi
  have hM:Submodule.span E (Set.range fun i=>toE (p i))≤M:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact Submodule.subset_span ⟨p i,(hp i).1,rfl⟩
  have h:=Submodule.finrank_mono hM
  rw[finrank_span_eq_card hj,Fintype.card_fin] at h
  exact h
 have hmono:V≤U (n-Δ+Δ):=by
  intro R hR
  refine⟨hR,phys_mem.mpr (fun x hx=> ?_)⟩
  obtain⟨he,hh⟩:=phys_mem.mp (hv hR) x hx
  exact⟨he,by omega⟩
 have hrec (j:ℕ):finrank k (U (n-Δ+j)) ≤
   j*finrank E M+finrank k (U (n-Δ)):=by
  induction j with
  | zero=>simp
  | succ j ih=>
   refine(hs (n-Δ+j)).trans ?_
   rw[Nat.succ_mul]
   omega
 exact(Submodule.finrank_mono hmono).trans (hrec Δ)


end
section
open Finset Module
open scoped Classical
variable{E V P:Type} [Field E][AddCommGroup V][Module E V][AddCommGroup P][Module E P]
set_option maxHeartbeats 500000
theorem rank_space(U:Submodule E V)[Module.Finite E U]
  (M:Submodule E V)(f:V →ₗ[E] P)(W:Submodule E P)
  (hm:M≤U)(hv:∀v∈M,f v=0)(hw:W≤U.map f):
  finrank E W+finrank E M≤finrank E U:=by
 let g:=f.domRestrict U
 have h:=g.finrank_range_add_finrank_ker
 have h₁:W≤LinearMap.range g:=by rwa[LinearMap.range_domRestrict]
 have h₂:M≤(LinearMap.ker g).map U.subtype:=by
  intro v h
  exact⟨⟨v,hm h⟩,LinearMap.mem_ker.mpr (hv v h),rfl⟩
 exact(Nat.add_le_add (Submodule.finrank_mono h₁)
  ((Submodule.finrank_mono h₂).trans (Submodule.finrank_map_le ..))).trans_eq h
end
section
set_option Elab.async false
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open ProximityPrize.Benchmark Koala73.Protocol
open Aster71.Bevel.Tilt.Mix
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{F G:Form k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{fam:Family}{ρ:K →+* k}{T:Finset K}
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000
abbrev whole(ρ:K →+* k) (fam:Family):=
 sliceSpace (grid ρ) (word ρ fam) 430 190 cutSQ 541 319 132125 (319*178305)
abbrev twice(ρ:K →+* k) (fam:Family):=
 whole ρ fam⊓physical k 430 190 190 132125 (319*178305-46180)

theorem whole_rank(ρ:K →+* k)(fam:Family):
  3062670332908≤finrank k (whole ρ fam):=by
 have h:=slice_lower (grid ρ) (word ρ fam) IRSProfile.card_index SQFee319 132125 (319*178305)
 rw[show(319:ℕ)*178305=319*178305-0 from rfl,SQVolume] at h
 change 1542127411041260≤262144*5871066058+finrank k (whole ρ fam) at h
 omega

theorem whole_physical(ρ:K →+* k)(fam:Family):
  whole ρ fam≤physical k 430 190 190 132125 (319*178305):=
 fun _ h=>facetPhysical (cutFrame:=cutSQ) (by decide:cutSQ.zBound≤190) h.1

def atlas(E:Type)[Field E]:=
 restrictSupport E (↑(Bevel.Tilt.Mix.tiles 430 190 cutSQ 541):Set Shape)
instance atlas_finite:Module.Finite E (atlas E):=Module.Finite.of_basis (basisRestrictSupport E _)

theorem mem_atlas{P:MvPolynomial Coord E}:
  P∈atlas E↔ ∀i∈P.support,i∈Bevel.Tilt.Mix.tiles 430 190 cutSQ 541:=
 mem_restrictSupport_iff E

theorem atlas_size(E:Type)[Field E]:finrank E (atlas E)=66570128:=by
 rw[atlas,finrank_eq_card_basis (basisRestrictSupport E _)]
 rw[←sq_size]
 exact Fintype.card_coe _

theorem atlas_small{P:MvPolynomial Coord E}(h:P∈flat.frame E 292 128):
  P∈atlas E:=by
 refine mem_atlas.mpr fun x hx=> ?_
 have hd:x.degree≤292:=(le_totalDegree hx).trans (flat_mem.mp h).1
 have hi:ord x≤128:=(highest Fin.val P _ hx).trans (flat_mem.mp h).2
 rw[Bevel.Tilt.Mix.tile,Bevel.Tilt.Mix.pass]
 dsimp only[cutSQ]
 rw[ord_eq] at hi ⊢
 exact⟨by omega,by omega,⟨by omega,by omega,by omega,Or.inr (by unfold Bevel.Tilt.Mix.second;dsimp[cutSQ];omega)⟩,by omega⟩

theorem atlas_partial(h:F∈Ordinary.left ρ fam):
  pderiv 3 (pderiv 3 (toE F))∈atlas E:=by
 have hf:toE F∈flat.frame E 292 128:=vault_cap h
 have hp {R:MvPolynomial Coord E} (hr:R∈flat.frame E 292 128):
   pderiv 3 R∈flat.frame E 292 128:=by
  obtain⟨ha,hb⟩:=flat.mem_frame.mp hr
  exact flat.mem_frame.mpr ⟨(ha.pd 3).mono (Nat.sub_le ..),(hb.pd 3).mono (Nat.sub_le ..)⟩
 exact atlas_small (hp (hp hf))

def decodeAt(y:K→ Coord→E):MvPolynomial Coord E →ₗ[E] (K→E):=
 LinearMap.pi fun z=>(MvPolynomial.aeval (y z)).toLinearMap

theorem decodeAt_apply(y:K→ Coord→E)(P:MvPolynomial Coord E)(z:K):
  decodeAt y P z=eval (y z) P:=by
 change aeval (y z) P=_
 rw[aeval_eq_eval]

theorem sample_inside(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](ρ:K →+* k)(fam:Family):
  Submodule.span E (Stationary.readings E ρ fam '' (Ordinary.left ρ fam:Set (Form k))) ≤
   (atlas E).map (decodeAt (fieldJet E ρ fam)):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨F,hF,rfl⟩
 refine⟨_,atlas_partial hF,?_⟩
 exact funext (fun z=>decodeAt_apply _ _ z)

def spanWhole(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)(fam:Family):=
 Submodule.span E (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) ''
  (whole ρ fam:Set (Form k)))

theorem span_inside(E:Type)[Field E][Algebra (Polynomial k) E]
  (ρ:K →+* k)(fam:Family):spanWhole E ρ fam≤atlas E:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨F,hF,rfl⟩
 apply mem_atlas.mpr
 intro x hx
 exact(series_mem.mp hF.1 _ (MvPolynomial.support_map_subset _ _ hx)).1

variable[CharP k 2130706433]

theorem rank_trade(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](ht:T⊆fam.labels)(fit:Fits fam 132125)
  (ρ:K →+* k):
  Stationary.sliceRank E ρ fam T (Ordinary.left ρ fam)+finrank E (spanWhole E ρ fam) ≤
   66570128:=by
 rw[←atlas_size E]
 let f:=(onLabels T).comp (decodeAt (fieldJet E ρ fam))
 refine rank_space (atlas E) (spanWhole E ρ fam) f _ (span_inside E ρ fam) ?_ ?_
 · suffices h:spanWhole E ρ fam≤LinearMap.ker f from
    fun v hv=>LinearMap.mem_ker.mp (h hv)
   apply Submodule.span_le.mpr
   rintro _ ⟨F,hF,rfl⟩
   apply LinearMap.mem_ker.mpr
   funext z
   have hm:=whole_physical ρ fam hF
   have hh:=((physical_iff Dp).mp hm).2
   have he:=sample_order (E:=E) (F:=F) (j:=0) (g:=46180) (ht z.property)
    (fit _ (ht z.property)) Dp (by rw[mul_zero,add_zero];exact hh)
    (mem_vault.mp hF.2).2
   exact thick_one.mp he
 unfold f
 rw[Submodule.map_comp]
 exact Submodule.map_mono (sample_inside E ρ fam)

theorem complement(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](ht:T⊆fam.labels)(fit:Fits fam 132125)
  (ρ:K →+* k):
  46180*Stationary.sliceRank E ρ fam T (Ordinary.left ρ fam) ≤
   11538178132+finrank k (twice ρ fam):=by
 have hr:=(whole_rank ρ fam).trans
  (height_rank_cut E (whole ρ fam) (Δ:=46180) (whole_physical ρ fam))
 change 3062670332908≤46180*finrank E (spanWhole E ρ fam)+finrank k (twice ρ fam) at hr
 have hs:=rank_trade E ht fit ρ
 omega


theorem dichotomy(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](ht:T⊆fam.labels)(fit:Fits fam 132125)
  (ρ:K →+* k):
  (∃F:Form k,Ordinary.RawSeed ρ fam F∧ ∀z∈T,Stationary.readings E ρ fam F z=0) ∨
   3757515288≤finrank k (twice ρ fam):=by
 by_cases hr:Stationary.sliceRank E ρ fam T (Ordinary.left ρ fam)≤331218
 · exact Or.inl (Stationary.seed E ht fit hr)
 right
 have he:=complement E ht fit ρ
 omega

end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open ProximityPrize.Benchmark Koala73.Protocol
open Aster71.Bevel.Tilt.Mix
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{F G:Form k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{fam:Family}{ρ:K →+* k}
variable[CharP k 2130706433]
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
def atlasRank(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](ρ:K →+* k)(fam:Family)(T:Finset K):=
 finrank E (((atlas E).map (decodeAt (fieldJet E ρ fam))).map (onLabels T))



def rawRead(P:Polynomial k)(n:ℕ):Form k →ₗ[k] (Fin n→k) where
 toFun F j:=(eval (state P) F).coeff j.val
 map_add' F G:=by
  funext j
  rw[eval_add,Polynomial.coeff_add,Pi.add_apply]
 map_smul' c F:=by
  funext j
  rw[inner_smul,eval_mul,eval_C,Polynomial.coeff_C_mul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]




end
end
end Aster71.Contact.JointSeed.Common
end
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Common
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open ProximityPrize.Benchmark Koala73.Protocol
open Aster71.Bevel.Tilt.Mix
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{F G:Form k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{fam:Family}{ρ:K →+* k}
private theorem plane_rate(u:ℕ)(hp:0<u)(hu:u≤151):
  mid_projectedCost 326 u (2*(326-1)) (2*u-1)≤((1754233213500000*u:ℕ):ℚ):=by
 let v:ℚ:=((2*u-1:ℕ):ℚ)
 have hv:v+1=2*(u:ℚ):=by
  unfold v
  exact_mod_cast (show 2*u-1+1=2*u by omega)
 have hv₀:0≤v:=by unfold v;positivity
 have hv₁:v≤2*(u:ℚ):=by linarith
 have hu':(u:ℚ)≤151:=by exact_mod_cast hu
 have hh:0≤2*(326:ℚ)-u:=by linarith
 have hh':0≤2*(650:ℚ)-v:=by linarith
 have hd:2*(650:ℚ)-v≤1304-2*u:=by linarith
 unfold mid_projectedCost mid_planeFee
 simp only[show 2*(326-1:ℕ)=650 from rfl,Nat.cast_mul,Nat.cast_ofNat]
 have aux:(1956-3*(u:ℚ))*u≤(1956-3*151:ℚ)*151:=by
  nlinarith [mul_nonneg (show(0:ℚ)≤151-u by linarith)
   (show(0:ℚ)≤1956-3*(151+u) by linarith)]
 change (7729500000:ℚ)*((2*326-u)*v^2+2*u*v*(2*650-v))/4≤_
 calc
  _≤(7729500000:ℚ)*((2*326-u)*(2*u)^2+2*u*(2*u)*(1304-2*u))/4:=by
   gcongr<;>linarith
  _=7729500000*((1956-3*(u:ℚ))*u)*u:=by ring
  _≤7729500000*((1956-3*151:ℚ)*151)*u:=by gcongr
  _=_:=by ring

variable{R:Form k}{y:K→ Coord→E}{T:Finset K}


end Aster71.Contact.JointSeed.Common
end
