import ProximityPrize.SubmissionLower.EntryOrbit
import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.EntrySolid
import ProximityPrize.SubmissionLower.Gather18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
theorem PolyBox.mid_short(h:PolyBox k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤593):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤593:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,2372,1180000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (593*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
end
section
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
  (hn:0<n)(hs:s≤37223)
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
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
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
 7745500000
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
 have hc':(r.c:ℚ)+1≤117879:=by exact_mod_cast (show r.c+1≤117879 by have:=hr.tight;omega)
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
  apply he.contains (hs.ordinary_charge _) (t:=1) (by decide)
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
   refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
    (by decide) hs.second ?_ hs.vertical hR
    (chart_two hbase hR hm.prime (outside hm.prime (ha.silent (by decide))) h₃
     (Or.inl (Plane.short_top k)))
   intro i
   rw[hs.first,mul_one]
   exact hwidth
  apply hneq
  have heavy:Heavy B₀ P S j₀ s v₀ 6 C₀ r.surface:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact heavy.mid_singular hr (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hsep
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
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem mid_graph_count[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤19)(hv:0<v₀)(hv':v₀≤3)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e)
  (h₂:pderiv 2 (pderiv 3 R)≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤571500000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decomp hm.law hv hv' hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at h₂
  exact h₂
 have hg:=Graph.mid_regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb hs (by omega) hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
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
theorem mid_graph_count(g:MidConcrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤19)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→secondCost m v≤A):
  (T.card:ℚ)≤571500000000000*A+mid_discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[mid_discard,←hg.mid_convert]
 exact(h.model hg.toRoom).mid_graph_count g.properties (g.jets_at h.inside)
  g.rates (h.mid_unit g.toMidSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
 {S A:Finset (Form k)}{y:K→ Coord→E}
variable{v s m b u n r t c ε:ℕ}{bs:List ShiftBand18}{T:Finset K}
theorem nb05{P:MvPolynomial Coord E}(hP:3∉P.vars):idx P≤2*P.totalDegree:=by
 apply cap_equiv.mpr
 intro j hj
 have he:=le_totalDegree hj
 change j.degree≤P.totalDegree at he
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum] at he
 rw[Finsupp.weight_eq_sum]
 refine(sum_le_sum (g:=fun i=>2*(j i•(1:ℕ))) (fun i hi=> ?_)).trans ?_
 · simp only[smul_eq_mul,mul_one,mul_comm 2]
   by_cases h₀:j i=0
   · simp[h₀]
   have hn:i≠3:=by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨j,hj,Finsupp.mem_support_iff.mpr h₀⟩)
   exact Nat.mul_le_mul_left _ (show i.val≤2 by omega)
 rw[←mul_sum]
 exact Nat.mul_le_mul_left _ he
def naO5(b u:ℕ):=
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 na2u (7745500000*((2*m-u)*v^2+2*u*v*(2*s-v))) (4*unit18)
theorem naO5.sound(b u:ℕ):
  mid_projectedCost (max b (u+1):ℕ) u (2*(max b (u+1)-1)) (2*u-1) ≤
   ((unit18*naO5 b u:ℕ):ℚ):=by
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 have h₁:u≤2*m:=by unfold m;omega
 have h₂:v≤2*s:=by unfold v s m;omega
 have hx:7745500000*((2*m-u)*v^2+2*u*v*(2*s-v))≤4*unit18*naO5 b u:=
  na2u.mul _ _ (by decide)
 have hx':=(Nat.cast_le (α:=ℚ)).mpr hx
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂] at hx'
 push_cast at hx'
 rw[Nat.cast_mul]
 change mid_projectedCost m u s v≤_
 unfold mid_projectedCost mid_planeFee
 rw[Nat.cast_ofNat]
 linarith only[hx']
variable{D:Form k}{z:ℕ}
def tiny18(b u n:ℕ):Prop:=
 b≤20∧u≤5 ∧
 571500000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+mid_discard b u≤((unit18*n:ℕ):ℚ) ∧
 (u=5→571500000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+mid_discard b u≤((unit18*n:ℕ):ℚ))
instance:Decidable (tiny18 b u n):=by unfold tiny18;infer_instance
theorem Packet18.tiny(h:Packet18 E ρ fam F env)(a:Atom F H)
  (i:Full fam jets (toE H) b u T)(hc:tiny18 b u n):T.card≤unit18*n:=by
 have hl:=i.low
 obtain⟨hb,hu,h₁,h₂⟩:=hc
 have hf:=(h.box a).mid_short (by decide) (i.degree.le.trans (by omega))
 let A:=(((unit18*n:ℕ):ℚ)-mid_discard b u)/571500000000000
 have ha:firstCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by unfold A;linarith only[h₁]
 have hq (hd:pderiv 2 (pderiv 3 (toE H))≠0) (hv:3≤u-2):
   secondCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by
  unfold A
  linarith only[h₂ (show u=5 by omega)]
 have ht:=i.mid_graph_count env hf
  (show u=u-2+2 by omega) (show graphSpeed b u≤19 by unfold graphSpeed;omega)
  (by omega) (by omega) (by unfold graphSpeed;omega) (le_max_right ..) ha hq
 exact(Nat.cast_le (α:=ℚ)).mp (ht.trans_eq (by unfold A;ring))
theorem Packet18.plane(h:Packet18 E ρ fam F env)(a:Atom F H)
  (i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) T)
  (hi:3∉(toE H).vars):
  T.card≤unit18*naO5 H.totalDegree (Raw.index H):=by
 have hb:=(degree_factor h.seed.ne a.divides).trans h.seed.low
 have hu:=(index_factor h.seed.ne a.divides).trans h.seed.thin
 have hpos:=a.positive
 have ht:=i.mid_projected env (h.box a) (by decide) a.positive hi
  (le_max_left H.totalDegree (Raw.index H+1)) (by omega) (by omega)
 exact Nat.cast_le.mp (ht.trans (naO5.sound ..))
def na0B(b u r t z n:ℕ):Prop:=
 tiny18 b u n∨ ∃s v c ε bs,naV3 b u r t z n s v c ε bs
theorem Minimal18.pay(h:Minimal18 E ρ fam F env)(a:Atom F H)
  (hp:Prior (toE D) fam.labels jets 144500 63000 r t z)(hi:3∈(toE H).vars)
  (he:na0B H.totalDegree (Raw.index H) r t z n):
  (sites fam jets D H).card≤unit18*n:=by
 rcases (sites fam jets D H).eq_empty_or_nonempty with hx|hx
 · simp[hx]
 have i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) (sites fam jets D H):=
  ⟨a.typeCap,fun _ hz=>(site_mem.mp hz).1.1,hx,fun _ hz=>(site_mem.mp hz).2⟩
 rcases he with he|⟨s,v,c,ε,bs,he⟩
 · exact h.tiny a ⟨i,hi,he.1.trans (by decide)⟩ he
 exact h.quote hp (fun _ hz=>(site_mem.mp hz).1.2) i hi (h.accessible a hi)
  (degree_factor h.seed.ne a.divides) (index_factor h.seed.ne a.divides)
  (h.box a) (by decide) he
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
 {S A:Finset (Form k)}{y:K→ Coord→E}
variable{D:Form k}{b u n r t z w:ℕ}
def na3k(u:ℕ):ℕ:=
 match u with
 | 3=>63 | 4=>62 | 5=>60 | 6=>59 | 7=>57 | 8=>56 | 9=>54
 | 10=>52 | 11=>50 | 12=>47 | 13=>44 | 14=>40 | 15=>34
 | 16=>28 | 17=>21 | 18=>15 | 19=>9 | _=>0
def nav4(b u:ℕ):Prop:=
 3≤u∧u≤3*b∧b≤na3k u∧(u=3→13≤b)∧(u=4→6≤b)
instance:Decidable (nav4 b u):=by unfold nav4;infer_instance
def naq7(fam:Family)(y:K→ Coord→E)(F:Form k):Prop:=
 ∀H:Form k,Atom F H→3∈(toE H).vars→nav4 H.totalDegree (Raw.index H) →
  (hits fam y H).card≤unit18*(3130*Raw.index H)
def na2s(b u t z n:ℕ):=
 ∃x j,x≤n∧j≤t∧na0B b u ((j+2)/3) j z x
def naU3(b u n:ℕ):=
 (nav4 b u∧3130*u≤n)∨na2s b u 0 0 n
def red18:Prop:=
 ∀b u:ℕ,0<b→ b≤251→3≤u→u≤32→u≤3*b →
  (∀d:ℕ,0<d→d≤b→nat4 d u 400)→naU3 b u (max (3130*u) (nan6 b u 400))
def naL6(b u t z n:ℕ):=
 (u≤2*b→naO5 b u≤n)∧(3≤u →
  naU3 b u n∨na2s b u t z n ∨
  b≤251∧(nan6 b u 400≤n∨10≤u∧nan6 b u z≤n))
namespace Minimal18
variable(h:Minimal18 E ρ fam F env)
include h
theorem routed(a:Atom F H)(hp:Prior (toE D) fam.labels jets 144500 63000 r t z)
  (ht:t≤3*r)(hi:3∈(toE H).vars)(he:na2s H.totalDegree (Raw.index H) t z n):
  (sites fam jets D H).card≤unit18*n:=by
 obtain⟨x,j,hx,hj,he⟩:=he
 exact(h.pay a (hp.narrow le_rfl le_rfl (by omega) hj le_rfl) hi he).trans
  (Nat.mul_le_mul_left _ hx)
theorem allHits(a:Atom F H)(hi:3∈(toE H).vars)(hw:naq7 fam jets F)
  (he:naU3 H.totalDegree (Raw.index H) n):(hits fam jets H).card≤unit18*n:=by
 rcases he with ⟨h₀,h₁⟩|ht
 · exact(hw H a hi h₀).trans (Nat.mul_le_mul_left _ h₁)
 have hp:Prior (toE 1) fam.labels jets 144500 63000 0 0 0:=by
  rw[map_one]
  exact Prior.none ..
 rw[←sites_one]
 exact h.routed a hp (by decide) hi ht
theorem paidRich(a:Atom F H)(hr:Rich18 fam jets 400 H)(hw:naq7 fam jets F)
  (price:red18):(hits fam jets H).card≤unit18*(3130*Raw.index H):=by
 have hp:=h.prior a hr
 have h₂:=index_le_degree H
 have h₃:3≤Raw.index H:=(a.typeCap (E:=E)).mem_index hr.1
 have he:=price H.totalDegree (Raw.index H) a.degree_pos hr.2.1 h₃
  (env.toMidSetup.na6R hp h₂) h₂ (fun d hd hd'=>env.toMidSetup.na0G
   (hp.narrow le_rfl le_rfl hd' le_rfl le_rfl) hd a.positive)
 have hx:=h.allHits a hr.1 hw he
 rcases le_total (3130*Raw.index H) (nan6 H.totalDegree (Raw.index H) 400) with hl|hl
 · rw[max_eq_right hl] at hx
   exact False.elim (hr.2.2.not_ge hx)
 rwa[max_eq_left hl] at hx
theorem paidOut(a:Atom F H)(hp:Prior (toE D) fam.labels jets 144500 63000 r t z)
  (ht:t≤3*r)(hw:naq7 fam jets F)
  (hf:¬ Rich18 fam jets 400 H)(hz:10≤Raw.index H→ ¬ Rich18 fam jets z H)
  (he:naL6 H.totalDegree (Raw.index H) t z n):
  (sites fam jets D H).card≤unit18*n:=by
 have hs:=card_le_card (sites_subset fam jets D H)
 by_cases hi:3∈(toE H).vars
 · have h₃:3≤Raw.index H:=(a.typeCap (E:=E)).mem_index hi
   rcases he.2 h₃ with h₀|h₀|⟨hb,h₀|⟨hu,h₀⟩⟩
   · exact hs.trans (h.allHits a hi hw h₀)
   · exact h.routed a hp ht hi h₀
   · refine hs.trans ((le_of_not_gt ?_).trans (Nat.mul_le_mul_left _ h₀))
     exact fun hm=>hf ⟨hi,hb,hm⟩
   refine hs.trans ((le_of_not_gt ?_).trans (Nat.mul_le_mul_left _ h₀))
   exact fun hm=>hz hu ⟨hi,hb,hm⟩
 have h₂:=nb05 hi
 rw[base_degree,base_index] at h₂
 rcases (hits fam jets H).eq_empty_or_nonempty with hx|hx
 · exact hs.trans (by simp[hx])
 have i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H):=
  ⟨a.typeCap,filter_subset _ _,hx,fun _ hz=>(mem_filter.mp hz).2⟩
 exact hs.trans ((h.plane a i hi).trans (Nat.mul_le_mul_left _ (he.1 h₂)))
end Minimal18
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open Layers Tests
open scoped Classical
variable{b u d n x m p:ℕ}
def na6x(b u:ℕ):=max (3130*u) (nan6 b u 400)
def na6y(b u e:ℕ):Bool:=
 if e=0 then decide (nav4 b u)
 else if e=1 then decide (tiny18 b u (na6x b u))
 else decide (naV3 b u 0 0 0 (na6x b u) (originRate b u) 0 0 e [])
theorem na6y.correct(hh:na6y b u x):naU3 b u (na6x b u):=by
 unfold na6y at hh
 split at hh
 · exact .inl ⟨of_decide_eq_true hh,le_max_left ..⟩
 refine .inr ⟨_,0,le_rfl,le_rfl,?_⟩
 split at hh
 · exact .inl (of_decide_eq_true hh)
 exact .inr ⟨_,0,0,x,[],of_decide_eq_true hh⟩
def nak0(u:ℕ):ℕ→ℕ→ℕ→Bool
 | _,_,0=>true
 | x,p,n+1=>na6y x u (p%100000000000) &&
  nak0 u (x+1) (p/100000000000) n
theorem nak0.valid(he:nak0 u x p n)(hl:x≤b)(hh:b<x+n):
  naU3 b u (na6x b u):=by
 induction n generalizing x p with
 | zero=>omega
 | succ n ih=>
  rw[nak0,Bool.and_eq_true] at he
  rcases eq_or_lt_of_le hl with rfl|h
  · exact na6y.correct he.1
  exact ih he.2 h (by omega)
def naq0(u:ℕ):Prop:=
 ∀b:ℕ,0<b→ b≤251→u≤3*b →
  (∀d:ℕ,0<d→d≤b→nat4 d u 400)→naU3 b u (na6x b u)
theorem nak0.limit(x p n:ℕ)(he:nak0 u x p n)(hd:3*x≤u+2)
  (hn:0<x+n)(top:¬ nat4 (x+n) u 400):naq0 u:=by
 intro b hb hb' hu hf
 apply valid he (by omega)
 exact lt_of_not_ge (fun h=>top (hf _ hn h))
end Aster71.Contact
end
end
