import ProximityPrize.SubmissionLower.EntryFresh
import ProximityPrize.SubmissionLower.SmoothSeven107
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.SurfaceOrbit
import ProximityPrize.SubmissionLower.SurfaceCurve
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
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
open Polynomial in
theorem Orbit.mid_check_iff(h:Orbit φ M d δ)(g:Orbit φ N d δ)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hn:2*y≤n):
  φ (M.mid_check d b ι u n y)=0↔φ (N.mid_check d b ι u n y)=0:=by
 have hh (L₁:Motion E Coord) (hz:Orbit φ L₁ d δ):
   Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
    ((translate ι u b.P).map (baseMap φ) -
     (translate ι u b.Q).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n)
    ((translate ι u b.R).map (baseMap φ) -
     (translate ι u b.S).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n) n:=
  ⟨hz.denom,defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
   defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
 have he:y+b.d+(y-b.d)≤n:=by omega
 unfold Motion.mid_check
 rw[(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]

theorem Parallel.mid_check(h:Parallel d P M N)(hp:Q.IsPrime)(hle:P≤Q)
  (hm:M.D∉Q)(hn:N.D∉Q)(ht:Tangent (M.differential d) Q)
  (hM:Normal d M)(hN:Normal d N)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hlen:2*y≤n):
  M.mid_check d b ι u n y∈Q↔N.mid_check d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh ht hm' (by rw[show M.differential d M.D=M.D*M.R from hM,map_mul])
 have he (A:MvPolynomial Coord E):φ (N.differential d A)=φ N.D*δ (φ A):=by
  have h₀:=RingHom.mem_ker.mp (hle (h A))
  rw[map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
  exact mul_left_cancel₀ hm' h₀.symm
 have hn':φ N.D≠0:=hn
 have hg:Orbit φ N d δ:=by
  refine⟨he,hn',mul_left_cancel₀ hn' ?_⟩
  rw[←he,show N.differential d N.D=N.D*N.R from hN,map_mul]
 exact hδ.mid_check_iff hg hv hc b ι u hy hlen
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
theorem mid_linearSixCurve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 6)
  (htop:Clipped.endWeight H≤1)
  (hs:Speeds B₁ l s 4)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(split_linear htop).1
 have hx:=fun z hz=>simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
 have h₂:(simple H d₀).Small B₁.T 4:=by
  rw[hs.second]
  exact simple_small hm.index (after_index 3) Dp Dp
 have hc:=(simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.mid_all hr hn hl ?_
 simpa only[Motion.flow,simple,eval_X] using hj.values
end Aster71.Coast
end
noncomputable section
namespace Aster71.Swell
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
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem mid_linearSixSurface(hm:Model B₁ H b 6)
  (htop:Clipped.endWeight H≤1)(g:MidConcrete k₀ family J)
  (hx:Tile B₁ s 4)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117768/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117768^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.mid_linearSixCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117768:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117768:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end Aster71.Swell
end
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
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
section
structure MidSleek(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 7
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.MidBasis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}

theorem MidSleek.reconstruct(h:MidSleek P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P₀ h.heavy.prime
 have hD:φ (scalarMotion d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem MidSleek.closed(h:MidSleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:4≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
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
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*7*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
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
  (b:=60000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(4:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply simple_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
section
variable{steps extra price:ℕ}
theorem mid_reserveSimple(hr:r.Valid b.d)(hb:b₀≤28)(hs:s≤54):
  ∃extra steps,MidReserveFresh r b.d b₀ s (mid_freshRate b₀ s) extra steps ∧
   63000≤r.surface+extra:=by
 obtain⟨extra,steps,h⟩:=mid_reserve_fresh hr hb hs
 by_cases hh:63000≤r.surface+extra
 · exact⟨extra,steps,h,hh⟩
 have hc:r.c+1≤117768:=hr.bounds.2.2.2.2.1
 have he:r.surface+(63000-r.surface)=63000:=by omega
 refine⟨63000-r.surface,steps,⟨?_,?_,h.size,h.positive,h.tangent⟩,he.ge⟩
 · rw[he]
   exact(Nat.mul_le_mul_right _ hc).trans ((by decide:117768*63000≤87923^2).trans (Nat.pow_le_pow_left (mid_freshRate_floor _ _) 2))
 · exact h.room.trans (Nat.mul_le_mul_left _ (by omega))

theorem Heavy.mid_simpleFresh[CharP E 2130706433]
  (spec:MidReserveFresh r b.d b₀ s price extra steps)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(simple R d).Regular d (j₀ z))
  (hcost:63000≤r.surface+extra)
  (hs:Speeds B₀ l s v₀)(h₁:(simple R d).Small B₀.S s)
  (h₂:(simple R d).Small B₀.T v₀)
  (hv:4≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤28)
  (hsep:pderiv 3 R∉D)
  (hf:(simple R d).mid_check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((simple R d).differential d) D∧(simple R d).mid_check d b ι u n r.x∈D:=by
 let M₀:=simple R d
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
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤83000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤83000:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 62250:=by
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
theorem JetData.mid_simple_surface[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s 4)
  (hdeg:Law R 3 b₀ 6)(htop:Clipped.endWeight R≤1)(hmax:b₀≤28)
  (hb₀:b₀-1≤ s)(hs':4≤ s)(hmax':s≤54):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_freshRate b₀ s:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 7:=hdeg.second Dp
 have hf:=h.mid_ambientFresh hb hr ⟨ht,Or.inl Dp⟩ hq (hdeg.ordinary.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
 have h₂:(simple R d).Small B₀.T 4:=by
  rw[hs.second]
  exact simple_small hdeg.index (after_index 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(split_linear htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=mid_linearSixCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,hcost⟩:=mid_reserveSimple hr hmax hmax'
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 4 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).mid_check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈P:=
  (simple_parallel d R P).mid_check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.mid_simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
 have hI:MidSleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 4 R:=
  ⟨hH.mid_weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end
section
structure MidSteadyJet(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 9
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.MidBasis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}

theorem MidSteadyJet.reconstruct(h:MidSteadyJet P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P₀ h.heavy.prime
 have hD:φ (scalarMotion d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem MidSteadyJet.closed(h:MidSteadyJet D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:3≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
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
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*9*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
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
  (b:=100000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(3:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply steady_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
section
variable{steps extra price:ℕ}
theorem Heavy.mid_fiveFresh[CharP E 2130706433]
  (spec:MidReserveFresh r b.d 25 48 price extra steps)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(simple R d).Regular d (j₀ z))
  (hcost:63000≤r.surface+extra)
  (hs:Speeds B₀ l s v₀)(h₁:(simple R d).Small B₀.S s)
  (h₂:(simple R d).Small B₀.T v₀)
  (hv:3≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀=15)(hsize:s=14)
  (hsep:pderiv 3 R∉D)
  (hf:(simple R d).mid_check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((simple R d).differential d) D∧(simple R d).mid_check d b ι u n r.x∈D:=by
 let M₀:=simple R d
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
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤62000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤62000:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 62250:=by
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
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*62000:=by
  have hw:=spec.tangent
  have hp:b₀*((37233*37233+2*37233)*s)≤ steps*62000:=by
   rw[hbnd,hsize]
   omega
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans hp
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end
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
theorem mid_linearFiveCurve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 5)
  (htop:Clipped.endWeight H≤1)
  (hs:Speeds B₁ l s 3)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(split_linear htop).1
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
noncomputable section
namespace Aster71.Swell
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
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem mid_linearFiveSurface(hm:Model B₁ H b 5)
  (htop:Clipped.endWeight H≤1)(g:MidConcrete k₀ family J)
  (hx:Tile B₁ s 3)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117768/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117768^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.mid_linearFiveCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117768:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117768:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end Aster71.Swell
end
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
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
theorem JetData.mid_steadyFive[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s 3)
  (hdeg:Law R 3 b₀ 5)(htop:Clipped.endWeight R≤1)(hmax:b₀≤28)(hb₁:b₀=15)(hs₀:s=14)
  (hb₀:b₀-1≤ s)(hs':3≤ s)(hmax':s≤54):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_freshRate 25 48:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.mid_ambientFresh hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.ordinary.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
 have h₂:(simple R d).Small B₀.T 3:=by
  rw[hs.second]
  exact simple_small hdeg.index (after_index 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(split_linear htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=mid_linearFiveCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,hcost⟩:=mid_reserveSimple hr (by decide:25≤28) (by decide:48≤54)
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 3 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).mid_check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈P:=
  (simple_parallel d R P).mid_check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.mid_fiveFresh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.ordinary hb₁ hs₀ hsep haux
 have hI:MidSteadyJet D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 3 R:=
  ⟨hH.mid_weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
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
theorem mid_linearSevenCurve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 7)
  (htop:Clipped.endWeight H≤1)
  (hs:Speeds B₁ l s 5)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(split_linear htop).1
 have hx:=fun z hz=>simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
 have h₂:(simple H d₀).Small B₁.T 5:=by
  rw[hs.second]
  exact simple_small hm.index (after_index 3) Dp Dp
 have hc:=(simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.mid_all hr hn hl ?_
 simpa only[Motion.flow,simple,eval_X] using hj.values
end Aster71.Coast
end
noncomputable section
namespace Aster71.Swell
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
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem mid_linearSevenSurface(hm:Model B₁ H b 7)
  (htop:Clipped.endWeight H≤1)(g:MidConcrete k₀ family J)
  (hx:Tile B₁ s 5)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117768/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117768^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.mid_linearSevenCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117768:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117768:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end Aster71.Swell
end
noncomputable section
namespace Aster71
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
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
theorem JetData.mid_steadySeven[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s 5)
  (hdeg:Law R 3 b₀ 7)(htop:Clipped.endWeight R≤1)(hmax:b₀≤28)
  (hb₀:b₀-1≤ s)(hs':5≤ s)(hmax':s≤54):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_freshRate b₀ s:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.mid_ambientFresh hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.ordinary.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
 have h₂:(simple R d).Small B₀.T 5:=by
  rw[hs.second]
  exact simple_small hdeg.index (after_index 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(split_linear htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=mid_linearSevenCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,hcost⟩:=mid_reserveSimple hr hmax hmax'
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 5 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).mid_check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈P:=
  (simple_parallel d R P).mid_check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.mid_simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
 have hI:MidSteadyJet D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 5 R:=
  ⟨hH.mid_weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
theorem Heavy.coupled_scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:26000<p)(hr:49000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤292)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:Still D P 26000 H:=
  h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=26000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤292:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]

end
end Aster71
end

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
section
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem Heavy.coupled_implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:26000<p)
  (hr:49000≤ m)
  (hQ:Law Q 3 b w)
  (hc:Controlled B (M.differential d) T j s v)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤292)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤292)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.coupled_scalar_tangent hs hc hp hr hH hH' (hQ.ordinary.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩

end
section
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem Parallel.coupled_check(h:Parallel d P M N)(hp:Q.IsPrime)(hle:P≤Q)
  (hm:M.D∉Q)(hn:N.D∉Q)(ht:Tangent (M.differential d) Q)
  (hM:M.differential d M.D-M.D*M.R∈P)(hN:Normal d N)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hlen:2*y≤n):
  M.mid_check d b ι u n y∈Q↔N.mid_check d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh ht hm' (by
  have he:=RingHom.mem_ker.mp (hle hM)
  rwa[map_sub,map_mul,sub_eq_zero] at he)
 have he (A:MvPolynomial Coord E):φ (N.differential d A)=φ N.D*δ (φ A):=by
  have h₀:=RingHom.mem_ker.mp (hle (h A))
  rw[map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
  exact mul_left_cancel₀ hm' h₀.symm
 have hn':φ N.D≠0:=hn
 have hg:Orbit φ N d δ:=by
  refine⟨he,hn',mul_left_cancel₀ hn' ?_⟩
  rw[←he,show N.differential d N.D=N.D*N.R from hN,map_mul]
 exact hδ.mid_check_iff hg hv hc b ι u hy hlen

theorem Heavy.coupled_parallel(h:Heavy B P T j s v l a 49000)(hs:Speeds B l s v)
  (hu:s≤582)(hM:M.Small B.S s)(hN:N.Small B.S 582)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.ordinary_charge _) (t:=1) Dp ?_ ?_
  · have h₀:=total_of_cap (hN.denom.mul (hM.velocity i))
    have h₁:=total_of_cap (hM.denom.mul (hN.velocity i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
   mul_left_comm,sub_self]
 intro A
 unfold Motion.differential
 rw[dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)

theorem Heavy.coupled_rate(h:Heavy B P T j s v l a 49000)(hs:Speeds B l s v)
  (hu:s≤582)(hM:M.Small B.S s)
  (hm:∀z∈T,M.Regular d (j z)):
  M.differential d M.D-M.D*M.R∈P:=by
 rw[hs.first] at hM
 refine h.contains (hs.ordinary_charge _) (t:=1) Dp ?_ ?_
 · have h₀:=total_of_cap (dr_cap d M.D M.v hM.denom hM.velocity hM.denom)
   have h₁:=total_of_cap (hM.denom.mul hM.rate)
   have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
   rw[Motion.differential]
   omega
 intro z hz
 rw[thick_one,aeval_eq_eval,map_sub,map_mul,Motion.differential,
  dr_eval _ _ _ _ (hm z hz).velocity,(hm z hz).rate,sub_self]

end
end Aster71
end
section CoupledCoupledStableProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}

variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}

structure CoupledStable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(limit:ℕ:=50000):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 251
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P

theorem CoupledStable.reconstruct{limit:ℕ}(h:CoupledStable P T basis ι u d j n r B l s v Q limit)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤49584)(hn₀:49000≤limit):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₀:1≤((r.c+1:ℚ)/l)*((limit:ℚ)/l):=by
  rw[div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  have hc:=hr.bounds.2.2.2.1
  exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide:49584*49584≤95000*49000).trans
   (Nat.mul_le_mul (by omega) hn₀))
 have hm:=h.heavy.moving h₀ h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end CoupledCoupledStableProof

noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
theorem coupled_scale_short(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:v=126)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*251*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 subst v
 have hh:(270000000:ℚ)*251≤(c+1:ℚ)*r*126^2:=
  calc
   _≤(95000:ℚ)*49000*126^2:=by norm_num
   _≤_:=mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only[hc']) hr' (by norm_num) (by positivity)) (by norm_num)
 calc
  _=270000000*251*(L*q^2):=by ring
  _≤((c+1:ℚ)*r*126^2)*(L*q^2):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring

theorem CoupledStable.closed{limit:ℕ}(h:CoupledStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:v₀=126)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) hl ht
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*251*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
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
  (b:=30000000*251*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply coupled_scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]

end Aster71
end
section CoupledOrbitRank
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

variable[Algebra k F][Infinite E]

theorem MidReconstruction.coupled_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((scalarMotion d R).differential d)
   ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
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
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]

end Aster71
end
end CoupledOrbitRank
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
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.coupled_closed(h:Trace B₀ D T j₀ l s v₀ (77989))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T 251)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:77250≤77989:=by decide
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(77989) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) Dp hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<77989:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤77989 by norm_num)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]

end Aster71
end
