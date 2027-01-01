import ProximityPrize.SubmissionLower.RibbonTiny
import ProximityPrize.SubmissionLower.PriceLeaves0
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.QuinticSupply
import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.Sky004
import ProximityPrize.SubmissionLower.TwoPane7112
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Iris71.Geo.Radial.Sea
class Mode where
 start:ℕ
 shift:ℕ
 tip:ℕ
 low:910≤ start
 long:40000≤tip
 small:shift≤128
variable[band:Mode]
def principal(l:ℕ):=779906530890254092*l-287018849304456831442
def opening:=band.start+band.shift
def baseCost:=opening*15246162770275635472368
noncomputable def density(_h a b:ℕ):ℚ:=
 ((principal opening:ℚ)-(baseCost:ℚ)*(1/a+1/b))/(band.start*88021*15356474362984:ℚ)
end Iris71.Geo.Radial.Sea
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
/- IrisRadialEnvelope -/
noncomputable section
namespace Iris71.Geo.Radial.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
def Site(g:Decoders)(w:K)(t:Finset K)(h:ℕ):Prop:=
 nae0 g w t (h+band.shift)∧1075≤h+band.shift∧h+band.shift≤5547 ∧
  band.start≤h∧2*(h+band.shift)≤3*h ∧
  Atlas71.Lift.HasMixedLift g w t (h+band.shift) (band.tip+h) (3*h)
def liftSpace(g:Decoders)(w:K)(t:Finset K)(h A B i:ℕ):System:=
 Atlas71.Physical.Mixed.bundle g w t A B 88021 28892 (band.tip+h) (3*h) (3*h) i
def rayRadius(h d m:ℕ):ℚ:=(10002+nai4 (h+band.shift))*d/((129/1000)*p7000*m:ℚ)
def WideValue:Prop:=
 ∀{g:Decoders} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Site g w t h→910≤h→h≤5547→Γ⊆t →
 0< m→ rayRadius h d m<1→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈thick ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (rayRadius h d m)*d*e+(e+(d:ℚ))*m
structure Tangent where
 μ:ℚ
 α:ℚ
 β:ℚ
 L:ℚ
 c:ℚ
 t:ℚ
 e:ℚ
structure Fits(r:Tangent) (q:Tray) (h:ℕ):Prop where
 a:0<q.a
 b:0<q.b
 A:0<q.A
 B:0<q.B
 first:q.a*(q.y*q.A+28892+(2*q.y-1)*14446)<p7000
 second:q.b*q.B<p7000
 Lpos:0<r.L
 Lbound:(10002+nai4 (h+band.shift):ℚ)≤r.L*((129/1000)*p7000)
 ebound:(band.tip+h:ℚ)≤r.e*(3*h)
 α:0≤r.α
 β:0<r.β
 c:0≤r.c
 t:0≤r.t
 leading:1≤r.μ*r.β
 square:r.c-2*(r.μ*r.β-1)*r.t≤(r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
 linear:(r.μ*r.β-1)*r.t^2-2*r.c*r.t≤8001/1000*r.α-4*r.L
 base:r.c*r.t^2≤4*r.L*r.α
 disc:89≤40*(r.μ*r.β-1)*(r.α+r.L)
 pole:r.β/p7000≤r.α+r.L
def envelope(r:Tangent)(q:Tray)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 let k:=(τ:ℚ)-j
 let d:=y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
 let v:=y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
 i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  Site g s t h→910≤h→h≤5547→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  Fits r (tray F A B) h →
  (∀z∈Γ,Regular F (jetH H) (botH H) (point g s z)) →
  r.μ*p7000*planeB F<(Γ.card:ℚ) →
  Q∈successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
  ¬F∣Q→(n+1:ℚ)≤(3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h d:ℕ}
  {P:Ideal R}{F:R}{G:Root F}{H:Raw}{L:ℚ},
  Site g s t h→910≤h→h≤5547→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  TwoLight P→On g s P Γ→(∀z∈Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
  6*planeY F*planeA F<p7000→(10002+nai4 (h+band.shift):ℚ)≤L*((129/1000)*p7000) →
  L*badDegree (planeX F) (planeY F)<1 →
  let m:ℚ:=badDegree (planeX F) (planeY F)
  let k:ℚ:=badHeight (planeY F) (planeA F) (planeB F)
  (Γ.card:ℚ)≤(cost (L*m)*m+1)*k+m
end
section
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
/- AtlasRayCubic71 -/
section
variable{x y v:ℚ}
theorem Fits.flat_bound(p:Fits r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/p7000)*x≤(89/10*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.Lpos p.α
 have hd:89/10≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[p.disc]
 have hb:89/10*x*y≤(r.μ*r.β-1)*x^2+89/10*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<89/10*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem Fits.flat_balanced(p:Fits r q h)
  (hp:10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/p7000)*x≤(10000001/1000000*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.Lpos p.α
 have hd:10000001/1000000≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[hp]
 have hb:10000001/1000000*x*y≤(r.μ*r.β-1)*x^2+10000001/1000000*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<10000001/1000000*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem Fits.cubic(p:Fits r q h)(hy:0≤y)(hx:0<x):
  0≤(r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
   ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y):=by
 have ha:0≤((r.μ*r.β-1)*x+r.c*y)*(x-r.t*y)^2:=
  mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
   (mul_nonneg p.c hy)) (sq_nonneg _)
 have hb:=mul_le_mul_of_nonneg_right p.square (show 0≤y*x^2 by positivity)
 have hc:=mul_le_mul_of_nonneg_right p.linear (show 0≤y^2*x by positivity)
 have hd:=mul_le_mul_of_nonneg_right p.base (show 0≤y^3 by positivity)
 simp only[div_eq_mul_inv] at hb ⊢
 linarith only[ha,hb,hc,hd]
theorem Fits.ceiling(p:Fits r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*(x+r.L*y)-y/p7000)*x^2≤((8001/1000*x+4*r.L*y)*y+x^2)*v):
  x≤r.α*y+r.β*v:=by
 have hu:0<(8001/1000*x+4*r.L*y)*y+x^2:=by have:=p.Lpos;positivity
 apply le_of_mul_le_mul_left _ hu
 linarith only[p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end
/- AtlasRayBad71 -/
section
theorem radius_cap{u:ℚ}(hp:0< m)
  (hu:(10002+nai4 (h+band.shift):ℚ)≤u*((129/1000)*p7000)):
  rayRadius h d m≤u*d/m:=by
 have h₀:0<(129/1000:ℚ)*p7000:=by unfold p7000;norm_num
 have h₁:0<(m:ℚ):=by positivity
 rw[rayRadius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
 linarith only[mul_le_mul_of_nonneg_right hu
  (show 0≤(d:ℚ)*m by positivity)]
theorem bad_price(v:WideValue):BadPrice:=by
 intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
 obtain⟨f,hf,he,hd,hz⟩:=exception_bound p ig ht l ha
 have hr:rayRadius h (badDegree (planeX F) (planeY F)) 1 ≤
   u*badDegree (planeX F) (planeY F):=by
  simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
 have hc:=v pk hl hh hs (by decide:0<1) (hr.trans_lt hm) hf he hd
  (fun z he=>hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
 simp only[Nat.cast_one,one_pow,mul_one] at hc
 dsimp only
 have hk:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (cost_mono hr hm)
   (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
  (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
 linarith only[hc,hk]
end
end
end Iris71.Geo.Radial.Sea
end
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101:Prop:=
 ∀{g:Decoders} {w:K} {t:Finset K} {h A B:ℕ},
 Site g w t h→910≤h→h≤5547→0<A→ A<p7000→0<B→B<p7000 →
 density h A B*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (Atlas71.Physical.Mixed.altitude 64426 88021 28892 (h+band.shift)),(Module.finrank Ω (liftSpace g w t h A B i):ℚ)
end Iris71.Geo.Radial.Sea
end
/- AtlasRayScale71 -/
noncomputable section
namespace Iris71.Geo.Radial.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
section
variable{M C v μ D E b l x:ℚ}
theorem cost_scale(hM:0<M)(hx:0<x)(he:M=x+l*D):
  (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2=(8001/1000*x+4*l*D)*M:=by
 have h:1-l*D/M=x/M:=by
  field_simp
  linarith
 rw[h]
 field_simp
 linarith only[he]
theorem adjust(hd:0≤D)(hb:1≤b)(hM:0<M)(he:E≤p7000*b*v)
  (ht:μ*p7000*b*M^2≤C*D*E+(E+D)*M)(hc:0≤C):
  (μ*M-D/p7000)*M≤(C*D+M)*v:=by
 have hp:(0:ℚ)<p7000:=by unfold p7000;norm_num
 have hp':0<(p7000:ℚ)*b:=mul_pos hp (by linarith)
 have hv:C*D*E+(E+D)*M≤C*D*(p7000*b*v)+(p7000*b*v+D*b)*M:=
  add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
   (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
 apply le_of_mul_le_mul_left _ hp'
 have hq:(p7000:ℚ)*(D/p7000)=D:=by field_simp
 calc
  _=μ*p7000*b*M^2-(p7000:ℚ)*(D/p7000)*b*M:=by ring
  _≤C*D*(p7000*b*v)+(p7000*b*v+D*b)*M-D*b*M:=by
   rw[hq]
   exact sub_le_sub (ht.trans hv) le_rfl
  _=_:=by ring
theorem unscale(hM:0<M)(hx:0<x)(he:M=x+l*D)
  (ht:(μ*M-D/p7000)*M≤((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v):
  (μ*(x+l*D)-D/p7000)*x^2≤((8001/1000*x+4*l*D)*D+x^2)*v:=by
 apply le_of_mul_le_mul_right _ hM
 rw[←he]
 have hh:=cost_scale hM hx he
 linarith only[mul_le_mul_of_nonneg_right ht (sq_nonneg x),
  congrArg (fun z:ℚ=>z*D*v) hh]
end
/- AtlasRayLimit71 -/
section
variable{f:MvPolynomial (Fin 2) Ω}{E b:ℕ}{v:ℚ}
theorem Fits.measure (p : Fits r q h) (v₀ : WideValue)
    (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5547) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ thick ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*p7000*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ p7000*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (p7000:ℚ) := by norm_num [p7000]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  have hOld := p.Lbound
  have hr := radius_cap (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := adjust (Nat.cast_nonneg d) hb' hm hk h₂ (cost_pos hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.flat_bound (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := unscale hm hx (by ring) h₃
  have h₅ := p.ceiling (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end
/- AtlasRayLayer71 -/
section
theorem Fits.layers_le(u:Fits r q h):
  liftSpace g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 have hu:=mixedSections_le _ _ _ _ _ _ _ hQ
 rw[boxSpace,mem_restrictSupport_iff] at hu
 apply mem_bin.mpr
 intro e he
 obtain⟨hd,hw,hs⟩:=hu he
 change e 0+e 1+e 2≤88021 at hd
 change e 1+2*e 2≤28892 at hw
 have ha:e 3≤q.a*q.A-1:=hs 0
 have hb:e 4≤q.b*q.B-1:=hs 1
 have hp:=Nat.mul_pos u.a u.A
 have hp':=Nat.mul_pos u.b u.B
 simp only[allowed,mul_zero,add_zero]
 omega
structure LayerCaps(q:Tray) (i j d w A B τ:ℕ):Prop where
 rank_le:j≤τ
 degree_le:τ≤w/2
 pos:0<q.y
 le:q.y≤q.x
 jd:j≤d
 jw:2*j≤w
 total:d+q.x*i=88021
 index:w+q.y*i=28892
 left:A+q.a*i<q.a*q.A
 right:B+q.b*i<q.b*q.B
variable{A₀ B₀:ℕ}
theorem Law.sizes(l:Law F J N D G)(hn:¬F∣Q)
  (hj:(vertical F Q).rootMultiplicity G=j)(hq:Q∈bin (tray F A₀ B₀) i 0):
  ∃d w A B,LayerCaps (tray F A₀ B₀) i j d w A B (vertical F Q).natDegree∧Dims Q d w A B:=by
 have hn':Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 let q:=tray F A₀ B₀
 have hd:=mem_bin.mp hq
 obtain⟨e,he⟩:=support_nonempty.mpr hn'
 have hu:allowed q i 0 e:=hd e he
 unfold allowed at hu
 let d:=88021-q.x*i
 let w:=28892-q.y*i
 let A:=q.a*q.A-q.a*i-1
 let B:=q.b*q.B-q.b*i-1
 have hD:Dims Q d w A B:=by
  intro a ha
  have h₀:allowed q i 0 a:=hd a ha
  unfold allowed at h₀
  unfold d w A B
  omega
 have hj':j≤degreeOf 2 Q:=hj ▸ l.root_le hn
 have h₂:degreeOf 2 Q≤d:=degreeOf_le_iff.mpr fun a ha=>by
  have:=(hD a ha).1
  omega
 have h₃:degreeOf 2 Q≤w/2:=hD.bound
 refine⟨d,w,A,B,?_,hD⟩
 change LayerCaps q i j d w A B (vertical F Q).natDegree
 have hs:j≤(vertical F Q).natDegree:=hj ▸ l.root_degree hn
 have hc:(vertical F Q).natDegree≤degreeOf 2 Q:=
  Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)
 refine⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
  dsimp only[d,w,A,B]<;>omega
end
/- AtlasRayCaps71 -/
section
def boundK(q:Tray)(i j τ:ℕ):ℚ:=
 (τ:ℚ)-j
def boundX(q:Tray)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*boundK q i j τ
def boundV(q:Tray)(i j τ:ℕ):ℚ:=
 let y:ℚ:=q.y
 y*q.B+28892+1-2*y*i-2*j+(2*y-1)*boundK q i j τ
def sizesAt(q:Tray)(d w A B j τ:ℕ):Fin 3→ℕ:=
 verticalLimits q.x q.y q.a q.b d w A B j τ
theorem LayerCaps.k(a:LayerCaps q i j d w A B τ):
  ((τ-j:ℕ):ℚ)≤boundK q i j τ:=by
 rw[boundK,Nat.cast_sub a.rank_le]
theorem LayerCaps.first_bound(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  sizesAt q d w A B j τ 1<p7000:=by
 have hw:w≤28892:=by have:=a.index;omega
 have hs:(τ-j)≤14446:=by have:=a.degree_le;omega
 have ht:A≤q.a*q.A:=by have:=a.left;omega
 have hy:1≤q.y:=a.pos
 change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j))<p7000
 refine lt_of_le_of_lt ?_ p.first
 calc
  _≤q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446):=
   Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
  _=_:=by
   rw[show 2*q.y-1=q.y+(q.y-1) by omega]
   ring
end
/- AtlasRayWidth71 -/
section
theorem LayerCaps.width(a:LayerCaps q i j d w A B τ):
  (sizesAt q d w A B j τ 0:ℚ)≤boundX q i j τ:=by
 have ht:(d:ℚ)+q.x*i=88021:=by exact_mod_cast a.total
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hx:1≤q.x:=a.pos.trans_le a.le
 have hy:1≤q.y:=a.pos
 have h₀:0≤(q.x:ℚ)-q.y:=sub_nonneg.mpr (by exact_mod_cast a.le)
 have h₁:0≤(q.x:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hx)
 have h₂:0≤(q.y:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hy)
 have h₃:0≤(2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x:=by
  linarith only[mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
 change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)≤_
 dsimp only[boundX]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,congrArg (fun z:ℚ=>q.y*z) ht,congrArg (fun z:ℚ=>((q.x:ℚ)-q.y)*z) hw]
theorem LayerCaps.height(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  (sizesAt q d w A B j τ 2:ℚ)+1≤q.b*boundV q i j τ:=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hB:(B:ℚ)+q.b*i≤q.b*q.B:=by exact_mod_cast a.right.le
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 dsimp only[boundV]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem LayerCaps.combined(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  ((sizesAt q d w A B j τ 1+p7000*sizesAt q d w A B j τ 2:ℕ):ℚ)≤p7000*q.b*boundV q i j τ:=by
 have hp:0<(p7000:ℚ):=by norm_num[p7000]
 have ht:(sizesAt q d w A B j τ 1:ℚ)≤p7000:=by exact_mod_cast (a.first_bound p).le
 rw[Nat.cast_add,Nat.cast_mul]
 linarith only[ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end
/- AtlasRayMean71 -/
section
theorem cover_steps(h n i j:ℕ):
  ∃m:ℕ,n+1≤3*h*(i+j)+(band.tip+h)*m ∧
   (0< m→3*h*(i+j)+(band.tip+h)*(m-1)<n+1):=by
 have ex:∃m:ℕ,n+1≤3*h*(i+j)+(band.tip+h)*m:=by
  exact⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0<band.tip+h by have:=band.long;omega))
   (Nat.le_add_left ..)⟩
 refine⟨Nat.find ex,Nat.find_spec ex,?_⟩
 intro h₀
 exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex-1<Nat.find ex by omega))
theorem LayerCaps.vpos(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  0≤boundV q i j τ:=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish(a:LayerCaps q i j d w A B τ)(p:Fits r q h)
  (hc:n+1≤3*h*(i+j)+(band.tip+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*sizesAt q d w A B j τ 0+r.β*boundV q i j τ):
  (n+1:ℚ)≤(3*h:ℚ)*envelope r q i j τ:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.vpos p
 have hs:0≤r.L+r.α:=add_nonneg p.Lpos.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ:=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 change (n+1:ℚ)≤(3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ))
 linarith only[h₀,h₂,h₃]
end
/- AtlasRayOrder71 -/
section
theorem order_price(v:WideValue):OrderPrice:=by
 intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
 let j:=(vertical F Q).rootMultiplicity G
 obtain⟨d',w,A',B',c,hD⟩:=Law.sizes l hn (show(vertical F Q).rootMultiplicity G=j from rfl)
  (success_le p u.layers_le i hq)
 obtain⟨m,hm,hstep⟩:=cover_steps h n i j
 apply LayerCaps.finish c u hm
 intro hpos
 have hw:w/2<p7000:=by have:=c.index;unfold p7000;omega
 obtain⟨f,hf,hb,hV⟩:=l.vertical_sweep hD hn hw (show(vertical F Q).rootMultiplicity G=j from rfl)
  (show 3*h≤band.tip+h by have:=band.long;omega) (hstep hpos)
 have h₀:∀k,degreeOf k f≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k:=hb
 obtain⟨hc,he,hd⟩:=collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
 refine u.measure v pk hl hh hs hpos hc
  (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
  (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
 intro z he'
 apply collapse_order (seeds_eq g s z)
 apply hV _ (hz z he')
 change F^i*Q∈liftSpace g s t h (planeA F*A) (planeB F*B) n at hq
 exact hq.2 _ ⟨z,hs he',rfl⟩
end
end Iris71.Geo.Radial.Sea
end
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
namespace Radial
variable[band:Sea.Mode]
def smallCost(lo x y b:ℕ):ℕ:=
 Quartz72.Pressure.Tiny.whole x y
  (2130706433*(min b (if lo=1748 then 120 else 2000))+11010+2000000*y)
theorem small_mono{b B:ℕ}(lo x y:ℕ)(hb:b≤B):
  smallCost lo x y b≤ smallCost lo x y B:=by
 apply Quartz72.Pressure.Tiny.whole_mono
 split<;>omega
def Ticket.validSea(r:Ticket)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Sea.Site g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  planeX F=r.x→planeY F=r.y →
  r.al≤planeA F→planeA F≤r.ah→ r.bl≤planeB F→planeB F≤r.bh →
  0≤N→N≤265→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤392000*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤ smallCost lo (planeX F) (planeY F) (planeB F)) →
  N≤val r.rate
def Book.validSea(b:Book)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).validSea lo hi
end Radial
end Iris71.Geo
/- IrisAxisCue -/
noncomputable section
namespace Iris71.Geo.Radial.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
section
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
 A:ℕ
 B:ℕ
 μ:ℕ
 α:ℕ
 β:ℕ
 c:ℕ
 t:ℕ
 step:ℕ
 num:ℕ
 alt:Bool:=false
/-- Rescale the existing tangents at the new height cap. Each resulting
entry is verified independently by the cubic and counting inequalities. -/
def Cue.reprice(u:Cue)(d a:ℕ):Cue:=
 let m:=u.μ-d
 { u with μ:=m,α:=u.α+a,β:=(u.μ*u.β+m-1)/m }
def scale12:ℕ:=1000000000000
def nb3A(l:ℕ):=if l=5547 then 5547 else nai4 l
def capL(hi:ℕ):=(10002+nb3A (hi+band.shift))*1000*scale12/(129*p7000)+1
def Cue.slope(_u:Cue)(hi:ℕ):=capL hi
def capE(lo:ℕ):=(band.tip+lo)*scale12/(3*lo)+1
def Cue.tangent(u:Cue)(lo hi:ℕ):Tangent:=
 ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
  rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box(u:Cue)(r:Ticket)(a b:ℕ):Tray:=⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 decide (910≤lo∧hi≤5547∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl ∧
  0<u.A∧0<u.B∧0<u.β∧6*r.y*r.ah<p7000 ∧
  r.ah*(r.y*u.A+28892+(2*r.y-1)*14446)<p7000∧r.bh*u.B<p7000)
def Cue.cubic(u:Cue)(hi:ℕ):Bool:=
 let lead:=u.μ*u.β-scale12
 decide (scale12≤u.μ*u.β ∧
  1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
   1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
  1000*(lead*u.t^2+4*(u.slope hi)*scale12^2)≤8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
  u.c*u.t^2≤4*(u.slope hi)*u.α*scale12 ∧
  89*scale12^2≤40*lead*(u.α+u.slope hi) ∧
  u.β≤p7000*(u.α+u.slope hi))
def Cue.fees(u:Cue)(r:Ticket)(hi:ℕ):Bool:=
 let d:=badDegree r.x r.y
 let k:=badHeight r.y r.ah r.bh
 let v:=scale12-(capL hi)*d
 decide ((capL hi)*d<scale12 ∧
  ((4*scale12^2+5*scale12*v)*d+v^2)*k+(d+u.μ*p7000*r.bh)*v^2
   ≤ r.rate*10000000*v^2)
def Cue.pre(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 u.basic r lo hi && u.cubic hi && u.fees r hi
def Covered(r:Ticket)(a b:ℕ):Prop:=r.al≤a∧a≤r.ah∧r.bl≤b∧b≤r.bh
def Coherent(u:Cue)(r:Ticket)(lo hi:ℕ):Prop:=
 910≤lo∧hi≤5547∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl∧0<u.A∧0<u.B ∧
 ∀a b h,Covered r a b→lo≤h→h≤hi →
  Fits (u.tangent lo hi) (u.box r a b) h∧a*u.A<p7000∧6*r.y*a<p7000 ∧
  (let d:ℚ:=badDegree r.x r.y
   let k:ℚ:=badHeight r.y a b
   let t:=u.tangent lo hi
   rat scale12 (capL hi)*d<1 ∧
   t.μ*p7000*b+((cost (rat scale12 (capL hi)*d)*d+1)*k+d)≤Dual.val r.rate*Census.scale)
end
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
/- IrisRadialCount -/
section
def Shelf(d w:ℕ):=
 Σ z:Fin d,Σ v:Fin (min (d-z.val) (w-2*z.val)),Fin (d-z.val-v.val)
instance (d w:ℕ):Fintype (Shelf d w):=by unfold Shelf;infer_instance
def triRow(d w:ℕ):= ∑v∈range (min d w),(d-v)
def jets(d w:ℕ):= ∑z∈range d,triRow (d-z) (w-2*z)
theorem shelf_card(d w:ℕ):Fintype.card (Shelf d w)=jets d w:=by
 unfold Shelf jets triRow
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑v:Fin (min (d-z) (w-2*z)),(d-z-v.val))]
 apply sum_congr rfl
 intro z _
 rw[Fin.sum_univ_eq_sum_range (fun v=>d-z-v)]
theorem triRow_formula(d w:ℕ):
  2*triRow d w=min d w*(2*d+1-min d w):=by
 set n:=min d w
 have hh:triRow d w + ∑v∈range n,v=n*d:=by
  unfold triRow;rw[←sum_add_distrib]
  trans ∑_∈range n,d
  · exact sum_congr rfl fun v hv=>Nat.sub_add_cancel
     ((mem_range.mp hv).le.trans (min_le_left _ _))
  simp
 by_cases hn:n=0
 · simp[triRow,←show n=min d w from rfl,hn]
 have he:=sum_range_id_mul_two n
 have hx:2*d+1-min d w+(n-1)=2*d:=by omega
 change 2*triRow d w=n*(2*d+1-min d w)
 have:2*triRow d w+n*(n-1)=n*(2*d+1-min d w)+n*(n-1):=by
  rw[←mul_add,hx,←he];nlinarith
 exact Nat.add_right_cancel this
theorem jets_next(d w:ℕ):
  jets (d+1) w=triRow (d+1) w+jets d (w-2):=by
 unfold jets
 rw[sum_range_succ',add_comm]
 simp only[Nat.sub_zero,Nat.mul_zero]
 congr 1
 exact sum_congr rfl fun z _=>by
  rw[show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three(d:ℕ):=d*(d+1)*(d+2)
def jets6(d w:ℕ):=
 if 2*d≤w then three d
 else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step(n:ℕ):three n=three (n-1)+3*n*(n+1):=by
 cases n with
 | zero=>rfl
 | succ n=>rw[Nat.add_sub_cancel];unfold three;ring
def triBody(d w:ℕ):=3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step(d w:ℕ):triBody (d+1) w =
  triBody d (w-2)+3*w*(2*(d+1)+1-w):=by
 unfold triBody
 by_cases h:w≤1
 · interval_cases w<;>simp<;>ring
 obtain⟨u,hu⟩:∃u,(w+1)/2=u+1:=⟨(w+1)/2-1,by omega⟩
 obtain⟨v,hv⟩:∃v,(w+2)/2=v+1:=⟨(w+2)/2-1,by omega⟩
 rw[hu,hv,show(w-2+1)/2=u by omega,show(w-2+2)/2=v by omega,
  show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
 ring
theorem jets6_formula(d w:ℕ):jets6 d w=6*jets d w:=by
 induction d generalizing w with
 | zero=>simp[jets6,three,jets]
 | succ d ih=>
  rw[jets_next,Nat.mul_add,show 6*triRow (d+1) w=3*(2*triRow (d+1) w) by ring,
   triRow_formula,←ih]
  unfold jets6
  by_cases h:2*(d+1)≤w
  · rw[ite_eq_left h,ite_eq_left (show 2*d≤w-2 by omega),min_eq_left (by omega),
     show 2*(d+1)+1-(d+1)=d+2 by omega]
    unfold three;ring
  rw[ite_eq_right h]
  by_cases hd:d=0
  · subst d;interval_cases w<;>decide
  rw[ite_eq_right (show ¬2*d≤w-2 by omega)]
  change triBody (d+1) w+three _=_+(triBody d (w-2)+three _)
  rw[body_step]
  by_cases hw:w≤d+1
  · rw[min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
    ring
  rw[min_eq_left (by omega)]
  obtain⟨r,hr⟩:∃r,w=d+r+2:=⟨w-2-d,by omega⟩
  obtain⟨t,ht⟩:∃t,d=r+t:=⟨d-r,by omega⟩
  rw[show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
   show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
  ring
end
/- IrisRadialMass -/
section
def rawMass(x y A B i j:ℕ):=
 jets6 (88022-x*i-j) (28893-y*i-2*j)*(A-i)*(B-i)
def mass(q:Tray)(i j:ℕ):ℚ:=rawMass q.x q.y q.A q.B i j
def ShelfBox(q:Tray)(i j:ℕ):=
 Shelf (88022-q.x*i-j) (28893-q.y*i-2*j)×Fin (q.a*(q.A-i))×Fin (q.b*(q.B-i))
instance (q:Tray) (i j:ℕ):Fintype (ShelfBox q i j):=by
 unfold ShelfBox;infer_instance
def toShelf(q:Tray)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set Vector5)):ShelfBox q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · rw[Nat.mul_sub];omega
 rw[Nat.mul_sub];omega
def ofShelf(q:Tray)(i j:ℕ)(z:ShelfBox q i j): ↥({e | allowed q i j e}:Set Vector5):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤88021∧v+2*w+q.y*i+2*j≤28892 ∧
  a+q.a*i<q.a*q.A∧b+q.b*i<q.b*q.B
 rw[Nat.mul_sub] at ha hb
 dsimp only at hv hu
 omega
def shelfEquiv(q:Tray)(i j:ℕ):
  ↥({e | allowed q i j e}:Set Vector5) ≃ ShelfBox q i j where
 toFun:=toShelf q i j
 invFun:=ofShelf q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem bin_six(q:Tray)(i j:ℕ):
  6*finrank Ω (bin q i j)=rawMass q.x q.y q.A q.B i j*q.a*q.b:=by
 let:=Fintype.ofEquiv _ (shelfEquiv q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (shelfEquiv q i j)]
 unfold ShelfBox
 rw[Fintype.card_prod,shelf_card,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
 ring
theorem mass_six(q:Tray)(i j:ℕ):
  6*(finrank Ω (bin q i j):ℚ)=mass q i j*q.a*q.b:=by
 unfold mass
 exact_mod_cast bin_six q i j
end
/- IrisRadialGrid -/
section
variable{k l:ℕ}
def first(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m (i+1) j
def second(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m i (j+1)
def cellMass(m:ℕ→ℕ→ℚ)(i j:ℕ):=first m i j-first m i (j+1)
structure Grid(m:ℕ→ℕ→ℚ):Prop where
 nonneg:∀i j,0≤ m i j
 anti:∀{i j k l},i≤k→j≤l→m k l≤ m i j
 horizontal:∀{i j k l},i≤k→j≤l→first m k l≤first m i j
 vertical:∀{i j k l},i≤k→j≤l→second m k l≤ second m i j
theorem bin_anti(q:Tray)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine mem_bin.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=mem_bin.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
theorem bin_next:
  MvPolynomial.X 2*Q∈bin q i j↔Q∈bin q i (j+1):=by
 rw[mem_bin,mem_bin,support_X_mul,forall_mem_map]
 apply forall_congr'
 intro e
 apply forall_congr'
 intro _
 change allowed q i j (Finsupp.single 2 1+e)↔_
 simp[allowed]
 omega
theorem strip_rank{U V U' V':System} [Module.Finite Ω U][Module.Finite Ω V]
  [Module.Finite Ω U'][Module.Finite Ω V']
  (hf:F≠0)(h:V≤U)(hu:∀Q,F*Q∈U↔Q∈U')
  (hv:∀Q,F*Q∈V↔Q∈V'):
  finrank Ω V+finrank Ω U'≤finrank Ω U+finrank Ω V':=by
 have he:V⊓times F U'=times F V':=by
  ext Q
  constructor
  · rintro ⟨hv',R',_,rfl⟩
    exact⟨_,(hv R').mp hv',rfl⟩
  rintro ⟨R',hR,rfl⟩
  have hp:=(hv R').mpr hR
  exact⟨hp,_,(hu R').mp (h hp),rfl⟩
 have hl:V⊔times F U'≤U:=by
  refine sup_le h ?_
  rintro _ ⟨R',hR,rfl⟩
  exact(hu R').mpr hR
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
 rw[he,rank_times hf,rank_times hf] at hh
 exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add{s t:ℕ}(ha:0<q.a)(hb:0<q.b)
  (hr:finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
   finrank Ω (bin q s t)+finrank Ω (bin q A B)):
  mass q i j+mass q k l≤ mass q s t+mass q A B:=by
 apply le_of_mul_le_mul_right _ (show 0<(q.b:ℚ) by exact_mod_cast hb)
 apply le_of_mul_le_mul_right _ (show 0<(q.a:ℚ) by exact_mod_cast ha)
 rw[mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
 simp only[add_mul,←mass_six,←mul_add]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid(p:PlaneLaw P F d)(ha:0<planeA F)(hb:0<planeB F):
  Grid (mass (tray F A B)):=by
 let q:=tray F A B
 have sub_le_sub_iff_add_le_add (a b c d:ℚ):a-b≤c-d↔a+d≤c+b:=by
  constructor<;>intro<;>linarith
 refine⟨fun _ _=>Nat.cast_nonneg _,?_,?_,?_⟩
 · intro i j k l hi hj
   exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
    (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
 · intro i j k l hi hj
   rw[first,first,sub_le_sub_iff_add_le_add]
   exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
    (fun _=>mul_bin p) (fun _=>mul_bin p))
 · intro i j k l hi hj
   rw[second,second,sub_le_sub_iff_add_le_add]
   exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
    (fun _=>bin_next) (fun _=>bin_next))
end
/- IrisRadialGate -/
section
abbrev Form:=ℕ→ℕ→ℚ
variable{m W:Form}{k t:ℕ}
theorem grid_zero_at(q:Tray)(h:q.x*i+j≥88022∨q.y*i+2*j≥28893 ∨
  q.A≤ i∨q.B≤ i):mass q i j=0:=by
 unfold mass rawMass
 rcases h with h|h|h|h
 · rw[show 88022-q.x*i-j=0 by omega];simp[jets6,three]
 · rw[show 28893-q.y*i-2*j=0 by omega]
   generalize 88022-q.x*i-j=l
   cases l<;>simp[jets6,three]
 · simp[Nat.sub_eq_zero_of_le h]
 simp[Nat.sub_eq_zero_of_le h]
theorem last_column(q:Tray)(i:ℕ)(hj:14447≤j):first (mass q) i j=0:=by
 have hf (l:ℕ):mass q l j=0:=grid_zero_at _ (Or.inr (Or.inl (by omega)))
 rw[first,hf,hf,sub_zero]
theorem Grid.cell_nonneg(h:Grid m)(i j:ℕ):0≤cellMass m i j:=
 sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward(f:ℕ→ℚ)(k t:ℕ):
  ∑j∈range t,(f (k+j)-f (k+j+1))=f k-f (k+t):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid(m W:Form)(n i:ℕ):=
 ∑j∈range 14447,if (n+1:ℚ)≤W i j then cellMass m i j else 0
theorem paid_le(hg:Grid (mass q))(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first (mass q) i k≤paid (mass q) W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then cellMass (mass q) i j else 0:=
  ite_nonneg (hg.cell_nonneg ..) le_rfl
 by_cases hl:14447≤k
 · rw[last_column q i hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold paid
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),cellMass (mass q) i (k+j)
 · unfold cellMass
   rw[sum_backward,←he,last_column q i le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le{t:ℕ}{c w:ℚ}(hc:0≤c)(hw:0≤w):
  (∑n∈range t,if (n+1:ℚ)≤w then c else 0)≤w*c:=by
 by_cases h:(t:ℚ)≤w
 · exact(sum_le_sum (s:=range t) (g:=fun _=>c)
    (fun _ _=>by split<;>first | exact le_rfl | exact hc)).trans (by
     rw[sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
 cases t with
 | zero=>simp;exact mul_nonneg hw hc
 | succ t=>
  rw[sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ)≤w by simpa using h),add_zero]
  exact steps_le hc hw
def mean(m W:Form)(k:ℕ):= ∑i∈range k, ∑j∈range 14447,W i j*cellMass m i j
theorem payments(hg:Grid m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,paid m W n i)≤ mean m W k:=by
 unfold paid mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end
end
section
open Finset
open scoped Classical
section
variable{m W V:Form}{k l n i j a b:ℕ}
/- IrisRadialAverage -/
section
structure Placed(m:Form) (n:ℕ):Prop extends Grid m where
 right:∀i j,n≤ i→m i j=0
 top:∀i j,14447≤j→m i j=0
def flag(a b:ℕ):Form:=fun i j=>if a≤ i∧b≤j then 1 else 0
theorem sum_tail(f:ℕ→ℚ)(a n:ℕ)(ht:∀i,n≤ i→f i=0):
  ∑i∈range n,(if a≤ i then f i-f (i+1) else 0)=f a:=by
 by_cases h:a≤n
 · rw[←Nat.add_sub_of_le h,sum_range_add]
   have hl: ∑i∈range a,(if a≤ i then f i-f (i+1) else 0)=0:=by
    exact sum_eq_zero fun i hi=>ite_eq_right (mem_range.mp hi).not_ge
   rw[hl,zero_add,←sub_zero (f a)]
   trans ∑i∈range (n-a),(f (a+i)-f (a+i+1))
   · exact sum_congr rfl fun i _=>ite_eq_left (Nat.le_add_right ..)
   rw[sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
 rw[ht _ (le_of_not_ge h)]
 exact sum_eq_zero fun i hi=>ite_eq_right (fun hx=>h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum(p:Placed m n)(a b:ℕ):mean m (flag a b) n=m a b:=by
 unfold mean
 rw[←sum_tail (fun i=>m i b) a n (fun i=>p.right i b)]
 apply sum_congr rfl
 intro i _
 by_cases h:a≤ i
 · rw[ite_eq_left h]
   change _=first m i b
   rw[←sum_tail (first m i) b 14447 (fun j hj=>by rw[first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
   apply sum_congr rfl
   intro j _
   simp[flag,h,cellMass,ite_mul]
 simp[flag,h]
theorem Grid.mean_le(p:Grid m)(h:∀i<n, ∀j<14447,W i j≤V i j):
  mean m W n≤ mean m V n:=by
 exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right
  (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add(m W V:Form)(n:ℕ):
  mean m (fun i j=>W i j+V i j) n=mean m W n+mean m V n:=by
 simp only[mean,add_mul,sum_add_distrib]
theorem mean_mul(m W:Form)(c:ℚ)(n:ℕ):
  mean m (fun i j=>c*W i j) n=c*mean m W n:=by
 simp only[mean,mul_assoc,Finset.mul_sum]
theorem mean_series(m:Form)(f:ℕ→Form)(k n:ℕ):
  mean m (fun i j=> ∑a∈range k,f a i j) n= ∑a∈range k,mean m (f a) n:=by
 induction k with
 | zero=>simp[mean]
 | succ k ih=>
  simp only[sum_range_succ]
  rw[mean_add,ih]
def series(n:ℕ)(f:ℕ→ℚ):= ∑i∈range n,f (i+1)
theorem tally(i n:ℕ)(hi:i≤n):
  ∑j∈range n,(if j+1≤ i then (1:ℚ) else 0)=i:=by
 rw[←Nat.add_sub_of_le hi,sum_range_add]
 have h: ∑j∈range i,(if j+1≤ i then (1:ℚ) else 0)= ∑_∈range i,(1:ℚ):=
  sum_congr rfl fun j hj=>ite_eq_left (mem_range.mp hj)
 rw[h,sum_const,card_range,nsmul_eq_mul,mul_one]
 apply add_eq_left.mpr
 exact sum_eq_zero fun j _=>ite_eq_right (by omega)
end
/- IrisRadialColumn -/
section
def squareSum(n:ℕ):=n*(n-1)*(2*n-1)
def column(A B j:ℕ):=A*B*73576*squareSum (14447-j)
theorem squares6(n:ℕ): ∑i∈range n,6*(n-(i+1))^2=squareSum n:=by
 induction n with
 | zero=>simp[squareSum]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  cases n with
  | zero=>rfl
  | succ n=>
   unfold squareSum
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
    show 2*(n+1)-1=2*n+1 by omega]
   ring
theorem initial_jets(j:ℕ):
  jets6 (88022-j) (28893-2*j)=6*(14447-j)^2*73576:=by
 by_cases h:j≤14446
 · rw[jets6,ite_eq_right (by omega),show(28893-2*j+1)/2=14447-j by omega,
    show(28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
    show 28893-2*j-(88022-j)-1=0 by omega]
   unfold three;ring
 rw[show 28893-2*j=0 by omega,show 14447-j=0 by omega]
 cases 88022-j<;>simp[jets6,three]
theorem first_mass(q:Tray):
  mass q 0 0=6*(q.A:ℚ)*q.B*15356474362984:=by
 unfold mass rawMass
 simp only[Nat.mul_zero,Nat.sub_zero]
 rw[show jets6 88022 28893=6*15356474362984 by decide]
 push_cast
 ring
theorem first_column(q:Tray)(k:ℕ):
  series (14447-k) (fun j=>mass q 0 (k+j))=column q.A q.B k:=by
 unfold series column
 rw[←squares6,Finset.mul_sum,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 unfold mass rawMass
 simp only[Nat.mul_zero,Nat.sub_zero,initial_jets]
 simp only[←Nat.sub_sub]
 push_cast
 ring
theorem first_full(q:Tray):series 14447 (mass q 0)=column q.A q.B 0:=by
 simpa only[Nat.sub_zero,Nat.zero_add] using first_column q 0
end
/- IrisRadialRoof -/
section
structure Roof where
 c:ℚ
 u:ℚ
 v:ℚ
 t:ℚ
 z:ℚ
 y:ℕ
def Roof.tail(r:Roof)(i j:ℕ):=
 max (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))
def Roof.value(r:Roof)(i j:ℕ):=r.c+r.u*i+r.v*j+r.tail i j
structure Stable(r:Roof) (n:ℕ):Prop where
 c:0≤r.c
 endPt:0≤r.c+r.u*n
 v:0≤r.v
 t:0≤r.t
 z:0≤r.z
def Stops(r:Roof)(L:ℕ→ℕ)(n:ℕ):Prop:=
 ∀i≤n,L i=0∨r.t*(L i)≤r.z*(28892-r.y*(i:ℚ))
variable{r:Roof}{L:ℕ→ℕ}
theorem Stable.mono(p:Stable r n)(i:ℕ):Monotone (r.value i):=by
 intro a b h
 have hh:(a:ℚ)≤b:=by exact_mod_cast h
 exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
  (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
 where sub_le_sub_left_or_right {a b c:ℚ} (h:a≤b):a-c≤b-c:=by linarith
theorem Stable.nonneg(p:Stable r n)(hi:i≤n)(j:ℕ):0≤r.value i j:=by
 refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
 rcases le_total 0 r.u with h|h
 · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
 exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline(p:Stable r n)(h:Stops r L n)(hj:j≤14447):
  r.tail 0 j≤r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j):=by
 have he: ∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j=((j-L 0:ℕ):ℚ):=by
  rw[←tally (j-L 0) (14447-L 0) (by omega)]
  apply sum_congr rfl
  intro b _
  have hb:L 0+(b+1)≤j↔b+1≤j-L 0:=by omega
  simp[flag,hb]
 rw[he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
 apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
 have he':r.t*L 0≤r.z*28892:=by
  rcases h 0 (Nat.zero_le _) with hl|hl
  · rw[hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
  simpa using hl
 have hj':(j:ℚ)≤L 0+((j-L 0:ℕ):ℚ):=by exact_mod_cast (show j≤L 0+(j-L 0) by omega)
 linarith only[he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance(p:Stable r n)(h:Stops r L n)
  (hi:i+1≤n)(j:ℕ):
  r.tail (i+1) j≤r.tail i j+r.z*r.y*flag (i+1) (L (i+1)) (i+1) j:=by
 have hz:=mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
 unfold Roof.tail flag
 split
 next=>
  rw[mul_one,Nat.cast_add,Nat.cast_one]
  apply max_le (add_nonneg (le_max_left ..) hz)
  linarith only[le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
 next hh=>
  rw[mul_zero,add_zero]
  have hl:j<L (i+1):=by omega
  have hd:=(h (i+1) hi).resolve_left (by omega)
  have hm:=mul_le_mul_of_nonneg_left (show(j:ℚ)≤L (i+1) by exact_mod_cast hl.le) p.t
  exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails(p:Stable r n)(h:Stops r L n)
  (hi:i≤n)(j:ℕ):
  r.tail i j≤r.tail 0 j+r.z*r.y*(∑a∈range i,flag (a+1) (L (a+1)) i j):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[sum_range_succ,mul_add,←add_assoc]
  refine(p.advance h hi j).trans (add_le_add ?_ le_rfl)
  have he:(∑a∈range i,flag (a+1) (L (a+1)) (i+1) j) =
    ∑a∈range i,flag (a+1) (L (a+1)) i j:=by
   exact sum_congr rfl fun a ha=>by
    have:=mem_range.mp ha
    simp[flag,show a+1≤ i by omega,show a+1≤ i+1 by omega]
  rw[he]
  exact ih (by omega)
end
/- IrisRadialMoment -/
section
variable{r:Roof}{L:ℕ→ℕ}
def counter(r:Roof)(n:ℕ)(L:ℕ→ℕ):Form:=fun i j=>
 r.c*flag 0 0 i j +
 r.u*(∑a∈range n,flag (a+1) 0 i j) +
 r.v*(∑b∈range 14447,flag 0 (b+1) i j) +
 (r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j) +
  r.z*r.y*(∑a∈range n,flag (a+1) (L (a+1)) i j))
def ledger(r:Roof)(m:Form)(n:ℕ)(L:ℕ→ℕ):=
 r.c*m 0 0 +
 r.u*series n (fun i=>m i 0) +
 r.v*series 14447 (m 0) +
 (r.t*series (14447-L 0) (fun j=>m 0 (L 0+j)) +
  r.z*r.y*series n (fun i=>m i (L i)))
private theorem tally_column(i j m:ℕ)(hj:j≤ m):
  ∑b∈range m,flag 0 (b+1) i j=j:=by
 simpa only[flag,Nat.zero_le,true_and] using tally j m hj
theorem Stable.to_counter(p:Stable r n)(h:Stops r L n)
  (hi:i≤n)(hj:j≤14447):r.value i j≤counter r n L i j:=by
 have he: ∑a∈range n,flag (a+1) 0 i j=i:=by
  simpa[flag] using tally _ _ hi
 have hf: ∑b∈range 14447,flag 0 (b+1) i j=j:=by
  exact tally_column i j _ hj
 unfold counter Roof.value
 rw[he,hf,show flag 0 0 i j=1 by simp[flag],mul_one]
 refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
  (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
 exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _=>by simp[flag];split<;>norm_num
theorem flags_mean(p:Placed m n)(a b:ℕ→ℕ)(k:ℕ):
  mean m (fun i j=> ∑t∈range k,flag (a t) (b t) i j) n =
  ∑t∈range k,m (a t) (b t):=by
 rw[mean_series m (fun t=>flag (a t) (b t))]
 exact sum_congr rfl (fun t _=>p.flag_sum ..)
theorem Stable.to_ledger(p:Stable r n)(h:Stops r L n)
  (g:Placed m n):mean m r.value n≤ledger r m n L:=by
 refine(g.mean_le (fun i hi j hj=>p.to_counter h hi.le hj.le)).trans_eq ?_
 unfold counter ledger series
 simp only[mean_add,mean_mul,flags_mean g,g.flag_sum]
end
end
/- IrisAxisPitch -/
section
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
def denRoof:=2*scale12^2
structure Pitch where
 c:ℕ
 u:ℕ
 v:ℕ
 t:ℕ
 z:ℕ
 y:ℕ
def Cue.pitch(u:Cue)(r:Ticket)(lo hi:ℕ):Pitch:=
 let x:=r.x
 let y:=r.y
 let e:=capE lo
 let d:=2*x*y-y^2
 let α:=u.slope hi+u.α
 let z:=e*(α*(d-x)+u.β*(2*y-1))
 let c:=2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
 let b:=2*e*(α*d+2*u.β*y)
 let v₀:=denRoof-2*e*(α*(2*x-y)+2*u.β)
 let v:=max v₀ (2*z)
 ⟨c,b,v,1,0,y⟩
def Pitch.roof(d:Pitch):Roof:=
 ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop(d:Pitch)(i:ℕ):=d.z*(28892-d.y*i)/d.t
def Pitch.good(d:Pitch)(q:Tray)(p k:ℕ):Bool:=
 let n:=p*k
 decide (0<d.t∧3≤p∧p%2=1∧d.u*n≤d.c+denRoof*n ∧
  (88022≤q.x*n∨28893≤q.y*n∨q.A≤n∨q.B≤n))
def ink(q:Tray):ℕ→ℕ→ℕ:=rawMass q.x q.y q.A q.B
def flatUnits(q:Tray)(p l:ℕ)(up:Bool):ℕ:=
 if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
 else 4*p*ink q (l+(p+1)/2) 0
def diagUnits(q:Tray)(p l a b:ℕ):ℕ:=
 (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat(d:Pitch)(q:Tray)(p k:ℕ):=
 sumN k fun i=>flatUnits q p (p*i) (decide (d.u≤denRoof))
def Pitch.diag(d:Pitch)(q:Tray)(p k:ℕ):=
 sumN k fun i=>
  let l:=p*i
  let j:=d.stop (l+p)
  diagUnits q p l (if j=0 then 0 else d.stop l-1) (j-1)
def wall(q:Tray):=6*q.A*q.B*15356474362984
def Pitch.units(d:Pitch)(q:Tray)(p k:ℕ):=
 4*d.c*wall q+denRoof*d.flat q p k +
 4*d.v*column q.A q.B 0+4*d.t*column q.A q.B (d.stop 0) +
 d.z*d.y*d.diag q p k-d.u*d.flat q p k
def costCheck(lo A B cap wall:ℕ):Bool:=
 let w:=4*denRoof*wall
 decide (3*cap*A*B*band.start*15356474362984+w*(A+B)*baseCost <
  w*A*B*principal opening)
def lnS {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun n => f n.succ)
theorem lnS_eq {α : Type} (x : ℕ) (f : ℕ → α) : lnS x f = f x := by cases x <;> rfl
def withTicket {α : Type} (r : Ticket) (f : Ticket → α) : α :=
  match r with
  | ⟨x, y, al, ah, bl, bh, rate⟩ =>
    lnS x fun x => lnS y fun y => lnS al fun al => lnS ah fun ah =>
    lnS bl fun bl => lnS bh fun bh => lnS rate fun rate => f ⟨x, y, al, ah, bl, bh, rate⟩
theorem withTicket_eq {α : Type} (r : Ticket) (f : Ticket → α) : withTicket r f = f r := by
  rcases r with ⟨x, y, al, ah, bl, bh, rate⟩; simp only [withTicket, lnS_eq]
def withCue {α : Type} (u : Cue) (f : Cue → α) : α :=
  match u with
  | ⟨A, B, μ, α, β, c, t, step, num, alt⟩ =>
    lnS A fun A => lnS B fun B => lnS μ fun μ => lnS α fun α => lnS β fun β =>
    lnS c fun c => lnS t fun t => lnS step fun step => lnS num fun num =>
    f ⟨A, B, μ, α, β, c, t, step, num, alt⟩
theorem withCue_eq {α : Type} (u : Cue) (f : Cue → α) : withCue u f = f u := by
  rcases u with ⟨A, B, μ, α, β, c, t, step, num, alt⟩; simp only [withCue, lnS_eq]
def Cue.preFast (u : Cue) (r : Ticket) (lo hi sL : ℕ) : Bool :=
  u.basic r lo hi &&
  (lnS (u.μ*u.β) fun mb => lnS (mb - scale12) fun lead =>
   lnS (u.α + sL) fun asL => lnS (u.t * u.t) fun tt =>
   decide (scale12 ≤ mb ∧
     1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
       1000*(2*lead*u.t*p7000+u.μ*sL*u.β*p7000+u.α*scale12*p7000) ∧
     1000*(lead*tt+4*sL*scale12^2) ≤ 8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
     u.c*tt ≤ 4*sL*u.α*scale12 ∧
     89*scale12^2 ≤ 40*lead*asL ∧
     u.β ≤ p7000*asL)) &&
  (lnS (badDegree r.x r.y) fun d => lnS (badHeight r.y r.ah r.bh) fun k =>
   lnS (sL*d) fun ld => lnS (scale12 - ld) fun v => lnS (v*v) fun vv =>
   decide (ld < scale12 ∧
     ((4*scale12^2+5*scale12*v)*d+vv)*k + (d+u.μ*p7000*r.bh)*vv
       ≤ r.rate*10000000*vv))

theorem Cue.preFast_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.preFast r lo hi (capL hi) = u.pre r lo hi := by
  unfold Cue.preFast Cue.pre Cue.cubic Cue.fees Cue.slope
  simp only [lnS_eq, sq]
def withPitch {α : Type} (d : Pitch) (f : Pitch → α) : α :=
  match d with
  | ⟨c, u, v, t, z, y⟩ =>
    lnS c fun c => lnS u fun u => lnS v fun v => lnS t fun t => lnS z fun z => lnS y fun y =>
    f ⟨c, u, v, t, z, y⟩
theorem withPitch_eq {α : Type} (d : Pitch) (f : Pitch → α) : withPitch d f = f d := by
  rcases d with ⟨c, u, v, t, z, y⟩; simp only [withPitch, lnS_eq]

def Cue.pitchFast (u : Cue) (r : Ticket) (e sL : ℕ) : Pitch :=
  lnS (2*r.x*r.y - r.y*r.y) fun d =>
  lnS (sL + u.α) fun α =>
  lnS (e*(α*(d-r.x)+u.β*(2*r.y-1))) fun z =>
  lnS (2*e*(α*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))) fun c =>
  lnS (2*e*(α*d+2*u.β*r.y)) fun b =>
  lnS (denRoof - 2*e*(α*(2*r.x-r.y)+2*u.β)) fun v₀ =>
  lnS (max v₀ (2*z)) fun v =>
  ⟨c,b,v,1,0,r.y⟩
theorem Cue.pitchFast_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.pitchFast r (capE lo) (capL hi) = u.pitch r lo hi := by
  unfold Cue.pitchFast Cue.pitch Cue.slope; simp only [lnS_eq, sq]

def jets6F (d w : ℕ) : ℕ :=
  lnS d fun d => lnS w fun w =>
  if Nat.ble (2*d) w then d*(d+1)*(d+2)
  else
    lnS (w - d - 1) fun r =>
    3*((w+1)/2)*((w+2)/2)*(2*d+1-w) + r*(r+1)*(r+2)
theorem jets6F_eq (d w : ℕ) : jets6F d w = jets6 d w := by
  unfold jets6F jets6 three; simp only [lnS_eq, Nat.ble_eq]

def ink0F (q : Tray) (i : ℕ) : ℕ :=
  lnS (q.A - i) fun ai => if Nat.beq ai 0 then 0 else
  lnS (q.B - i) fun bi => if Nat.beq bi 0 then 0 else
  lnS (88022 - q.x*i) fun dd => if Nat.beq dd 0 then 0 else
  lnS (28893 - q.y*i) fun ww => if Nat.beq ww 0 then 0 else
  jets6F dd ww * ai * bi
theorem ink0F_eq (q : Tray) (i : ℕ) : ink0F q i = ink q i 0 := by
  unfold ink0F ink rawMass
  simp only [lnS_eq, Nat.beq_eq, Nat.sub_zero, Nat.mul_zero]
  split
  · rename_i h; rw [h, Nat.mul_zero, Nat.zero_mul]
  split
  · rename_i _ h; rw [h, Nat.mul_zero]
  split
  · rename_i _ _ h; rw [h]; simp [jets6, three]
  split
  · rename_i _ _ _ h; rw [h]
    by_cases hd : 2 * (88022 - q.x * i) ≤ 0
    · have hd0 : 88022 - q.x * i = 0 := by omega
      simp [jets6, three, hd0]
    · simp [jets6, three, hd]
  rw [jets6F_eq]

def flatUpLoop (q : Tray) (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, l, prev, acc =>
    lnS (l + p) fun l' =>
    lnS (ink0F q l') fun nxt =>
    lnS (acc + 2*((p-1)*prev + (p+1)*nxt)) fun acc' =>
    flatUpLoop q p k l' nxt acc'

theorem flatUpLoop_eq (q : Tray) (p k l acc : ℕ) :
    flatUpLoop q p k l (ink q l 0) acc = acc + sumN k (fun i => flatUnits q p (l + p*i) true) := by
  induction k generalizing l acc with
  | zero => simp [flatUpLoop, sumN]
  | succ k ih =>
    simp only [flatUpLoop, lnS_eq, ink0F_eq]
    rw [ih, sumN_eq, sumN_eq, Finset.sum_range_succ']
    have hs : ∑ x ∈ Finset.range k, flatUnits q p (l + p + p * x) true =
        ∑ x ∈ Finset.range k, flatUnits q p (l + p * (x + 1)) true :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm p (p * x)]
    rw [hs]
    simp only [Nat.mul_zero, Nat.add_zero, flatUnits, ite_true]; omega

def flatDnLoop (q : Tray) (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, l, acc =>
    lnS (acc + 4*p*ink0F q l) fun acc' =>
    lnS (l + p) fun l' =>
    flatDnLoop q p k l' acc'

theorem flatDnLoop_eq (q : Tray) (p k l acc : ℕ) :
    flatDnLoop q p k l acc = acc + sumN k (fun i => 4*p*ink q (l + p*i) 0) := by
  induction k generalizing l acc with
  | zero => simp [flatDnLoop, sumN]
  | succ k ih =>
    simp only [flatDnLoop, lnS_eq, ink0F_eq]
    rw [ih, sumN_eq, sumN_eq, Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.add_zero]
    have hs : ∑ x ∈ Finset.range k, 4*p*ink q (l + p + p*x) 0 =
        ∑ x ∈ Finset.range k, 4*p*ink q (l + p*(x+1)) 0 :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm p (p * x)]
    rw [hs]; omega

def Pitch.flat18 (d : Pitch) (q : Tray) (p k : ℕ) :=
  if Nat.ble d.u denRoof then flatUpLoop q p k 0 (ink0F q 0) 0
  else flatDnLoop q p k ((p+1)/2) 0

theorem Pitch.flat18_eq (d : Pitch) (q : Tray) (p k : ℕ) :
    d.flat18 q p k = sumN k (fun i => flatUnits q p (p*i) (decide (d.u ≤ denRoof))) := by
  unfold Pitch.flat18
  by_cases h : d.u ≤ denRoof
  · simp only [Nat.ble_eq, h, ite_true, decide_true, ink0F_eq, flatUpLoop_eq, Nat.zero_add]
  · simp only [Nat.ble_eq, h, ite_false, decide_false, flatDnLoop_eq, Nat.zero_add, sumN_eq]
    exact Finset.sum_congr rfl fun i _ => by simp only [flatUnits, Bool.false_eq_true, ite_false, Nat.add_comm]

def Pitch.rush18 (d : Pitch) (q : Tray) (p k : ℕ) :=
  lnS (d.flat18 q p k) fun fl =>
  lnS (if Nat.beq d.z 0 then 0 else d.z*d.y*d.diag q p k) fun dg =>
  lnS (d.stop 0) fun s0 =>
  lnS (column q.A q.B 0) fun c0 =>
  lnS (if Nat.beq s0 0 then c0 else column q.A q.B s0) fun cs =>
  4*d.c*wall q + denRoof*fl + 4*d.v*c0 + 4*d.t*cs + dg - d.u*fl

theorem Pitch.rush_eq (d : Pitch) (q : Tray) (p k : ℕ) :
    d.rush18 q p k = 4*d.c*wall q + denRoof*d.flat q p k +
      4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
      d.z*d.y*d.diag q p k - d.u*d.flat q p k := by
  unfold Pitch.rush18
  simp only [lnS_eq, Nat.beq_eq, Pitch.flat18_eq,Pitch.flat]
  have hz : (if d.z = 0 then 0 else d.z*d.y*d.diag q p k) = d.z*d.y*d.diag q p k := by
    split
    · rename_i h; simp [h]
    · rfl
  have hs : (if d.stop 0 = 0 then column q.A q.B 0 else column q.A q.B (d.stop 0)) = column q.A q.B (d.stop 0) := by
    split
    · rename_i h; rw [h]
    · rfl
  rw [hz, hs]

def Cue.test (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  withTicket r fun r => withCue u fun u =>
  lnS (capL hi) fun sL => lnS (capE lo) fun e =>
  let q := u.box r r.al r.bl
  u.preFast r lo hi sL &&
  withPitch (u.pitchFast r e sL) fun d =>
  d.good q u.step u.num &&
    lnS (wall q) fun wq =>
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.rush18 q u.step u.num) wq

theorem Cue.test_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.test r lo hi = (u.pre r lo hi && (u.pitch r lo hi).good (u.box r r.al r.bl) u.step u.num &&
      costCheck lo (r.al*u.A) (r.bl*u.B) ((u.pitch r lo hi).units (u.box r r.al r.bl) u.step u.num) (wall (u.box r r.al r.bl))) := by
  unfold Cue.test
  simp only [withTicket_eq, withCue_eq, lnS_eq, Cue.preFast_eq, withPitch_eq, Cue.pitchFast_eq, Bool.and_assoc, Pitch.rush_eq, Pitch.units]
def easyCheck(lo:ℕ)(r:Ticket):Bool:=
 decide (265*Dual.unit≤r.rate) ||
 decide (r.x=4∧r.y=1∧r.bh≤30 ∧
  392000*(2130706433*r.bh+30100)≤r.rate*10000000) ||
 decide (3≤r.y∧0<tinyFee r.x r.y ∧
  smallCost lo r.x r.y r.bh≤r.rate*10000000)
def checkBook(v:Book)(w:ℕ→ Cue)(lo hi i:ℕ):Bool:=
 let r:=v.row i
 easyCheck lo r || (w i).test r lo hi
end
section
variable{m W V:Form}{k l n i j a b:ℕ}
variable{f:ℕ→ℚ}{l p:ℕ}
/- IrisRadialConvex -/
section
def ConvexSeq(f:ℕ→ℚ):=Antitone (fun i=>f i-f (i+1))
theorem ConvexSeq.lower(h:ConvexSeq f)(i j:ℕ):
  f i+((i:ℚ)-j)*(f i-f (i+1))≤f j:=by
 rcases le_total i j with h₁|h₁
 · have hh: ∑s∈range (j-i),(f (i+s)-f (i+s+1)) ≤
     ∑_∈range (j-i),(f i-f (i+1)):=
    sum_le_sum fun s _=>h (Nat.le_add_right ..)
   rw[sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
   linarith only[hh]
 have hh: ∑_∈range (i-j),(f i-f (i+1)) ≤
   ∑s∈range (i-j),(f (j+s)-f (j+s+1)):=
  sum_le_sum fun s hs=>h (show j+s≤ i from by have:=mem_range.mp hs;omega)
 rw[sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
 linarith only[hh]
theorem ConvexSeq.chord(h:ConvexSeq f)(ha:Antitone f)(hk:k≤p)
  (hh:((p:ℚ)-k)*i+(k:ℚ)*j≤(p:ℚ)*l):
  (p:ℚ)*f l≤((p:ℚ)-k)*f i+(k:ℚ)*f j:=by
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (h.lower l i) ht
 have h₂:=mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
 linarith only[h₁,h₂,h₃]
theorem Grid.xconvex(g:Grid m)(j:ℕ):ConvexSeq (fun i=>m i j):=
 fun _ _ hi=>g.horizontal hi le_rfl
theorem Grid.yconvex(g:Grid m)(i:ℕ):ConvexSeq (m i):=
 fun _ _ hj=>g.vertical le_rfl hj
theorem Grid.cross(g:Grid m)(l p:ℕ)(h:b≤a):
  0≤ m l b+m (l+p) a-m l a-m (l+p) b:=by
 have hh: ∑k∈range p,(m (l+k) a-m (l+k+1) a) ≤
   ∑k∈range p,(m (l+k) b-m (l+k+1) b):=
  sum_le_sum fun _ _=>g.horizontal le_rfl h
 rw[sum_backward (fun i=>m i a),sum_backward (fun i=>m i b)] at hh
 linarith only[hh]
theorem Grid.line_bound(g:Grid m)(l:ℕ)(hk:k≤p)(j:ℕ):
  (p:ℚ)*m (l+k) j≤((p:ℚ)-k)*m l j+(k:ℚ)*m (l+p) j:=by
 apply(g.xconvex j).chord (fun i k hi=>g.anti hi le_rfl) hk
 push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal(g:Grid m)(hp:0<p)(hk:k≤p)
  (l:ℕ)(hab:b≤a)(hj:((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*j):
  4*(p:ℚ)*m (l+k) j≤4*((p:ℚ)-k)*m l a+4*(k:ℚ)*m (l+p) b +
   p*(m l b+m (l+p) a-m l a-m (l+p) b):=by
 have h₁:=g.line_bound l hk j
 have h₂ (i:ℕ):=(g.yconvex i).chord (fun a b ha=>g.anti le_rfl ha) hk hj
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have he:=mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
 apply le_of_mul_le_mul_left _ (show 0<(p:ℚ) by exact_mod_cast hp)
 linarith only[he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
  mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end
/- IrisRadialPanel -/
section
theorem sum_inc(p:ℕ):2*(∑i∈range p,((i+1:ℕ):ℚ))=(p:ℚ)*(p+1):=by
 induction p with
 | zero=>simp
 | succ p ih=>
  rw[sum_range_succ]
  push_cast at ih ⊢
  linarith only[ih]
def segment(f:ℕ→ℚ)(l p:ℕ):= ∑i∈range p,f (l+(i+1))
theorem segment_le(hp:0<p){a b c:ℚ}
  (hs:∀k,1≤k→k≤p→4*(p:ℚ)*f (l+k) ≤
    4*((p:ℚ)-k)*a+4*(k:ℚ)*b+p*c):
  4*segment f l p≤2*(((p:ℚ)-1)*a+(p+1)*b)+p*c:=by
 have h:=sum_le_sum (s:=range p) fun i hi=>hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
 simp only[←Finset.mul_sum,sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,
  sum_const,card_range,nsmul_eq_mul] at h
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<p by exact_mod_cast hp)
 unfold segment
 linarith only[h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment(g:Grid m)(hp:0<p)(l:ℕ):
  4*segment (fun i=>m i 0) l p ≤
   2*(((p:ℚ)-1)*m l 0+(p+1)*m (l+p) 0):=by
 refine(segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
 intro k _ hk
 linarith only[g.line_bound l hk 0]
theorem low_segment(h:ConvexSeq f)(hp:p%2=1)(l:ℕ):
  4*p*f (l+(p+1)/2)≤4*segment f l p:=by
 let c:=l+(p+1)/2
 have hs:=sum_le_sum (s:=range p) fun i _=>h.lower c (l+(i+1))
 simp only[sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
 have ht:(∑i∈range p,((l+(i+1):ℕ):ℚ))=(p:ℚ)*c:=by
  have he:2*c=2*l+(p+1):=by unfold c;omega
  have he':2*(c:ℚ)=2*l+(p+1):=by exact_mod_cast he
  simp only[Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only[sum_inc p,congrArg (· * (p:ℚ)) he']
 rw[ht,sub_self,zero_mul,add_zero] at hs
 change 4*(p:ℚ)*f c≤_
 unfold segment
 linarith only[hs]
theorem diagonal_segment(g:Grid m)(hp:0<p)(hab:b≤a){L:ℕ→ℕ}
  (hj:∀k,1≤k→k≤p→((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*L (l+k)):
  4*segment (fun i=>m i (L i)) l p ≤
   ((p:ℚ)-2)*m l a+(p+2)*m (l+p) b+p*(m l b+m (l+p) a):=by
 refine(segment_le (a:=m l a) (b:=m (l+p) b)
  (c:=m l b+m (l+p) a-m l a-m (l+p) b) hp ?_).trans_eq (by ring)
 intro k hk hk'
 exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments(f:ℕ→ℚ)(p n:ℕ):
  ∑j∈range n,segment f (p*j) p=series (p*n) f:=by
 induction n with
 | zero=>simp[series]
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
  simp only[segment,Nat.add_assoc]
end
end
section
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:Pitch}{q:Tray}{l p k n:ℕ}
/- IrisAxisStop -/
section
theorem Pitch.stable(h:d.good q p n=true):Stable d.roof (p*n):=by
 obtain⟨_,_,_,he,_⟩:=of_decide_eq_true h
 refine⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
 have h':=Nat.cast_le (α:=ℚ) |>.mpr he
 simp only[roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
 linarith only[h']
theorem Pitch.stop_anti(d:Pitch):Antitone d.stop:=by
 intro i j h
 exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
  (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap(h:d.stop i≠0):d.y*i≤28892:=by
 by_contra! hh
 exact h (by simp[stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop(hi:d.y*i≤28892):
  (d.t:ℚ)*d.stop i≤d.z*(28892-d.y*(i:ℚ)):=by
 have h:d.t*d.stop i≤d.z*(28892-d.y*i):=Nat.mul_div_le _ _
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
 exact hh
theorem Pitch.stops(d:Pitch)(n:ℕ):Stops d.roof d.stop n:=by
 intro i _
 by_cases h:d.stop i=0
 · exact .inl h
 exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop(ht:0<d.t)(hi:d.y*i≤28892):
  d.z*(28892-d.y*(i:ℚ))≤(d.t:ℚ)*(d.stop i+1):=by
 have h:d.z*(28892-d.y*i)<(d.stop i+1)*d.t:=
  (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h.le
 rw[Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
  Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
 exact hh
theorem Pitch.chord(ht:0<d.t)(l:ℕ)(hk:k≤p):
  ((p:ℚ)-k)*((if d.stop (l+p)=0 then 0 else d.stop l-1:ℕ):ℚ) +
  (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ)≤(p:ℚ)*d.stop (l+k):=by
 by_cases h:d.stop (l+p)=0
 · simp[h];positivity
 have hp:=stop_cap h
 have hl:=(Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
 have hs:=(Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
 have ha:1≤d.stop (l+p):=Nat.pos_of_ne_zero h
 have hb:=ha.trans (d.stop_anti (Nat.le_add_right l p))
 rw[ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
 have he:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (left_stop hl) he
 have h₂:=mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
 apply le_of_mul_le_mul_left _ (show 0<(d.t:ℚ) by exact_mod_cast ht)
 rw[Nat.cast_add l p] at h₂
 rw[Nat.cast_add l k] at h₃
 linarith only[h₁,h₂,h₃]
end
/- IrisAxisArea -/
section
theorem Pitch.placed(h:d.good q p n=true)(g:Grid (mass q)):
  Placed (mass q) (p*n):=by
 obtain⟨_,_,_,_,hz⟩:=of_decide_eq_true h
 refine⟨g,?_,fun i j hj=>grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
 intro i j hi
 have he:mass q (p*n) 0=0:=grid_zero_at _ (by simpa using hz)
 exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment(h:d.good q p n=true)(g:Grid (mass q))(l:ℕ):
  d.roof.u*(4*segment (fun i=>mass q i 0) l p) ≤
   d.roof.u*flatUnits q p l (decide (d.u≤denRoof)):=by
 obtain⟨_,hp,hp',_,_⟩:=of_decide_eq_true h
 by_cases hd:d.u≤denRoof
 · have hs:0≤d.roof.u:=sub_nonneg.mpr (by exact_mod_cast hd)
   apply mul_le_mul_of_nonneg_left _ hs
   have hh:=Sea.flat_segment g (by omega:0<p) l
   simp only[flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (show 1≤p by omega),Nat.cast_one,Nat.cast_ofNat]
   exact hh
 have hs:d.roof.u≤0:=sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
 apply mul_le_mul_of_nonpos_left _ hs
 have hh:=low_segment (g.xconvex 0) hp' l
 simp only[flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
 exact hh
theorem Pitch.flat_sum(h:d.good q p n=true)(g:Grid (mass q)):
  d.roof.u*(4*series (p*n) (fun i=>mass q i 0))≤d.roof.u*d.flat q p n:=by
 have hh:=sum_le_sum (s:=range n) fun i _=>flat_segment h g (p*i)
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,total_segments] at hh
 rw[flat,sumN_eq,Nat.cast_sum]
 exact hh
theorem Pitch.diag_segment(h:d.good q p n=true)(g:Grid (mass q))(l:ℕ):
  4*segment (fun i=>mass q i (d.stop i)) l p ≤
   diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1):=by
 obtain⟨ht,hp,_,_,_⟩:=of_decide_eq_true h
 have hl:d.stop (l+p)-1≤ if d.stop (l+p)=0 then 0 else d.stop l-1:=by
  have he:=d.stop_anti (Nat.le_add_right l p)
  split<;>omega
 have hh:=diagonal_segment (L:=d.stop) (l:=l) g (by omega:0<p) hl
  (fun k _ hk=>chord ht l hk)
 rw[diagUnits]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2≤p by omega),Nat.cast_ofNat]
 exact hh
theorem Pitch.diag_sum(h:d.good q p n=true)(g:Grid (mass q)):
  4*series (p*n) (fun i=>mass q i (d.stop i))≤d.diag q p n:=by
 rw[diag,sumN_eq,Nat.cast_sum,←total_segments,Finset.mul_sum]
 exact sum_le_sum fun i _=>diag_segment h g (p*i)
end
/- IrisAxisMean -/
section
theorem nat_sub_up(a b:ℕ):(a:ℚ)-b≤((a-b:ℕ):ℚ):=by
 rcases le_total a b with h|h
 · exact(sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
 rw[Nat.cast_sub h]
theorem Pitch.mean_bound(h:d.good q p n=true)(g:Grid (mass q)):
  4*mean (mass q) d.roof.value (p*n)≤d.units q p n:=by
 have hm:=(stable h).to_ledger (d.stops _) (placed h g)
 have hi:=flat_sum h g
 have hj:=mul_le_mul_of_nonneg_left (diag_sum h g)
  (show(0:ℚ)≤d.z*(d.y:ℚ) by positivity)
 unfold units
 apply le_trans _ (nat_sub_up _ _)
 refine(mul_le_mul_of_nonneg_left hm (by norm_num:(0:ℚ)≤4)).trans ?_
 rw[ledger,first_mass,first_full,first_column]
 unfold wall
 simp only[roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
 linarith only[hi,hj]
end
/- IrisAxisLine -/
section
def Cue.origin(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend(u:Cue)(r:Ticket)(lo hi:ℕ):=
 capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width{x y:ℕ}(hy:0<y)(hxy:y≤x):y^2+x≤2*x*y:=by
 nlinarith only[Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line(u:Cue)(lo hi a b i j τ:ℕ)(hy:0<r.y)(hxy:r.y≤r.x):
  (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
   u.origin r lo hi+((denRoof:ℚ)-u.horiz r lo hi)*i +
   ((denRoof:ℚ)-u.vert r lo hi)*j+2*u.bend r lo hi*((τ:ℚ)-j):=by
 have h₀:=area_width hy hxy
 have h₁:r.y^2≤2*r.x*r.y:=by omega
 have h₂:r.x≤2*r.x*r.y-r.y^2:=by omega
 have h₃:r.y≤2*r.x:=by omega
 have h₄:1≤2*r.y:=by omega
 unfold origin horiz vert bend denRoof
 simp only[tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
 have hs:(scale12:ℚ)≠0:=by norm_num[scale12]
 field_simp
 ring
end
/- IrisAxisRise -/
section
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise(a b c z y i j τ:ℕ)(hj:j≤τ):
  let v:=max (denRoof-c) (2*z)
  let d:Pitch:=⟨a,b,v,1,0,y⟩
  (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
    ≤ d.roof.value i τ:=by
 intro v d
 have ha:(denRoof:ℚ)-c≤v:=
  (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
 have hb:2*(z:ℚ)≤v:=by exact_mod_cast (le_max_right (denRoof-c) (2*z))
 have hc:(j:ℚ)≤τ:=by exact_mod_cast hj
 have htail:0≤d.roof.tail i τ:=le_max_left ..
 have hv:((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j)≤v*(τ:ℚ):=by
  linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
   mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
 change _≤(a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
 linarith only[hv,htail]
theorem Cue.rise(u:Cue)(lo hi a b i j τ:ℕ)(hj:j≤τ)(hy:0<r.y)(hxy:r.y≤r.x):
  (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
   (u.pitch r lo hi).roof.value i τ:=by
 rw[u.line lo hi a b i j τ hy hxy]
 exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
  (u.bend r lo hi) r.y i j τ hj
end
/- IrisAxisDensity -/
section
theorem density_compare{A B c w:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hc:costCheck lo A B c w=true):
  3*(c:ℚ)<4*denRoof*88021*(w:ℚ)*density lo A B:=by
 have hx:=Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
 push_cast at hx
 unfold density
 have hl':0<(lo:ℚ):=by exact_mod_cast hl
 have ha':0<(A:ℚ):=by exact_mod_cast ha
 have hb':0<(B:ℚ):=by exact_mod_cast hb
 have hp:0<(band.start:ℚ):=by exact_mod_cast (show 0<band.start by have:=band.low;omega)
 field_simp
 linarith only[hx]
theorem density_mono{A B:ℕ}(_hl:0<lo)(ha:0<A)(hb:0<B)
  (_hh:lo≤h)(ha':A≤a)(hb':B≤b):density lo A B≤density h a b:=by
 unfold density
 gcongr
theorem denRoof_pos:0<(denRoof:ℚ):=by norm_num[denRoof,scale12]
theorem Pitch.deficit{a b:ℕ}
  (he:d.good q p n=true)(hg:Grid (mass q))
  (hl:0<lo)(ha:0<a)(hb:0<b)
  (hc:costCheck lo a b (d.units q p n) (wall q)=true)
  (htt:lo≤h)(ha':a≤q.a*q.A)(hb':b≤q.b*q.B):
  mean (mass q) (fun i j=>(3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
   density h (q.a*q.A) (q.b*q.B)*h*88021*wall q:=by
 have hh:=density_compare hl ha hb hc
 have hm:=d.mean_bound he hg
 have ht:=density_mono hl ha hb htt ha' hb'
 have hw:=mul_le_mul_of_nonneg_left ht
  (show 0≤(4:ℚ)*denRoof*88021*wall q by positivity)
 have hf:3*mean (mass q) d.roof.value (p*n) <
   (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B):=by
  linarith only[hh,hm,hw]
 rw[mean_mul,div_mul_eq_mul_div]
 apply(div_lt_iff₀ denRoof_pos).mpr
 linarith only[mul_lt_mul_of_pos_left hf (show 0<(h:ℚ) by exact_mod_cast hl.trans_le htt)]
end
end
end
/- IrisRadialFilter -/
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
variable{m W:Form}{k:ℕ}
theorem Law.paid_step(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hg:Grid (mass (tray F A B)))(hw:Monotone (W i))
  (ho:∀Q∈successive U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
   paid (mass (tray F A B)) W n i*planeA F*planeB F:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈successive U F i, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 let q:=tray F A B
 have hh:6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
   6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  change _≤6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
  linarith only[h]
 rw[mass_six,mass_six,←sub_mul,←sub_mul] at hh
 exact hh.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hg:Grid (mass (tray F A B)))(hw:∀i<k,Monotone (W i))
  (ht:mass (tray F A B) k 0=0)
  (ho:∀i<k, ∀Q∈successive U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*(finrank Ω U:ℚ)≤(∑i∈range k,paid (mass (tray F A B)) W n i)*planeA F*planeB F:=by
 have hr:=sum_le_sum (s:=range k) (fun i hi=>Law.paid_step p l hu hg
  (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
 have h₁:=mass_six (tray F A B) k 0
 rw[ht,zero_mul,zero_mul] at h₁
 have hn:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
 have hz:(finrank Ω (successive U F k):ℚ)=0:=
  le_antisymm (by linarith only[h₁,hn]) (Nat.cast_nonneg _)
 let f (j:ℕ):=(finrank Ω (successive U F j):ℚ)
 have hb:=sum_backward f 0 k
 have hzx27:f k=0:=hz
 have hf:f 0=(finrank Ω U:ℚ):=by unfold f;rw[success_zero]
 simp only[zero_add,hzx27,hf,sub_zero] at hb
 rw[←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_mul] at hr
 rw[←hb]
 exact hr
theorem Law.integrate(p:Law F J N D G)(l:PlaneLaw P F d)
  (ha:0<planeA F)(hb:0<planeB F){V:ℕ→ System}
  (hu:∀n,V n≤bin (tray F A B) 0 0)
  (hw:∀i<k,Monotone (W i))(hw':∀i<k, ∀j,0≤W i j)
  (ht:mass (tray F A B) k 0=0)
  (ho:∀n, ∀i<k, ∀Q∈successive (V n) F i, ¬F∣Q →
   (n+1:ℚ)≤W i ((vertical F Q).natDegree))(t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ))≤ mean (mass (tray F A B)) W k*planeA F*planeB F:=by
 have hg:=mass_grid (A:=A) (B:=B) l ha hb
 rw[Finset.mul_sum]
 refine(sum_le_sum (s:=range t) (fun n _=>Law.paid_all p l (hu n) hg hw ht (ho n))).trans ?_
 rw[←Finset.sum_mul,←Finset.sum_mul]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
/- IrisAxisVolume -/
section
open Finset
open scoped Classical
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:Decoders}{s:K}{t Γ:Finset K}{q:Tray}{d:Pitch}
theorem layer_bin(ha:0<q.a*q.A)(hb:0<q.b*q.B)(n:ℕ):
  liftSpace g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 apply mem_bin.mpr
 intro e he
 have hb':=sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
  (loadWeights (band.tip+h) (3*h)) (n+1) hQ
 rw[boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
 obtain⟨hx,hy,hs⟩:=hb' he
 have hs₀:e 3≤q.a*q.A-1:=hs 0
 have hs₁:e 4≤q.b*q.B-1:=hs 1
 simp only[allowed,Nat.mul_zero,Nat.add_zero]
 exact⟨hx,hy,by omega,by omega⟩
def layerRank(g:Decoders)(s:K)(t:Finset K)(h:ℕ)(q:Tray):=
 ∑n∈range (Atlas71.Physical.Mixed.altitude 64426 88021 28892 (h+band.shift)),(finrank Ω (liftSpace g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower(sp:SupplyPrice7101)(pk:Site g s t h)(hl:910≤h)(hh:h≤5547)
  (ha:0<q.a*q.A)(ha':q.a*q.A<p7000)
  (hb:0<q.b*q.B)(hb':q.b*q.B<p7000):
  density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b≤6*layerRank g s t h q:=by
 have he:=sp pk hl hh ha ha' hb hb'
 change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
  ≤ layerRank g s t h q at he
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num:(0:ℚ)≤6))
 unfold wall
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 ring
def load(d:Pitch)(h:ℕ):Form:=fun i j=>(3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper(p:Law F J N D G)(l:PlaneLaw P F 1)
  (ha:0<planeA F)(hb:0<planeB F)(hA:0<A)(hB:0<B)
  (hd:d.good (tray F A B) u.step u.num=true)
  (hu:∀n i, ∀Q∈successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i,
    ¬ F∣Q→(n+1:ℚ)≤load d h i ((vertical F Q).natDegree)):
  6*layerRank g s t h (tray F A B) ≤
   mean (mass (tray F A B)) (load d h) (u.step*u.num)*planeA F*planeB F:=by
 have he:=Pitch.stable hd
 have hh:=Pitch.placed hd (mass_grid l ha hb)
 have hn:(0:ℚ)≤(3*h:ℚ)/denRoof:=div_nonneg (by positivity) denRoof_pos.le
 exact Law.integrate p l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
  (fun i _ j k hj=>mul_le_mul_of_nonneg_left (he.mono i hj) hn)
  (fun i hi j=>mul_nonneg hn (he.nonneg hi.le j))
  (hh.right _ 0 le_rfl) (fun n i _=>hu n i) (Atlas71.Physical.Mixed.altitude 64426 88021 28892 (h+band.shift))
end
end Iris71.Geo.Radial.Sea
end
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
/- IrisAxisRegular -/
noncomputable section
namespace Iris71.Geo.Radial.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:Decoders}{s:K}{t Γ:Finset K}{q:Tray}{d:Pitch}
theorem Cue.ceiling(u:Cue)(lo hi h i j τ a b:ℕ)(hj:j≤τ)
  (hy:0<r.y)(hxy:r.y≤r.x):
  (3*h:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
   load (u.pitch r lo hi) h i τ:=by
 rw[load,div_mul_eq_mul_div]
 apply(le_div_iff₀ denRoof_pos).mpr
 rw[mul_assoc,mul_comm _ (denRoof:ℚ)]
 exact mul_le_mul_of_nonneg_left (u.rise lo hi a b i j τ hj hy hxy) (by positivity)
theorem Cue.regular(op:OrderPrice)(sp:SupplyPrice7101)(pk:Site g s t h)
  (ht:Γ⊆t)(hl:lo≤h)(hh:h≤hi)
  (l:PlaneLaw P F 1)(gr:InGraph P F H)
  (p:Law F (jetH H) (topH H) (botH H) G)
  (hx:planeX F=r.x)(hy:planeY F=r.y)
  (hc:Covered r (planeA F) (planeB F))(hs:∀z∈Γ,Regular F (jetH H) (botH H) (point g s z))
  (ok:u.test r lo hi=true)(he:Coherent u r lo hi):
  (Γ.card:ℚ)≤(u.tangent lo hi).μ*p7000*planeB F:=by
 by_contra! hbig
 obtain⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩:=he
 obtain⟨fit,ha',_⟩:=coh _ _ _ hc hl hh
 simp only[Cue.test_eq,Bool.and_eq_true] at ok
 obtain⟨⟨_,hgood⟩,hcost⟩:=ok
 let q:=tray F u.A u.B
 let d:=u.pitch r lo hi
 have ha:=h₂.trans_le hc.1
 have hb:=h₃.trans_le hc.2.2.1
 have eq:q=u.box r (planeA F) (planeB F):=by simp only[q,box,tray,hx,hy]
 have hg:d.good q u.step u.num=true:=eq.symm ▸
  (show d.good (u.box r (planeA F) (planeB F)) u.step u.num=true from hgood)
 have hv:costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)=true:=by
  rw[eq];exact hcost
 have hl':=h₀.trans hl
 have hh':=hh.trans h₁
 have hr:=d.deficit hg (mass_grid l ha hb) (by omega:0<lo)
  (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB) hv hl
  (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
 have hw:=layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
 have ht':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr
  (show 0<(planeA F:ℚ) by exact_mod_cast ha)) (show 0<(planeB F:ℚ) by exact_mod_cast hb)
 refine ht'.not_ge (hw.trans (Law.layer_upper p l ha hb hA hB hg ?_))
 intro n i Q hQ hd
 have fit':Fits (u.tangent lo hi) (tray F u.A u.B) h:=by change Fits _ q _;rw[eq];exact fit
 have hx':=op pk hl' hh' ht l gr p fit' hs hbig hQ hd
 change (n+1:ℚ)≤(3*h:ℚ)*envelope (u.tangent lo hi) q i _ _ at hx'
 rw[eq] at hx'
 exact hx'.trans (u.ceiling lo hi h i _ _ _ _ (p.root_degree hd) hy₀ hxy)
end
/- AtlasCueBounds71 -/
section
theorem scale_pos:0<(scale12:ℚ):=by norm_num[scale12]
theorem capL_pos(hi:ℕ):0<rat scale12 (capL hi):=
 div_pos (by unfold capL;positivity) scale_pos
theorem capL_bound(hh:h≤hi):
  (10002+nai4 (h+band.shift):ℚ)≤rat scale12 (capL hi)*((129/1000)*p7000):=by
 have hp:0<129*p7000:=by decide
 have hm:nai4 (h+band.shift)≤nb3A (hi+band.shift):=by
  apply(naR0 (Nat.add_le_add_right hh band.shift)).trans
  unfold nb3A
  split
  · exact(nc6I _).trans (by omega)
  exact le_rfl
 have hn:(10002+nai4 (h+band.shift))*1000*scale12≤(129*p7000)*capL hi:=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _))).trans
   (Nat.lt_mul_div_succ _ hp).le
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hn
 push_cast at ht
 unfold rat
 have hs:=scale_pos
 field_simp
 norm_num[p7000]
 linarith only[ht]
theorem capE_bound(hl:910≤lo)(hm:lo≤h):
  (band.tip+h:ℚ)≤rat scale12 (capE lo)*(3*h):=by
 have hp:0<3*lo:=by omega
 have hn:(band.tip+lo)*scale12≤(3*lo)*capE lo:=(Nat.lt_mul_div_succ _ hp).le
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hn
 push_cast at ht
 have hs:=scale_pos
 have he:(lo:ℚ)≤h:=by exact_mod_cast hm
 have hl₀:(0:ℚ)<lo:=by exact_mod_cast (show 0<lo by omega)
 unfold rat
 field_simp
 apply le_of_mul_le_mul_left _ hl₀
 linarith only[mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℚ) h),
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) band.tip)) hs.le]
end
/- AtlasCueFit71 -/
section
theorem Cue.as_fit(hb:u.basic r lo hi=true)(hc:u.cubic hi=true)
  (hx:Covered r a b)(hl:lo≤h)(hh:h≤hi):
  Fits (u.tangent lo hi) (u.box r a b) h:=by
 obtain⟨hlo,_,_,_,ha,hb,hA,hB,hu,_,hf,hs⟩:=of_decide_eq_true hb
 obtain⟨hp,hsq,hline,hbase,hdisc,hpole⟩:=of_decide_eq_true hc
 obtain⟨ha',ha'',hb',hb''⟩:=hx
 have hd:=scale_pos
 have hm:=Nat.cast_le (α:=ℚ) |>.mpr hp
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr hsq
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hline
 have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hbase
 have hdisc':=Nat.cast_le (α:=ℚ) |>.mpr hdisc
 have hpole':=Nat.cast_le (α:=ℚ) |>.mpr hpole
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hm h₂ h₁ h₀ hdisc' hpole'
 have hpos:0<rat scale12 (u.slope hi):=by
  exact capL_pos hi
 refine⟨ha.trans_le ha',hb.trans_le hb',hA,hB,
  (Nat.mul_le_mul_right _ ha'').trans_lt hf,(Nat.mul_le_mul_right _ hb'').trans_lt hs,
  hpos,?_,capE_bound hlo hl,rat_nonneg ..,?_,rat_nonneg ..,rat_nonneg ..,
  ?_,?_,?_,?_,?_,?_⟩
 · exact capL_bound hh
 · exact div_pos (by exact_mod_cast hu:(0:ℚ)<u.β) hd
 · dsimp only[Cue.tangent,rat]
   field_simp
   linarith only[hm]
 · dsimp only[Cue.tangent,rat]
   have hpp:0<(p7000:ℚ):=by norm_num[p7000]
   field_simp
   rw[show(p7000:ℚ)=2130706433 by norm_num[p7000]]
   linarith only[h₂]
 · dsimp only[Cue.tangent,rat]
   field_simp
   linarith only[h₁]
 · dsimp only[Cue.tangent,rat]
   field_simp
   linarith only[h₀]
 · dsimp only[Cue.tangent,rat]
   field_simp
   linarith only[hdisc']
 · dsimp only[Cue.tangent,rat]
   have hpp:0<(p7000:ℚ):=by norm_num[p7000]
   field_simp
   rw[show(p7000:ℚ)=2130706433 by norm_num[p7000]]
   linarith only[hpole']
end
/- AtlasCueFee71 -/
section
theorem scaled_fee{S L d k m n:ℕ}(h:L*d<S)
  (ht:((4*S^2+5*S*(S-L*d))*d+(S-L*d)^2)*k+(d+m)*(S-L*d)^2 ≤
   n*10000000*(S-L*d)^2):
  rat S L*d<1 ∧
  (m:ℚ)+((cost (rat S L*d)*d+1)*k+d)≤Dual.val n*Census.scale:=by
 have hs:0<(S:ℚ):=by exact_mod_cast (Nat.zero_le _).trans_lt h
 have hl:(L:ℚ)*d<S:=by exact_mod_cast h
 have hv:=sub_pos.mpr hl
 have hr:1-rat S L*d=(S-L*(d:ℚ))/S:=by unfold rat;field_simp
 have hc:cost (rat S L*d)*(S-L*(d:ℚ))^2≤4*(S:ℚ)^2+5*S*(S-L*(d:ℚ)):=by
  have hi:0≤rat S L*d:=mul_nonneg (rat_nonneg ..) (Nat.cast_nonneg _)
  have hj:rat S L*d<1:=sub_pos.mp (hr.symm ▸ (div_pos hv hs))
  have hk:=cost_legacy hi hj
  rw[hr] at hk
  field_simp at hk
  linarith only[hk]
 have ht':=Nat.cast_le (α:=ℚ) |>.mpr ht
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.le,Nat.cast_ofNat] at ht'
 have hn:Dual.val n*Census.scale=(n:ℚ)*10000000:=by
  unfold Dual.val Dual.unit rat Census.scale
  push_cast
  ring
 refine⟨sub_pos.mp (hr.symm ▸ (div_pos hv hs)),?_⟩
 rw[hn]
 apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
 linarith only[ht',mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) d)) (Nat.cast_nonneg (α:=ℚ) k)]
end
/- AtlasCueCoherent71 -/
section
theorem coherent(h:u.pre r lo hi=true):Coherent u r lo hi:=by
 simp only[Cue.pre,Bool.and_eq_true] at h
 obtain⟨⟨hd,hc⟩,hf⟩:=h
 obtain⟨hl,hh,hy,hxy,ha,hb,hA,hB,_,hs,_,_⟩:=of_decide_eq_true hd
 refine⟨hl,hh,hy,hxy,ha,hb,hA,hB,?_⟩
 intro a b h h₁ h₂ h₃
 have fit:=Cue.as_fit hd hc h₁ h₂ h₃
 obtain⟨_,ha',_,hb'⟩:=h₁
 have hU:u.A≤r.y*u.A+28892+(2*r.y-1)*14446:=
  (Nat.le_mul_of_pos_left _ hy).trans (by omega)
 refine⟨fit,(Nat.mul_le_mul_left a hU).trans_lt fit.first,
  (Nat.mul_le_mul_left _ ha').trans_lt hs,?_⟩
 obtain⟨hc₀,hcost⟩:=of_decide_eq_true hf
 obtain⟨hr,ht⟩:=scaled_fee hc₀ hcost
 have hm:(u.μ:ℚ)*p7000*b≤ ↑(u.μ*p7000*r.bh):=by
  rw[Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb') (by positivity)
 have hk:(badHeight r.y a b:ℚ)≤badHeight r.y r.ah r.bh:=
  Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')))
 have hu:=cost_pos hr
 refine⟨hr,le_trans (add_le_add hm (add_le_add (mul_le_mul_of_nonneg_left hk ?_) le_rfl)) ht⟩
 exact add_nonneg (mul_nonneg hu.le (Nat.cast_nonneg _)) zero_le_one
end
/- IrisAxisTicketProof -/
section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:Decoders}{s:K}{t Γ:Finset K}{q:Tray}{d:Pitch}
theorem Cue.valid(op:OrderPrice)(bp:BadPrice)(sp:SupplyPrice7101)
  (ok:u.test r lo hi=true):r.validSea lo hi:=by
 intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
 have hpre:=ok
 simp only[Cue.test_eq,Bool.and_eq_true] at hpre
 have he:=coherent hpre.1.1
 have hc:Covered r (planeA F) (planeB F):=⟨ha,ha',hb,hb'⟩
 obtain⟨G,p⟩:=make_law l gr (he.2.2.1.trans_eq hy.symm)
 let test (z:K):Prop:=Regular F (jetH H) (botH H) (point g s z)
 let reg:=Γ.filter test
 let bad:=Γ.filter fun z=> ¬test z
 have hr:reg⊆Γ:=Finset.filter_subset ..
 have hb₁:bad⊆Γ:=Finset.filter_subset ..
 have hh₀:=regular op sp pk (hr.trans ht) hl hh l gr p hx hy hc
  (fun z h=>(mem_filter.mp h).2) ok he
 obtain⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩:=he
 obtain⟨fit,_,hsa,hd,hpay⟩:=he' _ _ _ hc hl hh
 rw[←hy] at hsa
 rw[←hx,←hy] at hd hpay
 have hh₁:=bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
  (fun z h=>hz z (hb₁ h)) (fun z h=>(mem_filter.mp h).2) hsa (capL_bound hh) hd
 have hm:(reg.card:ℚ)+bad.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not test
 apply le_of_mul_le_mul_right _ (show(0:ℚ)<Census.scale by norm_num[Census.scale])
 exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
theorem easy_scale{N:ℚ}{k:ℕ}(h:N*Census.scale≤k)(hr:k≤r.rate*10000000):
  N≤Dual.val r.rate:=by
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hr
 norm_num[Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
 linarith only[h,ht]
theorem easy_valid(h:easyCheck lo r=true):r.validSea lo hi:=by
 intro P F H g s t Γ h₁ N _ _ _ _ _ _ _ _ hx hy _ _ _ hb _ hn hm h₄ h₃
 simp only[easyCheck,Bool.or_eq_true,decide_eq_true_eq] at h
 rcases h with (h|⟨h₁,h₂,h₃',hc⟩)|⟨h₁,h₂,hc⟩
 · apply hn.trans
   unfold Dual.val Dual.unit rat
   rw[le_div_iff₀ (by norm_num)]
   exact_mod_cast h
 · exact easy_scale hm ((h₄ (hx.trans h₁) (hy.trans h₂) (hb.trans h₃')).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
 have h':=h₃ (h₁.trans_eq hy.symm) (by rwa[hx,hy])
 rw[hx,hy] at h'
 exact easy_scale hm (h'.trans ((small_mono _ _ _ hb).trans hc))
end
end Iris71.Geo.Radial.Sea
end
/- Filter the two final coordinate degrees jointly.  In the normal coefficient
of order j only vertical coefficients numbered j and above can contribute. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{V:ValuationSubring K}
variable{a b u w:K}{f g:K[X]}{i j n:ℕ}
theorem trim_high(hf:∀k,j≤k→((Polynomial.X-C u)^j*g).coeff k∈V)
  (hn:g.natDegree≤n)(hb:b∈V)(hb':b*u∈V):
  b^n*g.eval u∈V:=by
 let p:=(Polynomial.X-C u)^j*g
 have hh:Within V ((Polynomial.X-C u)^0*hasseDeriv j p):=by
  rw[pow_zero,one_mul]
  intro k
  rw[hasseDeriv_coeff]
  exact mul_mem (natCast_mem V _) (hf _ (Nat.le_add_left _ _))
 have hd:(hasseDeriv j p).natDegree≤0+n:=by
  refine(natDegree_hasseDeriv_le p j).trans ?_
  have hz:p.natDegree≤j+n:=by
   exact(natDegree_mul_le).trans (Nat.add_le_add (by rw[natDegree_pow,natDegree_X_sub_C,mul_one]) hn)
  omega
 have hv:=trim hh hd hb hb'
 have he:(hasseDeriv j p).eval u=g.eval u:=by
  rw[←taylor_coeff]
  unfold p
  rw[taylor_mul,taylor_pow,taylor_X_sub_C,show j=0+j by omega]
  simpa only[zero_add,coeff_zero_eq_eval_zero,taylor_eval,zero_add] using
   coeff_X_pow_mul (taylor u g) j 0
 rwa[he] at hv
theorem shrink_high(ha:a≠0)
  (hf:∀k,j≤k→(C w*shrink a ((Polynomial.X-C u)^j*g)).coeff k∈V)
  (hn:g.natDegree≤n)(hb:b∈V)(hb':b*(a*u)∈V):
  b^n*(w*a⁻¹^j*g.eval u)∈V:=by
 let r:=C (w*a⁻¹^j)*shrink a g
 have hr:r.natDegree≤n:=
  (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
 have he:∀k,j≤k→((Polynomial.X-C (a*u))^j*r).coeff k∈V:=by
  rw[map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
  unfold r
  rw[map_mul C w (a⁻¹^j),show(Polynomial.X-C (a*u))^j*
   (C w*C (a⁻¹^j)*shrink a g)=C w *
   (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
  exact hf
 have hx:=trim_high he hr hb hb'
 unfold r at hx
 rwa[eval_mul,eval_C,shrink_eval ha] at hx
end Iris71.Gauss
end
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71.Multi Gauss
open Polynomial (C)
open scoped Classical
variable{F Q:R}{d w a b i j:ℕ}
def Higher(F:R)(d w a b j:ℕ):Prop:=
 ∀e∈F.support,j≤e 2→e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a∧e 4≤b
theorem Higher.unpackW(h:Higher F d w a b j)(hi:j≤ i):
  Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=unpack_support he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg hi
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(1:Fin 5)≠2),Finsupp.erase_ne (by decide:(3:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠2)]
 exact⟨by omega,by omega,h₃,h₄⟩
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}{V:ValuationSubring L}
variable{α:Fin 3→ L}{q:L}{τ:Root F →ₐ[Ω] L}
theorem Higher.scale(h:Higher Q d w a b j)(hc:Scale χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  ∀i,j≤ i→(C (Gauss.cost α a b d*q^w) *
   shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)).coeff i∈V:=by
 intro i hi
 rw[Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
 by_cases he:(unpack 2 Q).coeff i=0
 · rw[he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
 obtain⟨e,he'⟩:=MvPolynomial.support_nonempty.mpr he
 obtain⟨g,hg,hgi,_⟩:=unpack_support he'
 obtain⟨h₀,h₁,_⟩:=h g hg (by omega)
 rw[mul_comm (τ.toRingHom _),←mul_assoc,
  rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
 exact(h.unpackW hi).atRoot hc ht hq
variable{G:Root F}{Q':Polynomial (Root F)}{D N:R}{x y r A B:ℕ}
theorem Balance.cap_high(p:Balance F N D x y a b G)(h:Higher Q d w A B j)
  (hf:vertical F Q=(Polynomial.X-C G)^j*Q')(hi:j≤d)(hj:2*j≤w)
  (hn:Q'.natDegree≤r):
  RootCap (plane F) (residue F D^r*Q'.eval G)
   (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r):=by
 intro L _ _ χ V α hc τ ht q hq
 have hb:=p.bottom.atRoot hc ht hq
 have hb':(Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
   ((α 0*q^2)*τ G)∈V:=by
  rw[scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
   map_neg,mul_neg]
  exact neg_mem (p.top.atRoot hc ht hq)
 have he:=h.scale hc ht hq
 rw[hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
  Polynomial.map_X,Polynomial.map_C] at he
 have hu:=shrink_high (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
  he (Polynomial.natDegree_map_le.trans hn) hb hb'
 rw[rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
  Polynomial.eval_map_apply,scale_balance] at hu
 rw[map_mul,map_pow]
 exact hu
open MvPolynomial Koala73.Geometry Atlas71.Physical
variable{J:R}{k m n s u:ℕ}
theorem Law.high_sweep(p:Law F J N D G)(h:Dims Q d w A B)
  {Q₀:R}{b:ℕ}(hh:Higher Q₀ d w A b j)(heq:vertical F Q₀=vertical F Q)(hn:¬F∣Q)
  (hsmall:w/2<p7000)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A b j (vertical F Q).natDegree l) ∧
   ∀z,Regular F J D z→ WOrd (loadWeights u s) z (F^i*Q) n →
    f∈thick (basePoint z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hv:vertical F Q≠0:=fun h=>hn (vertical_dvd p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=normal_coeff hv (le_refl _) hj
 have hr:=Balance.cap_high p.balance hh (heq.trans hq) (by omega) (by omega)
  (show q.natDegree≤((vertical F Q).natDegree-j) by omega)
 have hc:=sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ p.irred
  (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
  (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial.Sea
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
/-- Linear filtration in the vertical and final variables. -/
structure Tilt where
 v:ℕ
 s:ℕ
 c:ℚ
 h:ℚ
 scale:ℚ
namespace Tilt
variable{P:Ideal R}{d A B i j n k:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}{w:Tilt}{x:ℚ}
def key(w:Tilt)(e:Vector5):=w.v*e 2+w.s*e 4
def pay(w:Tilt)(i:ℕ)(e:Vector5):=w.c+w.h*i+w.scale*w.key e
def sublevel(w:Tilt)(q:Tray)(i:ℕ)(r:ℚ):System:=
 restrictSupport Ω {e | allowed q i 0 e∧w.pay i e<r}
theorem mem_sublevel{r:ℚ}:
  Q∈w.sublevel q i r↔Q∈bin q i 0∧ ∀e∈Q.support,w.pay i e<r:=by
 rw[sublevel,mem_restrictSupport_iff,mem_bin]
 exact⟨fun h=>⟨fun _ he=>(h he).1,fun _ he=>(h he).2⟩,fun h _ he=>⟨h.1 _ he,h.2 _ he⟩⟩
theorem sublevel_le(w:Tilt)(q:Tray)(i:ℕ)(r:ℚ):
  w.sublevel q i r≤bin q i 0:=fun _ h=>(mem_sublevel.mp h).1
instance (w:Tilt) (q:Tray) (i:ℕ) (r:ℚ):Module.Finite Ω (w.sublevel q i r):=
 Submodule.finiteDimensional_of_le (w.sublevel_le q i r)
theorem key_add(w:Tilt)(a b:Vector5):w.key (a+b)=w.key a+w.key b:=by
 simp only[key,Finsupp.add_apply];ring
theorem mul_sublevel(l:PlaneLaw P F d)(sc:0≤w.scale)
  (hs:w.h≤w.scale*(w.s*planeB F:ℕ)+x){r:ℚ}:
  F*Q∈w.sublevel (tray F A B) i r →
   Q∈w.sublevel (tray F A B) (i+1) (r+x):=by
 intro h
 rw[mem_sublevel] at h ⊢
 refine⟨(mul_bin l).mp h.1,?_⟩
 intro e he
 have hQ:=support_nonempty.mp (show Q.support.Nonempty from ⟨e,he⟩)
 have hu:w.s*planeB F≤F.support.sup w.key:=by
  obtain⟨a,ha,heq⟩:=exists_mem_eq_sup _ (support_nonempty.mpr l.prime.ne_zero) (fun e:Vector5=>e 4)
  unfold planeB
  rw[degreeOf_eq_sup,heq]
  exact(Nat.le_add_left _ _).trans (le_sup (f:=w.key) ha)
 obtain⟨a,ha,heq⟩:=exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero l.prime.ne_zero hQ)) w.key
 rw[sup_weight_mul_field _ w.key_add l.prime.ne_zero hQ] at heq
 have h₂:w.s*planeB F+w.key e≤w.key a:=
  (Nat.add_le_add hu (le_sup he)).trans_eq heq
 have h₃:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr h₂) sc
 have hx:=h.2 a ha
 unfold pay at hx ⊢
 rw[Nat.cast_add] at h₃
 rw[Nat.cast_add,Nat.cast_one]
 linarith only[hs,hx,h₃]
def excludes(w:Tilt)(F:R)(U:System)(q:Tray)(i n:ℕ):=
 ∀Q∈successive U F i, ¬ F∣Q →
  ∀Q₀∈bin q i 0,vertical F Q₀=vertical F Q →
   ∃e∈Q₀.support,(n+1:ℚ)≤w.pay i e
theorem rank_step(l:PlaneLaw P F d)(sc:0≤w.scale)
  (hs:w.h≤w.scale*(w.s*planeB F:ℕ)+x)
  (hu:U≤bin (tray F A B) 0 0)
  (ho:w.excludes F U (tray F A B) i n):
  finrank Ω (successive U F i)+finrank Ω (w.sublevel (tray F A B) i (n+1)) +
    finrank Ω (bin (tray F A B) (i+1) 0) ≤
   finrank Ω (successive U F (i+1))+finrank Ω (bin (tray F A B) i 0) +
    finrank Ω (w.sublevel (tray F A B) (i+1) (n+1+x)):=by
 let q:=tray F A B
 let T:=w.sublevel q i (n+1)
 let V:=bin q (i+1) 0
 let L:=T⊔times F V
 have hu₀:=Submodule.finiteDimensional_of_le (success_le l hu i)
 have hu₁:=Submodule.finiteDimensional_of_le (success_le l hu (i+1))
 have a:L⊔successive U F i≤bin q i 0:=by
  refine sup_le (sup_le (sublevel_le ..) ?_) (success_le l hu i)
  rintro _ ⟨Q,hQ,rfl⟩
  exact(mul_bin l).mpr hQ
 have b:L⊓successive U F i≤times F (successive U F (i+1)):=by
  rintro Q ⟨h,hQ⟩
  by_cases hd:F∣Q
  · obtain⟨Z₀,rfl⟩:=hd
    exact⟨_,success_step.mpr hQ,rfl⟩
  obtain⟨Z₀,hZ,_,⟨Y₀,_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
  obtain⟨hz,hh⟩:=mem_sublevel.mp hZ
  have hf:vertical F F=0:=by
   have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
   rw[vertical_free F l.free,hr,map_zero]
  have heq:vertical F Z₀=vertical F Q:=by
   change Z₀+F*Y₀=Q at he
   rw[←he,map_add,map_mul,hf,zero_mul,add_zero]
  obtain⟨e,he',hv⟩:=ho _ hQ hd _ hz heq
  exact((hh e he').not_ge hv).elim
 have c:T⊓times F V≤times F (w.sublevel q (i+1) (n+1+x)):=by
  rintro _ ⟨h,R',_,rfl⟩
  exact⟨_,mul_sublevel l sc hs h,rfl⟩
 have ha:=Submodule.finrank_mono a
 have hb:=Submodule.finrank_mono b
 have hc:=Submodule.finrank_mono c
 have hd:=Submodule.finrank_sup_add_finrank_inf_eq L (successive U F i)
 have he:=Submodule.finrank_sup_add_finrank_inf_eq T (times F V)
 rw[rank_times l.prime.ne_zero] at hb hc he
 dsimp only[L,T,V,q] at *
 omega
end Tilt
end Iris71.Geo.Radial.Sea
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable{P:Ideal R}{d A B i j n k t:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}{w:Tilt}{x:ℚ}
abbrev Slice(q:Tray) (i:ℕ):= ↥({e | allowed q i 0 e}:Set Vector5)
instance sliceFintype (q:Tray) (i:ℕ):Fintype (Slice q i):=
 Fintype.ofEquiv _ (shelfEquiv q i 0).symm
theorem slice_card(q:Tray)(i:ℕ):
  Fintype.card (Slice q i)=finrank Ω (bin q i 0):=by
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _)]
def hits(w:Tilt)(q:Tray)(i:ℕ)(s:ℚ):=
 ∑a:Slice q i,if s≤w.pay i a.val then (1:ℚ) else 0
theorem hits_eq(w:Tilt)(q:Tray)(i:ℕ)(s:ℚ):
  w.hits q i s=(finrank Ω (bin q i 0):ℚ)-finrank Ω (w.sublevel q i s):=by
 let u:=fun e:Vector5=>allowed q i 0 e
 let v:=fun e:Vector5=>w.pay i e<s
 let e:{a:Slice q i // v a.val} ≃ {a // u a∧v a}:=Equiv.subtypeSubtypeEquivSubtypeInter u v
 let inst:Fintype {a // u a∧v a}:=Fintype.ofEquiv {a:Slice q i // v a.val} e
 have hc:finrank Ω (w.sublevel q i s)=Fintype.card {a:Slice q i // v a.val}:=by
  rw[sublevel,finrank_eq_card_basis (basisRestrictSupport Ω _)]
  exact Fintype.card_congr e.symm
 rw[hits,←slice_card,hc,Fintype.card_subtype (fun a:Slice q i=>v a.val)]
 rw[eq_sub_iff_add_eq]
 have he:((univ.filter fun a:Slice q i=>v a.val).card:ℚ) =
   ∑a:Slice q i,if v a.val then (1:ℚ) else 0:=by rw[sum_boole]
 rw[he,←sum_add_distrib]
 have h:∀a:Slice q i,(if s≤w.pay i a.val then (1:ℚ) else 0) +
   (if v a.val then 1 else 0)=1:=by
  intro a
  dsimp only[v]
  split<;>split<;>linarith
 simp_rw [h]
 simp
theorem integer_steps(t:ℕ)(s:ℚ):
  (∑n∈range t,if (n+1:ℚ)≤ s then (1:ℚ) else 0)=(min t ⌊s⌋₊:ℕ):=by
 have h:(range t).filter (fun n:ℕ=>(n+1:ℚ)≤ s)=range (min t ⌊s⌋₊):=by
  ext n
  simp only[mem_filter,mem_range,lt_min_iff]
  refine and_congr_right fun _=> ?_
  constructor
  · intro hn;exact Nat.le_floor (by push_cast;exact hn)
  intro hn
  have hs:0≤ s:=by
   by_contra! he
   rw[Nat.floor_of_nonpos he.le] at hn
   omega
  have hn':n+1≤ ⌊s⌋₊ := hn
  exact le_trans (by exact_mod_cast hn':(n+1:ℚ)≤ ⌊s⌋₊) (Nat.floor_le hs)
 rw[sum_boole,h,card_range]
theorem rise(r x:ℚ)(t:ℕ)(hx:0≤x):
  ((min t ⌊r⌋₊:ℕ):ℚ)-(min t ⌊r-x⌋₊:ℕ)≤x+1:=by
 by_cases hr:r≤0
 · rw[Nat.floor_of_nonpos hr,_root_.min_zero,Nat.cast_zero]
   linarith [Nat.cast_nonneg (α:=ℚ) (min t ⌊r-x⌋₊)]
 have ha:=Nat.floor_le (lt_of_not_ge hr).le
 have hb:=Nat.lt_floor_add_one (r-x)
 simp only[Nat.cast_min]
 rw[sub_le_iff_le_add]
 by_cases h:(t:ℚ)≤ ⌊r-x⌋₊
 · rw[min_eq_left h]
   linarith [min_le_left (t:ℚ) (⌊r⌋₊:ℚ)]
 rw[min_eq_right (le_of_not_ge h)]
 linarith [min_le_right (t:ℚ) (⌊r⌋₊:ℚ)]
theorem hits_diff(w:Tilt)(q:Tray)(i t:ℕ)(hx:0≤x):
  (∑n∈range t,(w.hits q i (n+1)-w.hits q i (n+1+x))) ≤
   (x+1)*finrank Ω (bin q i 0):=by
 have hh:=sum_le_sum (s:=univ) (fun a (_:a∈(@univ (Slice q i) _))=>rise (w.pay i a.val) x t hx)
 rw[sum_const,card_univ,nsmul_eq_mul,slice_card,mul_comm] at hh
 have hm (a b:ℚ):a+x≤b↔a≤b-x:=by constructor<;>intro<;>linarith
 simp only[hits,←sum_sub_distrib,hm]
 rw[sum_comm]
 simp_rw [sum_sub_distrib,integer_steps]
 rwa[sum_sub_distrib] at hh
theorem hits_first(w:Tilt)(q:Tray)(t:ℕ)(hc:0≤w.c)(hs:0≤w.scale):
  (∑n∈range t,w.hits q 0 (n+1))≤ ∑a:Slice q 0,w.pay 0 a.val:=by
 unfold hits
 rw[sum_comm]
 refine sum_le_sum fun a _=> ?_
 rw[integer_steps,Nat.cast_min]
 exact min_le_of_right_le (Nat.floor_le (by unfold pay;rw[Nat.cast_zero,mul_zero,add_zero];positivity))
theorem one_layer(l:PlaneLaw P F d)(sc:0≤w.scale)
  (hs:w.h≤w.scale*(w.s*planeB F:ℕ)+x)
  (hu:U≤bin (tray F A B) 0 0)
  (ho:∀i<k,w.excludes F U (tray F A B) i n)
  (hk:mass (tray F A B) k 0=0):
  (finrank Ω U:ℚ)≤w.hits (tray F A B) 0 (n+1) +
  ∑i∈range k,(w.hits (tray F A B) (i+1) (n+1)-w.hits (tray F A B) (i+1) (n+1+x)):=by
 let q:=tray F A B
 let f (i:ℕ):=(finrank Ω (successive U F i):ℚ)-w.hits q i (n+1)
 have hstep (i:ℕ) (hi:i∈range k):
   f i-f (i+1)≤w.hits q (i+1) (n+1)-w.hits q (i+1) (n+1+x):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (rank_step l sc hs hu (ho i (mem_range.mp hi)))
  simp only[Nat.cast_add] at h
  simp only[f,hits_eq,q]
  linarith only[h]
 have he:=sum_le_sum hstep
 have hb:=sum_backward f 0 k
 simp only[zero_add] at hb
 rw[hb] at he
 have hz:=mass_six q k 0
 have hk':mass q k 0=0:=hk
 rw[hk',zero_mul,zero_mul] at hz
 have hl:f k≤0:=by
  have h₀:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
  have h₁:0≤w.hits q k (n+1):=by
   unfold hits
   apply sum_nonneg;intro a _;split<;>norm_num
  unfold f
  dsimp only[q] at *
  linarith only[hz,h₀,h₁]
 have h0:f 0=(finrank Ω U:ℚ)-w.hits q 0 (n+1):=by unfold f;rw[success_zero]
 rw[h0] at he
 dsimp only[q] at *
 linarith only[he,hl]
theorem tally(l:PlaneLaw P F d)(sc:0≤w.scale)(hc:0≤w.c)
  (hs:w.h≤w.scale*(w.s*planeB F:ℕ)+x)(hx:0≤x){V:ℕ→ System}
  (hu:∀n,V n≤bin (tray F A B) 0 0)
  (ho:∀n, ∀i<k,w.excludes F (V n) (tray F A B) i n)
  (hk:mass (tray F A B) k 0=0)(t:ℕ):
  (∑n∈range t,(finrank Ω (V n):ℚ)) ≤
   (∑a:Slice (tray F A B) 0,w.pay 0 a.val) +
   (x+1)*series k (fun j=>(finrank Ω (bin (tray F A B) j 0):ℚ)):=by
 have hf:=sum_le_sum (s:=range t) fun n _=>one_layer l sc hs (hu n) (ho n) hk
 rw[sum_add_distrib] at hf
 refine hf.trans (add_le_add (hits_first w _ t hc sc) ?_)
 rw[sum_comm,series,mul_sum]
 exact sum_le_sum fun i _=>hits_diff w _ (i+1) t hx
end Tilt
end Iris71.Geo.Radial.Sea
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable{P:Ideal R}{d A B i j n k t:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}{w:Tilt}{x:ℚ}
private def bar:Tilt:=⟨1,0,0,0,1⟩
theorem high_card(q:Tray)(j:ℕ):
  (∑a:Slice q 0,if j≤a.val 2 then (1:ℚ) else 0)=(finrank Ω (bin q 0 j):ℚ):=by
 have he:bar.sublevel q 0 j=fringe q 0 j:=by
  apply Submodule.ext
  intro Q
  rw[mem_sublevel,fringe,Submodule.mem_inf,mem_restrictSupport_iff]
  simp only[pay,bar,key,zero_mul,one_mul,add_zero,zero_add,Nat.cast_lt]
  exact⟨fun h=>⟨h.1,fun _ he=>h.2 _ he⟩,fun h=>⟨h.1,fun _ he=>h.2 he⟩⟩
 have hh:=hits_eq bar q 0 j
 rw[he] at hh
 simp only[hits,pay,key,bar,zero_mul,one_mul,add_zero,zero_add,Nat.cast_le] at hh
 rw[hh]
 have hr:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q 0 j)
  (times (MvPolynomial.X 2^j) (bin q 0 j))
 have hx:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[split_jet,cut_disjoint,finrank_bot,add_zero,rank_times hx] at hr
 rw[hr,Nat.cast_add]
 ring
theorem vertical_sum(q:Tray):
  6*(∑a:Slice q 0,(a.val 2:ℚ))=(column q.A q.B 0:ℚ)*q.a*q.b:=by
 rw[←first_full,series,Finset.sum_mul,Finset.sum_mul]
 simp_rw [←mass_six,←high_card]
 rw[←Finset.mul_sum,sum_comm (s:=range 14447)]
 refine congrArg (fun z:ℚ=>6*z) ?_
 apply sum_congr rfl
 intro a _
 have hu:allowed q 0 0 a.val:=a.property
 have hl:a.val 2≤14447:=by unfold allowed at hu;omega
 have he:(range 14447).filter (fun j:ℕ=>j+1≤a.val 2)=range (a.val 2):=by
  ext j;simp only[mem_filter,mem_range];omega
 rw[sum_boole,he,card_range]
theorem side_sum(q:Tray):
  2*(∑a:Slice q 0,(a.val 4:ℚ))≤(q.b:ℚ)*q.B*finrank Ω (bin q 0 0):=by
 let f (z:ShelfBox q 0 0):=(z.2.2.val:ℚ)
 have he:(∑a:Slice q 0,(a.val 4:ℚ))= ∑z,f z:=
  Fintype.sum_equiv (shelfEquiv q 0 0) _ f (fun _=>rfl)
 let flip:ShelfBox q 0 0 ≃ ShelfBox q 0 0:=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)
 have hh:(∑z,f z)= ∑z,f (flip z):=(Fintype.sum_equiv flip _ f (fun _=>rfl)).symm
 have hl (z:ShelfBox q 0 0):f z+f (flip z)≤(q.b:ℚ)*q.B:=by
  change (z.2.2.val:ℚ)+(z.2.2.rev.val:ℚ)≤_
  exact_mod_cast (show z.2.2.val+z.2.2.rev.val≤q.b*q.B by
   have:=z.2.2.isLt
   simp only[Fin.val_rev,Nat.sub_zero] at *
   omega)
 rw[he,two_mul,←slice_card,Fintype.card_congr (shelfEquiv q 0 0)]
 nth_rw 2 [hh]
 rw[←sum_add_distrib]
 refine(sum_le_sum (s:=univ) fun z _=>hl z).trans ?_
 rw[sum_const,card_univ,nsmul_eq_mul,mul_comm]
end Tilt
end Iris71.Geo.Radial.Sea
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
section
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable{P:Ideal R}{d A B i j n k t:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}{w:Tilt}{x:ℚ}
variable{p:Pitch}{m:ℚ}{r:ℕ}
theorem intercept(w:Tilt)(q:Tray)(sc:0≤w.scale)
  (hc:w.c+w.scale*w.s*((q.b:ℚ)*q.B)/2≤ m*p.c)
  (hv:w.scale*w.v≤ m*p.v):
  6*(∑a:Slice q 0,w.pay 0 a.val) ≤
   m*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ))*q.a*q.b:=by
 have h:∀a:Slice q 0,w.pay 0 a.val =
   w.c+w.scale*w.v*(a.val 2)+w.scale*w.s*(a.val 4):=by
  intro a
  unfold pay key
  push_cast
  ring
 simp_rw [h]
 rw[sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_const,
  card_univ,nsmul_eq_mul,slice_card]
 have hh:=mul_le_mul_of_nonneg_left (side_sum q) (show 0≤w.scale*w.s by positivity)
 have ha:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) (finrank Ω (bin q 0 0)))
 have hb:=mul_le_mul_of_nonneg_right hv
  (show(0:ℚ)≤ ∑a:Slice q 0,(a.val 2:ℚ) by positivity)
 have h0:6*(finrank Ω (bin q 0 0):ℚ)=(wall q:ℚ)*q.a*q.b:=by
  rw[mass_six,first_mass,wall]
  push_cast;ring
 linarith only[hh,ha,hb,congrArg (fun z:ℚ=>m*p.c*z) h0,
  congrArg (fun z:ℚ=>m*p.v*z) (vertical_sum q)]
theorem raw(p:Pitch)(q:Tray)(r k:ℕ)(g:Grid (mass q))
  (hg:p.good q r k=true):
  4*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ)+
   ((denRoof:ℚ)-p.u)*series (r*k) (fun i=>mass q i 0))≤(p.units q r k:ℚ):=by
 have h:=p.flat_sum hg g
 simp only[Pitch.roof] at h
 unfold Pitch.units
 apply le_trans _ (nat_sub_up _ _)
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 linarith only[h,show 0≤(4:ℚ)*p.t*column q.A q.B (p.stop 0) by positivity,
  show 0≤(p.z:ℚ)*p.y*p.diag q r k by positivity]
theorem bound(l:PlaneLaw P F d)(ha:0<planeA F)(hb:0<planeB F)
  (sc:0≤w.scale)(hc:0≤w.c)
  (hs:w.h≤w.scale*(w.s*planeB F:ℕ)+x)(hx:0≤x){V:ℕ→ System}
  (hu:∀n,V n≤bin (tray F A B) 0 0)
  (ho:∀n, ∀i<r*k,w.excludes F (V n) (tray F A B) i n)
  (hm:0≤ m)(h₀:w.c+w.scale*w.s*((planeB F:ℚ)*B)/2≤ m*p.c)
  (h₁:w.scale*w.v≤ m*p.v)(h₂:x+1≤ m*((denRoof:ℚ)-p.u))
  (hg:p.good (tray F A B) r k=true)(t:ℕ):
  4*(6*(∑n∈range t,(finrank Ω (V n):ℚ))) ≤
   m*(p.units (tray F A B) r k:ℚ)*planeA F*planeB F:=by
 let q:=tray F A B
 have g:=mass_grid (A:=A) (B:=B) l ha hb
 have hz:mass q (r*k) 0=0:=by
  obtain⟨_,_,_,_,hh⟩:=of_decide_eq_true hg
  exact grid_zero_at _ (by simpa[q] using hh)
 have he:=tally l sc hc hs hx hu ho hz t
 have hi:=intercept w q sc h₀ h₁
 have hj:=mul_le_mul_of_nonneg_right h₂
  (show 0≤ series (r*k) (fun i=>(finrank Ω (bin q i 0):ℚ)) by unfold series;positivity)
 have hs':6*series (r*k) (fun i=>(finrank Ω (bin q i 0):ℚ)) =
   series (r*k) (fun i=>mass q i 0)*q.a*q.b:=by
  simp only[series,Finset.mul_sum,Finset.sum_mul,mass_six]
 have ht:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
 have hs'':=congrArg (fun z:ℚ=>m*((denRoof:ℚ)-p.u)*z) hs'
 dsimp only[q,tray] at *
 linarith only[he,hi,hj,hs'',ht]
end Tilt
end
section
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
def clipped(r:Tangent)(q:Tray)(i j τ B:ℕ):=
 envelope r q i j τ-r.e*r.β*q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)
theorem LayerCaps.height_clip(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  (sizesAt q d w A B j τ 2:ℚ)+1≤q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hb:(q.b:ℚ)≠0:=by exact_mod_cast p.b.ne'
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 have heq:(q.b:ℚ)*((B:ℚ)/q.b)=B:=mul_div_cancel₀ _ hb
 dsimp only[boundV]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  congrArg (fun z:ℚ=>q.y*z) heq]
theorem LayerCaps.combined_clip(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  ((sizesAt q d w A B j τ 1+p7000*sizesAt q d w A B j τ 2:ℕ):ℚ)≤p7000*q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hp:0<(p7000:ℚ):=by norm_num[p7000]
 have ht:(sizesAt q d w A B j τ 1:ℚ)≤p7000:=by exact_mod_cast (a.first_bound p).le
 rw[Nat.cast_add,Nat.cast_mul]
 calc
  _≤(p7000:ℚ)+p7000*sizesAt q d w A B j τ 2:=add_le_add ht le_rfl
  _=(p7000:ℚ)*((sizesAt q d w A B j τ 2:ℚ)+1):=by ring
  _≤_:=by
   rw[mul_assoc (p7000:ℚ) (q.b:ℚ)]
   exact mul_le_mul_of_nonneg_left (a.height_clip p) hp.le
theorem LayerCaps.vpos_clip(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  0≤(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height_clip p)) hp
theorem LayerCaps.finish_clip(a:LayerCaps q i j d w A B τ)(p:Fits r q h)
  (hc:n+1≤3*h*(i+j)+(band.tip+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*sizesAt q d w A B j τ 0+r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b))):
  (n+1:ℚ)≤(3*h:ℚ)*clipped r q i j τ B:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.vpos_clip p
 have hs:0≤r.L+r.α:=add_nonneg p.Lpos.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*boundX q i j τ+r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 dsimp only[clipped,envelope,boundX,boundK,boundV] at h₃ ⊢
 linarith only[h₀,h₂,h₃]
def TrimPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  Site g s t h→910≤h→h≤5547→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  Fits r (tray F A B) h →
  (∀z∈Γ,Regular F (jetH H) (botH H) (point g s z)) →
  r.μ*p7000*planeB F<(Γ.card:ℚ) →
  Q∈successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
  ¬F∣Q→ ∀Q₀∈bin (tray F A B) i 0,vertical F Q₀=vertical F Q →
  ∃e∈Q₀.support,(vertical F Q).rootMultiplicity G≤e 2 ∧
   (n+1:ℚ)≤(3*h:ℚ)*clipped r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree) (e 4)
theorem trim_price (v : WideValue) : TrimPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn Q₀ h₀ heq
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c₀,hD⟩ := Law.sizes l hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hn
    apply vertical_dvd l.prime l.free l.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←heq,map_mul,vertical_free F l.free,hv,map_zero,zero_mul]
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ (support_nonempty.mpr
    (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))) (fun e : Vector5 => e 2)
  have ha' : j ≤ a 2 := by
    have hx := l.root_le (G:=G) hne
    rw [heq,degreeOf_eq_sup,ea] at hx
    exact hx
  let top := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he,ee⟩ := exists_mem_eq_sup _ (show top.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨he₀,hj⟩ := mem_filter.mp he
  refine ⟨e,he₀,hj,?_⟩
  have hB := (mem_bin.mp h₀ e he₀).2.2.2
  let big := planeA F*A-planeA F*i-1
  have hleft : A' ≤ big := by
    have hl' := c₀.left
    dsimp only [tray] at hl'
    unfold big
    omega
  have hD' : Dims Q d' w big B' := by
    intro a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hD a ha
    exact ⟨h₁,h₂,h₃.trans hleft,h₄⟩
  have c : LayerCaps (tray F A B) i j d' w big (e 4) (vertical F Q).natDegree :=
    { c₀ with
      right := hB
      left := by
        have hl' := c₀.left
        dsimp only [tray,big] at *
        omega }
  have hh' : Higher Q₀ d' w big (e 4) j := by
    intro u hu hv
    have ⟨hd,hw,ha,_⟩ := mem_bin.mp h₀ u hu
    have hd' := c.total
    have hw' := c.index
    have left := c₀.left
    refine ⟨by omega,by omega,?_,(le_sup (s:=top) (f:=fun u : Vector5 => u 4)
      (mem_filter.mpr ⟨hu,hv⟩)).trans_eq ee⟩
    dsimp only [tray,big] at left ha ⊢
    omega
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply c.finish_clip u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := Law.high_sweep l hD' hh' heq hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ band.tip+h by have := band.long; omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w big (e 4) j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined_clip u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ liftSpace g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end
end Iris71.Geo.Radial.Sea
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Iris71.Certificate
structure Beam where
 c:ℕ
 u:ℕ
 v:ℕ
 z:ℕ
 s:ℕ
 g:ℕ
def Cue.beam(u:Cue)(r:Ticket)(lo hi:ℕ):Beam:=
 let v:=denRoof-u.vert r lo hi
 let z:=2*u.bend r lo hi
 let s:=2*capE lo*u.β*r.y
 ⟨u.origin r lo hi,u.horiz r lo hi,v,z,s+(s*z+(v-z)-1)/(v-z),s⟩
namespace Beam
def pad:ℕ:=740740740740740740741
def mulAt(h:ℕ):=(3*h:ℚ)/denRoof
def slope(p:Beam)(h:ℕ):=mulAt h*((denRoof:ℚ)-↑(p.u+(p.s-p.g):ℕ))
def tilt(p:Beam)(h b B:ℕ):Tilt:=
 ⟨p.v*b,p.s,mulAt h*((p.c:ℚ)-p.g*B),mulAt h*((denRoof:ℚ)-p.u+p.g),mulAt h/b⟩
def pitch(p:Beam)(B:ℕ):Pitch:=
 ⟨p.c-(2*p.g-p.s)*B/2,p.u+(p.s-p.g)-pad,p.v,1,0,1⟩
def check(p:Beam)(B:ℕ):=decide (pad≤p.u+(p.s-p.g)∧p.u+(p.s-p.g)≤denRoof ∧
 0<p.v∧p.z≤p.v∧p.g*p.v≤(p.v-p.z)*p.s∧p.g≤p.s ∧
 p.s≤2*p.g∧p.g*B≤p.c)
variable{p:Beam}{B b h i j τ:ℕ}{e:Vector5}{u:Cue}{r:Ticket}
theorem mul_pos(h:ℕ):0≤ mulAt h:=
 div_nonneg (by positivity) denRoof_pos.le
theorem tilt_eq(p:Beam)(h B i:ℕ)(hb:0<b)(e:Vector5):
  (p.tilt h b B).pay i e=mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+
   (p.v*e 2+p.s*((e 4:ℚ)/b))-p.g*((B:ℚ)-i)):=by
 have hb':(b:ℚ)≠0:=by positivity
 simp only[tilt,Tilt.pay,Tilt.key,Nat.cast_add,Nat.cast_mul]
 field_simp
 ring
theorem splice(v z s g j τ m B a:ℚ)
  (hv:0<v)(hz:0≤z)(h₀:z≤v)
  (hg:g*v≤(v-z)*s)(hb:0≤a)
  (ht:v*τ≤ m)(hj:v*j+s*a≤ m):
  v*j+z*(τ-j)-g*(B-a)≤ m-g*B:=by
 apply le_of_mul_le_mul_left _ hv
 linarith only[mul_le_mul_of_nonneg_left ht hz,
  mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h₀),
  mul_le_mul_of_nonneg_right hg hb]
theorem cut(ok:p.check B=true)(hb:0<b)(_he:e 4+b*i<b*B)
  (hj:j≤e 2){f:Vector5}
  (ht:p.v*b*τ≤p.v*b*f 2+p.s*f 4)
  (hm:p.v*b*e 2+p.s*e 4≤p.v*b*f 2+p.s*f 4):
  mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-
   p.g*((B:ℚ)-i-(e 4:ℚ)/b))≤(p.tilt h b B).pay i f:=by
 obtain⟨_,_,hv,hz,hg,_,_,_⟩:=of_decide_eq_true ok
 have h₀:(p.g:ℚ)*p.v≤((p.v:ℚ)-p.z)*p.s:=by
  rw[←Nat.cast_sub hz]
  exact_mod_cast hg
 have hb':(0:ℚ)<b:=by exact_mod_cast hb
 let m:ℚ:=p.v*f 2+p.s*((f 4:ℚ)/b)
 have ht':(p.v:ℚ)*τ≤ m:=by
  have h₁:=Nat.cast_le (α:=ℚ) |>.mpr ht
  push_cast at h₁
  unfold m
  field_simp
  linarith only[h₁]
 have hj':(p.v:ℚ)*j+p.s*((e 4:ℚ)/b)≤ m:=by
  have h₁:=Nat.cast_le (α:=ℚ) |>.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left (p.v*b) hj) (p.s*e 4)).trans hm)
  push_cast at h₁
  unfold m
  field_simp
  linarith only[h₁]
 have hcut:=splice _ _ _ _ _ _ _ ((B:ℚ)-i) _ (by exact_mod_cast hv) (by positivity)
  (by exact_mod_cast hz) h₀ (by positivity) ht' hj'
 rw[tilt_eq p _ _ _ hb]
 apply mul_le_mul_of_nonneg_left _ (mul_pos h)
 dsimp only[m] at hcut
 linarith only[hcut]
end Beam
open Beam Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{r:Ticket}{u:Cue}{lo hi h i j τ a b:ℕ}
theorem Cue.short(hy:0<r.y)(hx:r.y≤r.x)
  (ok:(u.beam r lo hi).check u.B=true)(a b i j τ B:ℕ):
  let p:=u.beam r lo hi
  (denRoof:ℚ)*clipped (u.tangent lo hi) (u.box r a b) i j τ B =
   (p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((u.B:ℚ)-i-(B:ℚ)/b):=by
 obtain⟨_,_,hv,_⟩:=of_decide_eq_true ok
 change 0<denRoof-u.vert r lo hi at hv
 have he:u.vert r lo hi≤denRoof:=by omega
 dsimp only[clipped]
 rw[mul_sub,u.line lo hi a b i j τ hy hx]
 simp only[beam,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
 simp only[tangent,box,rat,denRoof,scale12]
 norm_num
 ring
theorem Cue.beam_excludes{P:Ideal R}{F:R}{G:Root F}{H:Raw}
  {g:Decoders}{s:K}{t Γ:Finset K}{d n:ℕ}
  (tp:TrimPrice)(pk:Site g s t h)(hl:910≤h)(hh:h≤5547)
  (ht:Γ⊆t)(l:PlaneLaw P F d)(gr:InGraph P F H)
  (p:Law F (jetH H) (topH H) (botH H) G)
  (fit:Fits (u.tangent lo hi) (tray F u.A u.B) h)
  (hs:∀z∈Γ,Regular F (jetH H) (botH H) (point g s z))
  (hbig:(u.tangent lo hi).μ*p7000*planeB F<(Γ.card:ℚ))
  (eq:tray F u.A u.B=u.box r (planeA F) (planeB F))
  (hy:0<r.y)(hx:r.y≤r.x)(ok:(u.beam r lo hi).check u.B=true)(i:ℕ):
  ((u.beam r lo hi).tilt h (planeB F) u.B).excludes F
   (liftSpace g s t h (planeA F*u.A) (planeB F*u.B) n) (tray F u.A u.B) i n:=by
 intro Q hQ hd Q₀ h₀ he
 have hne:¬F∣Q₀:=by
  rintro ⟨a,rfl⟩
  apply hd
  apply vertical_dvd p.prime p.free p.balance.positive
  have hv:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  rw[←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
 obtain⟨e,he',hj,ht'⟩:=tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
 let q:=u.beam r lo hi
 let key:=fun e:Vector5=>q.v*planeB F*e 2+q.s*e 4
 have hQ₀:=support_nonempty.mpr (show Q₀≠0 by rintro rfl;exact hne (dvd_zero _))
 obtain⟨f,hf,ef⟩:=exists_mem_eq_sup _ hQ₀ key
 obtain⟨a,ha,ea⟩:=exists_mem_eq_sup _ hQ₀ (fun e:Vector5=>e 2)
 have hd':(vertical F Q).natDegree≤a 2:=by
  rw[←he,←ea,←degreeOf_eq_sup]
  exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
 have hm:q.v*planeB F*(vertical F Q).natDegree≤key f:=
  (Nat.mul_le_mul_left _ hd').trans ((Nat.le_add_right _ _).trans ((le_sup (f:=key) ha).trans_eq ef))
 refine⟨f,hf,ht'.trans (le_trans (le_of_eq ?_) (Beam.cut (h:=h) ok fit.b
  ((mem_bin.mp h₀ e he').2.2.2) hj hm ((le_sup (f:=key) he').trans_eq ef)))⟩
 rw[eq,←Cue.short hy hx ok (planeA F)]
 unfold mulAt
 field_simp [denRoof_pos.ne']
 rfl
end Iris71.Geo.Radial.Sea
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Beam
variable{p:Beam}{h b B:ℕ}{F:R}
theorem prop(ok:p.check B=true)(hb:0<b)(hh:901≤h):
  let w:=p.tilt h b B
  let d:=p.pitch B
  0≤w.scale∧0≤w.c∧w.h≤w.scale*(w.s*b:ℕ)+p.slope h∧0≤p.slope h ∧
  w.c+w.scale*w.s*((b:ℚ)*B)/2≤ mulAt h*d.c∧w.scale*w.v≤ mulAt h*d.v ∧
  p.slope h+1≤ mulAt h*((denRoof:ℚ)-d.u):=by
 obtain⟨hl,hu,_,_,_,hs,hd,hc⟩:=of_decide_eq_true ok
 have hb':(b:ℚ)≠0:=by positivity
 have hm:=mul_pos h
 have h₀:(p.g:ℚ)*B≤p.c:=by exact_mod_cast hc
 have h₂:(↑(p.u+(p.s-p.g):ℕ):ℚ)≤denRoof:=by exact_mod_cast hu
 dsimp only[tilt,pitch,slope]
 refine⟨by positivity,mul_nonneg hm (sub_nonneg.mpr h₀),?_,
  mul_nonneg hm (sub_nonneg.mpr h₂),?_,?_,?_⟩
 · rw[Nat.cast_mul,show mulAt h/(b:ℚ)*((p.s:ℚ)*b)=mulAt h*p.s by field_simp]
   rw[Nat.cast_add,Nat.cast_sub hs]
   exact le_of_eq (by ring)
 · have hl':((2*p.g-p.s)*B/2:ℕ)*2≤(2*p.g-p.s)*B:=Nat.div_mul_le_self _ _
   have hl'':=Nat.cast_le (α:=ℚ) |>.mpr hl'
   rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat] at hl''
   have hl₀:=nat_sub_up p.c ((2*p.g-p.s)*B/2)
   have he:(p.c:ℚ)-p.g*B+p.s*B/2≤(↑(p.c-(2*p.g-p.s)*B/2:ℕ):ℚ):=by
    linarith only[hl'',hl₀]
   rw[show mulAt h/b*p.s*((b:ℚ)*B)/2=mulAt h*(p.s*B/2) by field_simp,
    ←mul_add]
   exact mul_le_mul_of_nonneg_left he hm
 · rw[Nat.cast_mul]
   exact le_of_eq (by field_simp)
 · rw[Nat.cast_sub hl]
   have hmin:1≤ mulAt h*pad:=by
    have hh':(901:ℚ)≤h:=by exact_mod_cast hh
    norm_num[mulAt,pad,denRoof,scale12]
    linarith
   linarith only[hmin]
theorem under{a b lo h:ℕ}{V:ℕ→ System}{P:Ideal R}
  {r k A:ℕ}(l:PlaneLaw P F 1)
  (hl:0<lo)(ht:lo≤h)(hh:901≤h)
  (ha:0<a)(hb:0<b)(ha':a≤planeA F*A)(hb':b≤planeB F*B)
  (pa:0<planeA F)(pb:0<planeB F)
  (ok:p.check B=true)(hg:(p.pitch B).good (tray F A B) r k=true)
  (hc:costCheck lo a b ((p.pitch B).units (tray F A B) r k) (wall (tray F A B))=true)
  (hu:∀n,V n≤bin (tray F A B) 0 0)
  (ho:∀n, ∀i<r*k,(p.tilt h (planeB F) B).excludes F (V n) (tray F A B) i n)
  (t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ)) <
   density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F:=by
 obtain⟨sc,hcp,hs,hx,h₀,h₁,h₂⟩:=prop ok pb hh
 have ht':=Tilt.bound l pa pb sc hcp hs hx hu ho (mul_pos h) h₀ h₁ h₂ hg t
 have hd:=density_compare hl ha hb hc
 have hw:=mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
  (show 0≤(4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
 have hp:0<(h:ℚ):=by exact_mod_cast hl.trans_le ht
 have he:mulAt h*((p.pitch B).units (tray F A B) r k:ℚ) <
   4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)):=by
  rw[mulAt,div_mul_eq_mul_div]
  apply(div_lt_iff₀ denRoof_pos).mpr
  linarith only[mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
 have hu':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
  (show(0:ℚ)<planeA F by exact_mod_cast pa)) (show(0:ℚ)<planeB F by exact_mod_cast pb)
 linarith only[hu',ht']
end Beam
end Iris71.Geo.Radial.Sea
end
/- IrisAxisRegular -/
section
set_option maxHeartbeats 3800000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable[band:Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:Decoders}{s:K}{t Γ:Finset K}{q:Tray}{d:Pitch}
def withBeam {α : Type} (t : Beam) (f : Beam → α) : α :=
  match t with
  | ⟨c, u, v, z, s, g⟩ =>
    lnS c fun c => lnS u fun u => lnS v fun v => lnS z fun z => lnS s fun s => lnS g fun g =>
    f ⟨c, u, v, z, s, g⟩
theorem withBeam_eq {α : Type} (t : Beam) (f : Beam → α) : withBeam t f = f t := by
  rcases t with ⟨c, u, v, z, s, g⟩; simp only [withBeam, lnS_eq]

def Cue.beamFast (u : Cue) (r : Ticket) (e sL : ℕ) : Beam :=
  lnS (sL + u.α) fun α =>
  lnS (2*r.x*r.y - r.y*r.y) fun d =>
  lnS (2*e*(α*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))) fun org =>
  lnS (2*e*(α*d+2*u.β*r.y)) fun hor =>
  lnS (denRoof - 2*e*(α*(2*r.x-r.y)+2*u.β)) fun v =>
  lnS (2*(e*(α*(d-r.x)+u.β*(2*r.y-1)))) fun z =>
  lnS (2*e*u.β*r.y) fun s =>
  lnS (v - z) fun vz =>
  lnS (s + (s*z + vz - 1)/vz) fun ss =>
  ⟨org, hor, v, z, ss, s⟩

theorem Cue.beamFast_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.beamFast r (capE lo) (capL hi) = u.beam r lo hi := by
  unfold Cue.beamFast Cue.beam Cue.origin Cue.horiz Cue.vert Cue.bend Cue.slope
  simp only [lnS_eq, sq]
def Cue.tiltTest (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  withTicket r fun r => withCue u fun u =>
  lnS (capL hi) fun sL => lnS (capE lo) fun e =>
  let q := u.box r r.al r.bl
  u.preFast r lo hi sL &&
  withBeam (u.beamFast r e sL) fun t =>
  t.check u.B &&
  withPitch (t.pitch u.B) fun d =>
  d.good q u.step u.num &&
    lnS (wall q) fun wq =>
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.rush18 q u.step u.num) wq

theorem Cue.tiltTest_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.tiltTest r lo hi =
      (u.pre r lo hi && (u.beam r lo hi).check u.B &&
       ((u.beam r lo hi).pitch u.B).good (u.box r r.al r.bl) u.step u.num &&
       costCheck lo (r.al*u.A) (r.bl*u.B) (((u.beam r lo hi).pitch u.B).units (u.box r r.al r.bl) u.step u.num) (wall (u.box r r.al r.bl))) := by
  unfold Cue.tiltTest
  simp only [withTicket_eq, withCue_eq, lnS_eq, Cue.preFast_eq, withBeam_eq, Cue.beamFast_eq, withPitch_eq, Bool.and_assoc, Pitch.rush_eq, Pitch.units]
theorem Cue.tilt_regular(tp:TrimPrice)(sp:SupplyPrice7101)(pk:Site g s t h)
  (ht:Γ⊆t)(hl:lo≤h)(hh:h≤hi)
  (l:PlaneLaw P F 1)(gr:InGraph P F H)
  (p:Law F (jetH H) (topH H) (botH H) G)
  (hx:planeX F=r.x)(hy:planeY F=r.y)
  (hc:Covered r (planeA F) (planeB F))(hs:∀z∈Γ,Regular F (jetH H) (botH H) (point g s z))
  (ok:u.tiltTest r lo hi=true)(he:Coherent u r lo hi):
  (Γ.card:ℚ)≤(u.tangent lo hi).μ*p7000*planeB F:=by
 by_contra! hbig
 obtain⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩:=he
 obtain⟨fit,ha',_⟩:=coh _ _ _ hc hl hh
 simp only[Cue.tiltTest_eq,Bool.and_eq_true] at ok
 obtain⟨⟨⟨_,hok⟩,hgood⟩,hcost⟩:=ok
 let q:=tray F u.A u.B
 let d:=(u.beam r lo hi).pitch u.B
 have ha:=h₂.trans_le hc.1
 have hb:=h₃.trans_le hc.2.2.1
 have eq:q=u.box r (planeA F) (planeB F):=by simp only[q,box,tray,hx,hy]
 have hg:d.good q u.step u.num=true:=eq.symm ▸
  (show d.good (u.box r (planeA F) (planeB F)) u.step u.num=true from hgood)
 have hv:costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)=true:=by
  rw[eq];exact hcost
 have hl':=h₀.trans hl
 have hh':=hh.trans h₁
 have fit':Fits (u.tangent lo hi) (tray F u.A u.B) h:=by change Fits _ q _;rw[eq];exact fit
 have hw:=layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
 have he:=Beam.under (V:=liftSpace g s t h (planeA F*u.A) (planeB F*u.B)) l
  (by omega:0<lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
  (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  ha hb hok hg hv (fun _=>fit'.layers_le)
  (fun _ i _=>beam_excludes tp pk hl' hh' ht l gr p fit' hs hbig eq hy₀ hxy hok i)
  (Atlas71.Physical.Mixed.altitude 64426 88021 28892 (h+band.shift))
 exact he.not_ge hw
theorem Cue.tilt_valid(tp:TrimPrice)(bp:BadPrice)(sp:SupplyPrice7101)
  (ok:u.tiltTest r lo hi=true):r.validSea lo hi:=by
 intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
 have hpre:=ok
 simp only[Cue.tiltTest_eq,Bool.and_eq_true] at hpre
 have he:=coherent hpre.1.1.1
 have hc:Covered r (planeA F) (planeB F):=⟨ha,ha',hb,hb'⟩
 obtain⟨G,p⟩:=make_law l gr (he.2.2.1.trans_eq hy.symm)
 let test (z:K):Prop:=Regular F (jetH H) (botH H) (point g s z)
 let reg:=Γ.filter test
 let bad:=Γ.filter fun z=> ¬test z
 have hr:reg⊆Γ:=Finset.filter_subset ..
 have hb₁:bad⊆Γ:=Finset.filter_subset ..
 have hh₀:=tilt_regular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
  (fun z h=>(mem_filter.mp h).2) ok he
 obtain⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩:=he
 obtain⟨fit,_,hsa,hd,hpay⟩:=he' _ _ _ hc hl hh
 rw[←hy] at hsa
 rw[←hx,←hy] at hd hpay
 have hh₁:=bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
  (fun z h=>hz z (hb₁ h)) (fun z h=>(mem_filter.mp h).2) hsa (capL_bound hh) hd
 have hm:(reg.card:ℚ)+bad.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not test
 apply le_of_mul_le_mul_right _ (show(0:ℚ)<Census.scale by norm_num[Census.scale])
 exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
end Iris71.Geo.Radial.Sea
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical Atlas71.Lift Atlas71.Crop Koala7000.Plucker Koala7054.Columns Koala7000.TriNodeRank
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Module Finset
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}
variable{a h τ C:ℕ}{w:K}
def credit(A B h:ℕ):ℤ:=
 36*((A:ℤ)*B*(779906530890254092*h-287018849304456831442) -
  ((A:ℤ)+B)*h*15246162770275635472368)
theorem full_credit(A B h:ℕ)(ha:0<A)(hb:0<B)(hh:2*h≤131071+h):
  credit A B h≤36*balance h 64426 178295 (131071+h) 88021 28892 28892 (28892/2) 0 0 (A-1) (B-1) +
   (((A-1:ℕ):ℤ)+1)*(((B-1:ℕ):ℤ)+1)*rebate 64426 88021 28892 4836 (131071+h-2*h) (64426*178295) 0:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 have hx:=nah6
 obtain⟨ct,cd,ci,cg,cr,_⟩:=hx
 unfold nag1 at ct cd ci cg cr
 dsimp only at ct cd ci cg cr
 unfold credit balance rebate locBase ambBase
 rw[units,ct,cd,ci,cr,hc]
 push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
 have hl:=mul_le_mul_of_nonneg_left cg (show 0≤36*((A:ℤ)+B)*h by positivity)
 change 36*((A:ℤ)+B)*h*↑(pluckerG 88021 28892 28892 14446 116913 0)≤36*((A:ℤ)+B)*h*15246162770275635472368 at hl
 linarith only[hl,show 0≤(A:ℤ)*B by positivity]
theorem obtain_full(A₀ B₀:ℕ)(ha:0<A₀)(hb:0<B₀)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178295≤(marks r (g z)).card)
  (he:(a+953≤B.natDegree∧1075≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(hlift:HasMixedLift g w t h τ C)
  (hlo:1075≤h)(hhi:h≤5547):
  ∃nh≤h, ∃U,Donor 88021 28892 (altitude 64426 88021 28892 nh) (A₀-1) (B₀-1) g w t (2*nh-h) τ C C
   (credit A₀ B₀ h) U:=by
 obtain⟨low,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).motion
 obtain⟨m₁⟩:=(hsplit 1).motion
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have hi:altitude 64426 88021 28892 nh≤6*K1.p:=by
  unfold altitude
  change _≤6*2130706433
  omega
 refine⟨nh,hd,impose Crt word 64426 88021 28892 0 0,low,le_rfl,hcap,hi,?_,?_⟩
 · have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=Diag.physical_rank_up (by omega:0<nh) hp Dpole Crt word 64426 178295
    (131071+(2*nh-h)) 88021 28892 0 0 (A₀-1) (B₀-1) 4836 (by decide) (by decide) (by decide)
    (by omega) (by omega)
   rw[hshift] at hr
   refine(full_credit A₀ B₀ h ha hb (by omega)).trans (le_trans ?_ hr)
   exact add_le_add (mul_le_mul_of_nonneg_left
    (balance_trim hd hh 64426 178295 88021 28892 (A₀-1) (B₀-1))
    (by decide:(0:ℤ)≤36)) le_rfl
 intro i ih P hP z hz u v m hm
 have hdeg:(liftPoly (g z)).natDegree≤131071+(2*nh-h):=by
  rw[liftPoly,Polynomial.natDegree_map]
  exact hdegAll z hz
 have hit:∀j∈marks r (g z),(liftPoly (g z)).eval (nodeL j)=word j:=by
  intro j hj
  have hj':=(Finset.mem_filter.mp hj).2
  dsimp only[liftPoly,nodeL,word]
  rw[Polynomial.eval_map_apply,hj']
 obtain⟨ha',⟨hp,h₀⟩,h₁⟩:=hP
 exact order_motion_distinct m₀ m₁ ha' (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178295+2*q+2<2130706433;omega) hroots low hcap (ih.trans_le hi)
  (Nat.sub_add_cancel ih.le).le (by rw[mul_add,←add_assoc];exact hm)
end Atlas71.Physical.Mixed.Numeric
namespace Iris71.Geo.Radial.Sea
open Atlas71.Physical.Mixed.Numeric
variable[band:Mode]
theorem cover_price{h A B:ℕ}(hh:band.start≤h)(ha:0<A)(hb:0<B):
  36*(density h A B*(h*88021)*(A*B*15356474362984))≤(credit A B (h+band.shift):ℚ):=by
 have h0:=band.low
 have hd:=band.small
 have hp:287018849304456831442≤779906530890254092*opening:=by unfold opening;omega
 have hi:(band.start:ℚ)≤h:=by exact_mod_cast hh
 have ha':(0:ℚ)<A:=by exact_mod_cast ha
 have hb':(0:ℚ)<B:=by exact_mod_cast hb
 have hl':(0:ℚ)<band.start:=by exact_mod_cast (show 0<band.start by omega)
 have hc:0≤287018849304456831442-779906530890254092*(band.shift:ℚ):=by
  have:(band.shift:ℚ)≤128:=by exact_mod_cast hd
  linarith
 unfold density baseCost principal credit
 push_cast [Nat.cast_sub hp]
 unfold opening
 push_cast
 field_simp
 have v:=mul_nonneg (sub_nonneg.mpr hi) (add_nonneg
  (mul_nonneg (mul_pos ha' hb').le hc)
  (show 0≤((A:ℚ)+B)*band.shift*15246162770275635472368 by positivity))
 linarith only[v]
theorem donor_price:SupplyPrice7101:=by
 intro g w t h A B pk _ _ ha _ hb _
 obtain⟨⟨r,B₀,V,F,a,c,agree,he⟩,lo,hi,hs,_,hlift⟩:=pk
 obtain⟨nh,hd,U,hu⟩:=obtain_full A B ha hb c agree he hlift lo hi
 exact le_of_mul_le_mul_left ((cover_price hs ha hb).trans (hu.sum_rank_upper (Atlas71.Physical.Mixed.altitude_le 64426 88021 28892 hd))) (by norm_num:(0:ℚ)<36)
end Iris71.Geo.Radial.Sea
end
end
end
noncomputable section
namespace Iris71.Geo.Radial.Sea
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable[band:Mode]
theorem wide_price:WideValue:=by
 intro g w t Γ h d e m f pk _ _ hs hp hl hf ha hd hv
 obtain⟨⟨r,B,V,F,a,ch,agree,eq⟩,lo,hi,_⟩:=pk
 refine repeat_bound (pair_injective g w).injOn (samples72 ch agree eq (by omega) hi hs)
  (naY4 _) hp hl ?_ hf ha hd hv
 unfold nas7 rayRadius
 push_cast
 have hm:(0:ℚ)< m:=by exact_mod_cast hp
 have hp₀:(0:ℚ)<p7000:=by norm_num[p7000]
 field_simp
 linarith
end Iris71.Geo.Radial.Sea
end
namespace Iris71.Geo.Radial.Sea
open Iris71.Certificate
variable[band:Mode]
def fiveCheck(peak:Bool)(r:Ticket):Bool:=
 decide (r.x=5∧r.y=1∧0<r.al∧r.ah≤11000∧0<r.bl∧r.bh≤100 ∧
  Quintic.Catalog.charge peak r.ah r.bh*10000000≤r.rate)
def verify(peak:Bool)(r:Ticket)(u:Cue)(tilt:Bool)(hi:ℕ):Bool:=
 easyCheck band.start r || fiveCheck peak r ||
 (if tilt then u.tiltTest r band.start hi else u.test r band.start hi)
end Iris71.Geo.Radial.Sea
end
section
set_option linter.all false
set_option Elab.async false
namespace SparseRibbonCues1
def read (bits packet i : Nat) : Nat :=
  (packet >>> (i*bits)) % (1 <<< bits)
private def pop64 (x : Nat) : Nat :=
  let a := x-((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56) % 256
def atIndex (n default slope offset down width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    if mask.testBit j then
      let rank := read reg ranks block+pop64 (mask % (1 <<< j))
      slope*i+offset+read width data rank-down
    else default
  else 0
def flagIndex (n default slope offset down flags i : Nat) : Nat :=
  if i<n then
    if flags.testBit i then slope*i+offset-down else default
  else 0
def runIndex (n width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    let rank := read reg ranks block+pop64 (mask % (1 <<< (j+1)))
    read width data (rank-1)
  else 0
def tagIndex (n width reg tags ranks data : Nat) (a b c : Nat → Nat) (i : Nat) : Nat :=
  if i<n then
    let group := i/32
    let j := i%32
    let bits := read 64 tags group
    let tag := read 2 bits j
    if tag=0 then a i else if tag=1 then b i else if tag=2 then c i else
      let extras := (bits &&& (bits >>> 1)) &&& 0x5555555555555555
      let rank := read reg ranks group+pop64 (extras % (1 <<< (2*j)))
      read width data rank
  else 0
end SparseRibbonCues1
namespace PackedSmallRibbonCues1
def read (b p i : Nat) : Nat :=
  (p >>> (i*b)) % (1 <<< b)
def atIndex (n block ob rb pb sb tb header data i : Nat) : Nat :=
  if i<n then
    let h := read (ob+rb+pb+sb+tb) header (i/block)
    let r := read rb (h >>> ob) 0
    let j := i%block
    let y := (data >>> ((h % (1 <<< ob))+j*r)) % (1 <<< r)
    let v := read pb (h >>> (ob+rb)) 0
    if sb=0 then v+y else
      let s := read sb (h >>> (ob+rb+pb)) 0
      let t := read tb (h >>> (ob+rb+pb+sb)) 0
      let gain := y + (if v%2=0 then v/2 else 0) +
        (if s%2=0 then s/2*j else 0) +
        (if t%2=0 then t/2*(j*(j-1)/2) else 0)
      let loss := (if v%2=1 then v/2 else 0) +
        (if s%2=1 then s/2*j else 0) +
        (if t%2=1 then t/2*(j*(j-1)/2) else 0)
      gain-loss
  else 0
def rows (n block ob rb pb sb tb header data : Nat) : List Nat :=
  (List.range n).map (atIndex n block ob rb pb sb tb header data)
end PackedSmallRibbonCues1
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
def cap1_0 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (PackedSmallRibbonCues1.atIndex 1024 16 14 5 27 0 0 0x29bf2d5000008a8ab4a000000019cc40cade8e0331032b7a380cc40cade8e0331032b7a380cc40000000671800000326ec2800000c9bafc000002f2ebb800000afaae4000000012b48001844182d2000611060b48001844182d2000021d32b00000000066a7032b7a380a9c0cade8e02a7032b7a380a9c0cade8e02a7000000019a3800000006e730cb1e09e09cc32c782782730cb1e09e09cc32c7827827300000001b96000000003a4a0000000148d800000005a2000000001981c000000065ee00000001a750000000069ba00000001a68000000006d8500000001b5a800000006d4f00000001c4cc0000000711700000001c3ec000000074de00000001d304000000078a300000001f21000000003876000002f2e1a000000af946300000000916800000004848000611060120001844180480000000120d800000000036032b7a3800d80cade8e0036032b7a3800d80000000003600000001b06c32c7827801b0cb1e09e006c00000006c000 0xbce92f3a4bce92f3a4bce92f3a4bce92f3a4bce92f3a4bce92f3a4bce92f3a4bce900000bcaf295a568f2086e9865b104410b6270680d00000088e80043a400216a00109b0008408003ec4001ec6000ee1000000656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3800000000198c000cc60006630003318c617185c61401a006801a006801a00680000000000000000000000000000000000000000000000000000c617185c617185c617185c617185c67f19fc67f19fc67f19fc67f19fc67c0000000000000000000000000681a0000000000000000020080200000000000000d7c035f00d7c035f00514014500d7c035f00d7c33180cc6033180cc600000c220f0883bde6af79abde6832a50075001a0005b001520047800ea002d8009c00208004e000d0000000085a800426c00210200103300080c8003f2c001f62000f7d0007b18003d8c00663000331800198c000cc6000000195bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4700066300000000000001963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13c00000000033180006630000cc6000198c00033180006630000cc600000000000000000000000000000000000000000000000000000000000000cc63318cc63318cc63318cc600000000000000000000000000000000000000000000000000000000a2d11a2d11a2d11033180331803318033180000000000000000000000000000000000000000000000000000000000000000008dda46376918dda463769111bb4888dda4446ed2200000000000000000000000000000000000000000000000000000000000000000000000000195bd1ccade8e656f4732b7a3995bd1ccade8e656f47000000000000000000000000000000000000000000000000000000000000000000000000000000000021d3493874d24e1d3493874d24e1d3493874d24e1d34930000000000000000000000000000000000000000000000000000000000000000000000000000000000002b31559acc5566b31559acc5566b31559acc5566b315590000000000000000000000000000000000000000000000000000000000000000000000000000000000003867327e19cc9f867327e19cc9f86732770ce64ee19cc9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b37ca3966f9472cdf28e59be51cb37ca3966f9472cdf28c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000876ce2d876ce2d876ce2d876ce2d876ce2d876ce2d876ce2d876ce2d876ce2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8af99eb8af99eb8af99eb8af99eb8af99eb8af99eb8af99eb8af99eb8af99e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000488fa3fe447d1ff223e8ff911f47fc88fa3fe447d1ff223e8ff911f47fc88fa3fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a952b02ea54ac0ba952b02ea54ac0ba952b02ea54ac0ba952b02ea54ac0ba952b02c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eff56b6fdfead6dfbfd5adbf7fab5b7eff56b6fdfead6dfbfd5adbf7fab5b7eff56b60000000000000000000000000000000000000000000000000cc63318c67f19fc67f19fc67f19f006801a0068000000000000000000000000d6b5ad6b5ad6b5ad6800afd7ebf5fafd7ebf5fafd7ebf5fafd7c0000000000000000000000000000000000000000000000000000000000000000000000030883c220f0883c220f0883c220f0883c220f0883c220f0883c220f0883c220f0883c220c00000000001963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (i-0) else
  (PackedSmallRibbonCues1.atIndex 1024 16 14 5 26 0 0 0x3193800000018c3c0000000d5ea00000006adb0000503e165800000018acc0000000d53200000006a7f0003b4fc13f8001da7e09fc000ed3f04fe000769f827f0000000313381954c40099c0caa62004ce06553100267032a988013380000001a93432c3fb9049a1961fdc824d0cb0fee412686587f7209340000000d466000000042230003b4fc1118001da7e088c00018ef8426000000061fb032a98800fd81954c4007ec0caa62003f6065531001fb000000034f086587f72078432c3fb903c21961fdc81e10cb0fee40f080000001a71c000015f6b74000000045a90000419e2cc0000000186000caa620030000000006966000000034a60000000194cc0000000ca34000000065010000000327400000001933c0000000917a000000064a4000000024490000000191e40000000c8c0000000064470000000321700000326e0800003318004000001afb81200000d7c00900000001200000308830000001844180000 0xcaa620caa620caa620caa620caa620caa620caa620caa62000000000ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00ed3f00198b0014df001325000000caa620caa620caa620caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee4000000d930d930d930d930d930d930d930d930d930d930d930d930d930d930034000000012a30011ed000000caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa62032a9880caa62032a9880caa62032a9880caa62032a9880000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9000000000ed3f003b4fc00ed3f001e1d001c49001add00198b00185300174f00167f0015e30014f90014430012a30011850010e9000000caa620caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62000000032c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee40000000000ed3fed3fed3fed3fed3fed3fed3fed3fed3fed3fed3fed3fed3fed3fed3fd450d450d450d450d450d450d450d450d450d450d450d45004c602700152000000181f00174f0016170015e30014f90014430013a70013730012d70011ed00110300109b001019000000000000caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa6200000000000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee400000000000000014a600052980014a69a3cd1e68e09c04101a00d004e05b02080d004e01a006800000001af8051406be035f01af80d7c00014bd3a5e9d2f4e97a74bd3a5e9d2f4e97a74bd39db64edb276d93b6c9db64edb276d8076a023c00d0004e001ee009c0034000d00000001019000fb1000f63000000caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa6200000000000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb90000000024b5a0125ad0092d6800000195bd1ccade8e656f470000000024b5a0125ad0092d6800000195bd1ccade8e656f470000000024b5a0125ad0092d6800000195bd1ccade8e656f4732b7a3800000000198c000cc6000663000331800000000c220c06110603088301844180000032b7a3995bd1ccade8e656f470000000024b5a0125ad0092d680496b4024b5a00198c000000000000195bd1ccade8e656f4732b7a3995bd1ccade8e0000000000000024b5a0125ad0092d680496b400331800198c000000000000195bd1ccade8e656f4732b7a3995bd1ccade8e000000000000000331800198c000cc6000663000331800198c000cc600066300033180cc603318000000000c220f0883c220f0883c220f0883c220f08830cc6033180cc600000000000656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1c00000000000000066300033180cc6033180cc6033180cc6033180cc603318000000000c220f0883c220f0883c220f088300198c000cc6000663000331800000000000032b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e000000000663000331800198c000cc6000663000331800198c000cc6000663000331800000000c220c06110603088301844180c220c00663000331800198c000cc60006630000000cade8e656f4732b7a3995bd1ccade8e656f4732b7a3995bd1ccade8e656f47000000000331800198c000cc6000663000331800198c000cc6000035a0001ad0000d680006b400035a0001ad006801a00000000000000000000000000000000000c617185c617185bee6fb9bee6fb9bee6fb9bee6fb9bee6fb9bee6fb90000000000000000d7c035f00d7c035f00d7c0000c220f0883c220f0883c220f0883c220f0883c220f0883) (i-1024) else
  if i < 3072 then (PackedSmallRibbonCues1.atIndex 1024 16 14 5 26 0 0 0x1e22c1068000000187d4086f3cc03ea04379e601f5021bcf300fa80000001877421d5a3203ba10ead1901dd087568c80ee843ab46407740000000d3860003c4581c30001e22c0e18000f116070c0000000c35604379e601ab021bcf300d5810de79806ac086f3cc035600000006991087568c80c8843ab464064421d5a320322000000069770001e22c0bb8000122ef5a000006db52bc0000305a555000000028a0801a108e050400d08470282006842381410034211c0a08000000184a4086f3cc025204379e60129021bcf30094810de79804a40000000d21e10ead19010f087568c8087843ab464043c21d5a32021e000000068f50000000007a80000000d3a00000000c1a0000000060b8000000030500000000182200000000c0e000000006058000000030200000000180a0000ed3f0050000769f80280003b4fc0140001da7e00a0000171b803000000006000032a988000001954c4000000caa6200000065531000000 0x788b00788b00000000000000000086f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc00000000000000000087568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a320000000000000001e22c000000001e22c00788b001e22c00788b00788b00788b00788b00788b00788b00788b00788b00788b00788b00788b00788b00788b001a0d00000000000086f3cc21bcf3086f3cc000000000000087568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568c80000000000000000000000000000788b001e22c00788b001e22c00788bdee9bdd01ba02be04e008200ea01ba02a4041008200b60138013801a0000821d46e9a05b16c47904340b6340821a0340d0005b2710482dd7530d38752d9a0b6410d068000060b005bd0058900589005550052100507004b90046b00000000000000000000d0847d0847d08470d08470d08470d08470d08470d08470d08470d08470d08470d084700181f00161700000000000000000086f3cc86f3cc21bcf3086f3cc21bcf3086f3cc21bcf3086f3cc21bcf3086f3cc21bcf3086f3cc21bcf3086f3cc21bcf3000000000000021d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568ca1d5a3287568c800000000000000000000000000000000000000000000000000000000000000000000000000529a94c000014bd3014bd3014bd3014bd3000000caa620caa620caa620caa6200000000014a60014a60014a60014a60014a6000000014bd3014bd3014bd3014bd3014bd3014bd3000000caa620caa620caa620caa620caa620caa620caa6200000000000000000000014a60014a60014a60014a6000000014bd3014bd3014bd3014bd3014bd3014bd3014bd3000000caa620caa620caa620caa620caa620caa620caa620caa6200000000000000014a60014a60014a60014a60014a60014a60014a60014a6000000000000014bd3014bd3014bd3014bd3014bd3014bd3014bd3014bd3000000000000caa620caa620caa620caa620caa620caa620caa620caa6200000000000000014a60014a60014a60014a60014a60014a60014a60014a6000000000000000000014bd3014bd3014bd3014bd3014bd3014bd3014bd3014bd3014bd30017d1000000000000caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa62000000000000000ed3f00ed3f00ed3f00ed3f00ed3f00ed3fd624d624d624d624d624d624d624d624d624d624d624d624d624d624d6240000001561000000000000caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620caa620) (i-2048) else
  (PackedSmallRibbonCues1.atIndex 1024 16 14 5 25 0 0 0xa2514982a10a2514982a10a2514982a10a2514982a10000000668800000005e710000000665800000005e4100000005e2a00000005e13000000065fa000000065e100000002dd600002b381d600002b381d600002b381d600000003dc700036bd81c700036bd81c700036bd81c700000005db00328d5101b00328d5101b00328d5101b00328d5101b0000000065970caf3b701970caf3b701970caf3b701970000000657e000017fa5750000117a16d00000d6a1650000000255c00000003d4d000073cbd3e00003efad33000031fa92900000005115004d4ff0115004d4ff0115004d4ff0115004d4ff011500000005cfe0328d5100fe0328d5100fe0328d5100fe000000064e50caf3b700e50caf3b700e50caf3b700e5000000064cc000000030c0000000060a8000000060900000000607800000006060000000060480000000603000000006018000000060000003c4580000003c4580000003c4580000 0xa25149d128a4e894526000000001f18800f8c4007c62003e31001f18800f8c4007c62003e31001f18800f8c4007c62003e31007c6200f8c401f18800000ca3545946a8b28d51651aa2ca3545946a8b28d51651aa2ca3545946a8b28d51000000caf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedc000000001f18800f8c4007c62003e31007c6200f8c401f18803e31007c6200f8c401f18803e31007c6200f8c400000651aa2ca3545946a8b28d51651aa2ca3545946a8b28d51651aa2ca3545946a8b28d51651aa2ca354400000001f18803e31007c6200f8c401f18803e31007c6200f8c401f18803e31007c6200f8c401f18803e31007c6200000328d51651aa2ca3545946a8b28d51651aa2328d511946a88ca3544651aa2328d511946a88ca3544651aa2328d511946a8800000195e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedc000000000000000000000000000000000159eb3d67acf59eb3d67acf59eb3d67acf59eb3d670ace000000000000001b5ef6bded7bdaf7b5ef6bded7bdaf7b5ef6bded7b00daf601b5ec036bd806d7b00daf601b5ec036bd806d7b00000000000000000000000ca3545946a8b28d51651aa2328d5100000000000000000000000006579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579db800000000000000000000011ac00090a00046bb65b2d96ca954aa538823a90482340d00000b69c82826868684e4e3434341a1a1a00826868684e4e4e343434341a1a1a1a00fdf878fc7e3f1f5b93c9e4ef35fa2d140000000000036bded7bdaf7b5ef6bded7bdaf7b5ef6bded7bdaf7b5ef6bded7bbe057c0af815f02be057c0af815f02be057c0af815f02be053b8af810000b612b21537464ca911e1d430c5488f0d01381a0270005b138410ea34082959ee5b11e478d02704e138000060b005d700589005550052100507004d3004b9000000000000000000009a9fe9a9fe9a9fe9a9fe1353fc26a7f80000000000000000000000328d51651aa2ca3545946a8b28d51651aa2ca3545946a8b28d51651aa2328d511946a88ca3544651aa2328d511946a88ca3544651aa20000000000000000000000000caf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579dbb2bcedd95e76ecaf3b76579db8000000000000000000000000000000000000000a83a83a83a83a83a8300000b79900b79900b79900b79900b79900b79900b79900b79900b79900b79900000086f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc000000000a83000a83000a83000a83000a83000a83000a83000a8300000000b79900b79900b79900b79900b79900b79900b79900b79900b79900000086f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc000000000000000000000000000a83000a83000a83000a83000a83000a8300000000b79900b79900b79900b79900b79900b79900b79900b79900b79900000086f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc000000000000000000000a83000a83000a83000a83000a83000a83000a83000a83000a8300000000000000b79900b79900b79900b79900b79900b79900b79900b79900b79900b79900b79900000000000086f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc86f3cc00000000000000788b00788b00788b00788b00788b) (i-3072) else
  (PackedSmallRibbonCues1.atIndex 480 16 13 5 25 0 0 0xfb800000002f59000000066800000000cc9c000820609380000002f1000000005df200000007ba80000001769800000032ba0a2514981740000000ca840000562a4b800007ed08f00000d69d10000000079e4000820603c800036a5c6b00003bbacc0000052151580000001321801e927c043003d24f8086007a49f010c000000131800000002e1902865c40032050cb8800640a1971000c800000032000 0x4c20984130826104c2098413080008207040e081c1038207040c000410300820601040c0208180410300820601040c0000050cb88a19711432e22865c450cb88a19711432e22865c450cb882865c41432e20a1971050cb880000005128a4e89452744a293a25149d128a4e89452744a293a25149d128a4e89452744a293a25149d128a4c00000000000000000000000000004c200026100013080009840004c20002610001308000984000000004103000001432e22865c450cb88a19711432e22865c450cb88a19711432e22865c450cb88a19711432e22865c450cb88a1971000000000000000000000000000000001308002610004c2000984001308002610004c20009840013080026104c2098400041038207040e081c1038207040e081c1038207040e081c10300820601040c0208180410300820601040c02081800000a19711432e22865c450cb88a19711432e22865c450cb882865c41432e20a1971050cb882865c41432e20a1971050cb882865c41432e20a1971050cb880000005128a4e89452744a293a251498000000000000000000000000000000000000000000000000000000000000000005890002b78001554000aaa00053b9c270a2aa47b986410ea208680d0340d000000009c9c8268684e4e4e4e34341a1a1a00009cd1a34346b4689cd1a343468000035a064c0c9817902f2057c0af815f028a051400041038207040e081c103cd6b35acd6b35acd6b35acd6b35acd6b35acd6b35acd6956300d00008f0f715f2be4787b8c31381d42d81a0004ac7b85b0b6c9ad8a2a3c821ba6196c478ea2d89c1a0340000000a0e0134c024f80000f493fe927fd24ffa49ff493fe927fd24ffa49ff493fe927fd24ffa49ff493fe927fd24ffa49ff493fe927fd24ffa49ff493fe927fd24ffa49f0000000000000000000000000000002865c450cb88a19711432e22865c450cb88a19711432e22865c450cb88a19711432e22865c450cb882865c41432e20a1971050cb882865c41432e20a1971050cb880000000000000000000000000000000000000289452744a293) (i-4096)
def cap1_1 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (PackedSmallRibbonCues1.atIndex 1024 16 14 5 16 12 0 0x49143d66d8c0fabb05ccae800000002753803d91761ea000852b02453001f272648a4018ee0191942000000004e71025936565ccc000053e4c9680dd54d899270279d3253641000000009c5c01fe3ffca8900294a4b910e00739b44221409bbbb146c0e0000000137d004347d894f50050943b21e200d534ce43b4086ec448c738000000026dd8000000031af00a926ae434e017263a4867c08f53ba94ca80002df54584000000009ae200000000c594000000018ac80000000314d00000000628200000000c4d40000000189480000000311d00000000622200000000c4140000000187c8000000030ed0000000061c200000000c354000000018648000000030bd00000000616200000000c2940000000184c800000002c8e030d3586610402ae9e6c91e400000001c35800000002c6001471eba50ac011a4e0c813800000001a20800000000041014f1de4487001124c7c80c002ccc3b901400000000002800000000603801264c34705402f4c2090068000000034000 0xbdb575a7ed1fc82839598ecaca48f1d60c2848216b06b00017afa6588271a5533ea26d16a0a90000000091092434046a1a630fe0a228844ba20a5b1172e44b3f91927435aa0000001d0c03fc808fd013ce02bac061e80e2bc4fe82d486c9090044419548665d7ea462887a6c44504200264c0a64707cdcae9a6c582a160222284800547494cecd2a9f8a06a14bc3251c205f0000091fd32b4b96cf97dcd10a8b2173403348071e10fefe23f6452130bdc42ac20ad04eb8b90000000d8201d740416808fd0d4108006ebf47b5f0d563967039b52d04826f4a585e7107978268c691c9bda69b1f0000b61382222702be32638e93e7ec6b457c444340222104000e07d28c56b92add9d5931300130c9d83dd174085023007400047823e92c21150c508265f70edf21fa5c44338937e1003a231c863998e3732155e65d55111e336fcce7ac00000037a807df01c583dd7c7365281da25c55a3d4c424c621fc006a66625e262238004a6090a6d69e9a62f4cfaab97a6f4a3f00771e2d56658eeb41a0fcc0002c1bc9d47e5d104272fb33975698940c9f48ef08290d7621cb303d4a884a811fe62775857748c4ba1c2fa425c8cbaaa223c66df99cf580000006f5020382711a5f9e29820e689504c8e0238700e0005a58563a38020018162e465e9074a656c8e0765a3e22206c0200664a487aacc4a308e579a6014d03b92a21bf0dc01300000700e1193aaa2d085f612f042ae7861850dd741fbec498c0ab95197543d5d4974c985a842ab8ccf9b39eb0000000068d7297df8af9b3a83b6dc57d5bd5bda9ddde2be79ead908a9e7e7872524c120c2000144256848ab05460862a1c0e000c660a168a7c88d6ad88f1a0549041a03406800068341a15295b5a0000012b01a8e15030ee409f58671e3fee289119480fb389db563c040292af01e77e662dda29e000000070f00fbe0232404e680ad10197e03844000000000000000000000000000000000000000000000070f7df8c99cdad1cbfe110000000000000000000000000000000000006db7ab87b9cdad1cbfe110000000000000000000000000000000000006db7ab87b965a83befd270000000000000000000000000000000000006db7ab87b965a69c23d270000000000000000000000000000000000000006db7ab87b965a69c23d270000000000000000000000000000000000000006db7ab87b965a69c23d270000000000000000000000000000000000000006db7ab87b965a69c23d270000000000000000000000000000000000000006db7ab87b965a69c23d270000000000000000000000000000000000000000005f167370f7c589597fa69c23d270000000000000000000000000000000000000000005f167370f7c589597fa69c23d270000000000000000000000000000000000000000005f167370f7c589597fa69c23d270000000000000000000000000000000000000000005f167370f7c589597fa69c23d270000000000000000000000000000000000000000005f167370f7c589597fa69c23d270000000000000000000000000000000000000000005f167370f7c589597fa69c23d27000000000000000000000000000000000000002b7e0b2be1d41040680b600080d88994789a77068c5b34fe3b32b235950ba040001c32644a9a55f3b8d23cea5da246931a972a8bacfebfcb30ed93baeaf9cc227188ca4f3a900000000000000000000000000000000000000000000000056f01c0004c0c0e536525906f6387257447ce416c066236241200082a323a5c7eba8e7c8458a21d1769bf4dfaa3d726b93665b66dc06ed3805c29e3bf2460001601c2c0b000a64531ba677f5a1b13559423404a2010003e141e283256606a8e303a817685602130250043522d563140b7780005555d768d7297c5895a35aebbd5ca5da9df7e5fe79f159f52caa2a01c8a1e50cb8afdb0cc9abe7a9e8e303a2a003e481e42182294c778000000000000000000000000000000000000000000000000) (i-0) else
  (PackedSmallRibbonCues1.atIndex 1024 16 14 5 17 12 0 0x4b73000000004b61000000004b4f000000004b3d0000087b432d000000004b1b000000004b09000000004af700710df11ef000a512d922e8011b1b9a2ade030b2e572ed3000000004ac100890dd322b900a1125f1eb201051a752aa8029f2aeb2e9d000000004e8a009d0d8f2681009d12072279010319f02a6f026128c32a65000000004e5200000000324600dd13a32a3c00f51b5b22340519347d3228000000004a1600e70e932a0c00d914152a0200eb1bad21fa049b369531ee000000004ddb00cb0ec725d200d9149b29c800fb1c6f21c0054d3b0131b4000000004da10c0b3ded399300000000498100001103417100000000495f000015c94d4c033516412d41000000004d2e00000000491c00000000490a0000000048f80000000048e60000000048d40000000048c2000000004caf000000004c9c000000004c89000000004c76000000004c63000000004c50000014f9304400e31bc1203c057f3375342f0af387dc3422000000004c0f008912871c080093169f20000 0x145245eec19eb872c02059096194b06f805e00000088d024c40a3502d4c0c8b038340ff70481c140f0592c18ef0759c215d09c3440c521b4d2c56d92b40000021ec094b028d40b390322c0df703ec411ed04f6c15e30621c1ce5098f4403d213a53938eda580000021ec094b028d40b390322c0df703ec411ed04e9c15e30621c1ce5098f4403d213a5399ceda580000000000d001ba02f2042a05e407b809580b120d1a1144149e213638cf7185e22d71edb7b4b000000878024c40a4b02d4c0c8b038ac10190461413590558419bf072c42059096ec2bb91017876db3d199f69dfd8f00000021e00931028d40b530322c0e2b04064118504d641561066fc1cb10816425bb0aee4405e1db60f4bf7da77f62400000082d0245c0a01b962a3630b880c441003024a2c54886a666244402204001612283e6e9e80143039d9e95d8e92a8370b0070580b0000f0e047a4adb15b9e82ce3983f84c0320002789e2aa901d6d1a0fec4440b124544ea7154bc5cbf19688703b1f5fc8e9c3c3fdd498e61740000020b408fd2aeadab08676665646360c1606100024f9eaf4280f910608080182cbb07813800c32707b986478b61a03406800000341384e892e590997a1f62c0258000060181187422679976c42064a60d7ec1d960401608bc6133302a5d05eae0d5141e6a846a0902bf42b550eff400000082d002dad9529c411a09c4e2089c340d06800006882684e3434341a000000001a1a4e681704304337939e7601192c8650c819000010d851f4370b71783f89e1c82c00022110803c1aea83c605df20c94c1afd83b2b08028117842665054ba0bd581aa283cd408d3e2057e856761df18000000070f7df8af9b3ab7c09c3dc57cbfcf3d0dd75da9df7e45521283b8b42505a08000ae2649120a7a9ca5713cc4b26c7462360a1200082a323a5c98badb2bdca3a87e6f65884342fa1da0ee0020009eaae7c13da911a644b80145e857d117eac68bc1cf14813824b00c97052071e535ee9dc000000000070f024663dda29362873daa545123b4c828c980fc00418e8328781003c07800a824e8c1f86996e470fe8f68411a271a0d004134414e75b675828ed7706274c43af2b41b910c05f0000090ae1392945f68e508b0a1333c2a9805fb90d9461f29848d50ad7221fae5ca4d1c3148ab6000000000003ae8081303a328bfee6e0ad72077bc9b6aa499886200338b01784008804002868d2167798c55102390c69364692025102f001f245d62cf383d90a888e672a5bc44e31420e10805000004c07e18048871da820999c154b82fdb86ca00f9462469c56b910fd72e5268e18a455b000000000001c3c03e28089597de0f66fd5926524d0262f307c013e426c000020f184cc525b325ef26e28a4d34132955cd7dbdbd86e0000006a201d0c082d0245c0a0102bac0bbb033640fff0000013802d804fa078409c010dc2b893d4349f55b7d66bc86c99ecdc044f21c556f1fa27f966c000001a780743020b408fd028040aeb02eec0cbf0370c1103048ec138d00000008f0023c00b6002cb00a0b41b3b84aec0d1ca201044f378c9c42141e5d00d255fcc5e038a0aea946e748b691517a160000e012a15c2d0841c403482084a4161083e060987e182cc3f7a8960a1687037e208fec189ca4c11137be40000024542186338870000024362181339110000029bc25e234b6c0000030e525e134c7a0000039962bc3361e200000130b0e5d4af1ad8e180000060e43cef33f9377d100000167f11ac4d062df458000006f6846a3342c37f73000000d750531426e9177410399e60980000000000d5b0531426b1177010426e87180000000000fff069d436441b6710c7df02680000000000fe506904360b1b68d0ca1f345c0000000000a3502db40ca503f2c125505acc239a0e3dc725545d27f4ca000000000027340ad1030240ec70440c145d07b4c34d51c9551749fd32800000000002734056880c2301d8e043a40a2e81e51069341bc488ba6c056f0000000000053480bbb0209a04c940dbc8323d0b0ac271e4bf5bc3ad70000000000050d80b1f01e5e046e40bf582bfc0b0ac271e4bf5bc3ad70000000000050d80b1f018ae03c5408cf817eb0572814b184c50980e38a33c00000050d80c7101efa055840fb78378a0ce7c2e600cd8dc9d93000000273405ea80e790267e06a3c1bc50673e1730066c6e4ec9800000139a02f54072f813250344e0b5dc2f828b41833bbd2f9a000000070f00fbe0225404bf80ba1019e603d240b9c0175a02f5a0600c0c2e818bb42448a4f85685de65a6dd72f7ba84c8e798c000000082082a7b8613e692c0900113c192a214c77a295dc331dbacee58ca510f125e82168c38342000a75500a6892b593d3dad86096c379927c5a213603a00000020d916c16b161f26e150bc2eeec966622c5f8480a0000003a180813011fa0279c058280c5701c5603914075680e9378b0e262c18800145020e64f30366584895a794a1b20594449001f3e4362) (i-1024) else
  if i < 3072 then (PackedSmallRibbonCues1.atIndex 1024 16 14 5 16 13 0 0xaa5f9463edc000000004aca0052935f1ec3006a997f22bb0179ac482eb0000000004a9e00488fd92296005494ff1e8f008d9cbf22870252bb272e7c000000004a6a005792701e63006e9927225b01a1ad942e50000000004a3e005c90a92635006096671e2e00f5a2b22a240b1ffb0e3e15000000004a03005b946a21fb00979cc225f202c9c24d2de70000000049d500398f7c1dce006c966925c5009e9f4921bd0250bd4b2db20000000049a000338ed91d99004293331d92007c99e9218a01f8b4492d7f00000000496d002e8e551d66004292a51d5f006e98b921570197adb42d4c00000000493a004d8ec62531004993181d2a007899e121220200b3582d170000000049050000000001050000000048f30000000048e10000000048cf0000000048bd0000000048ab0000000048990000000048870000000048750000000048630036908d1c5c0031938f185600609905204e0150ab21284400002f9a40340000000048220042912f1c1b004d96141c1400ae9f0b240b02a1c35d2c000 0x9bff1635e87b4dd5afe97dcfb618e61e7a24b020e8081014c000017ecdf8638771b17000000000000000ba10315c0cbb033640d0d0356c0d8f037740e2b039e40e93a0c971018202002c4943eddaa648925c5a3e22060402001816142c445c8e8f0ed5792493404ac5b05b0000340d07535a65146c700cf5038010f0603cef10614472513904590618c7470ee31db590cec8bc00000000000000126e8a60655258445a6322281400060c4068a2878db278e54a62c7880014ffc0b5906b2c21300b000f4f6170b3f6cc1449ef2aa3bc4484a0f2000084959f47a16560d65e11c904e4116418631d1c3bcc76d6433b22f0000000000029780000030f40d27035a80d8fd98ed6bbcfdb2d48d560900ade67be9e7e443e1e32120c06001442566ab2ad5195ca2dd4186246904f0002047d1643b2abe0655d0da543a6f0fc243e3710ddc49c9145c45a9419868752b3373d9c80cb8400000000000a4f072daa9328538d487c40980a02a16038000c3840c3ab99294028712120021518aaa377116b3e0b91e8550c00b0000f0e095c52a1a69d283e0c9b934624ea7111329c0a1fdc284c2a701e10000020424cd34468077436c0000000000293c0b530315c0d510362c0dbf037c40e11039140ea903b840f154e413441340b0023345b825b4e4134419531d649d1d09420150001414293126da927d033c1a2bf0352460178090001249da3385c1a171e74141cc59b119544748833949a01dd0db00000000000000000000ae402f540c00030f40c6acd86e383c64a0f14140155495d650f002c5468f401b4b44e204c24c1a89c3216e6b38a5d411c070a0002001b376996e1d3354e08af098a6ecac9342905cc0005e268a15e5e8b124144f5915cf0607c1b2b47c792cd4154a6a4edc0000000000000000000ad102f540bef8f224ca9460b8002081843e810bc1c69332b129e2e4048210043800ce8a08c784a363c0e140020262c6686da970eab2f44c4746b8ab14a2ce6c51d32000045956cb50f6ec4310126ac515816b6466c11d96c8adc34ac1a3e8cfe6400000000000000286c0aeb98e1f3d607111a2400b0c24bdc3e3488c24615b1548ce151c1c01318c4a46a4a44240418120c0600485c70b8830cdd381a99e4bccae1312746990c8001605f5524160d54439710f8a0439d128f4521116ecc67bf1dc508bbd350adaa46d7fe4000000000097f009d68d137831d5c8a3d9d894310c064000054bc005143d74dd95ee4764dde27ce8a945040302010000a141e28668ac8c433c7ced4f706bbd47a8952a000230aa2d09c5fce180f8a0439d128f4520f16ecc67bf1dc508bbd350adab08d7fe4000000000000000000000000000000000000000000000000000000000000000000000000000000000c315bcadc00000701443c930f76f175000001be210e3cc387bc2e8000007f682b29175c90542bdbfc0000056541e560a7245c8541d1efda5000001595064881e280d2b45c2d41d2efedb000000000000005494323d18a95c13280000049bc18bb0c120543e331458fecc4fcc00000413414df0766c32f617744ccc0643db16e2000000000051741e7a0c80050e31ee68d175659eb1d3800000000004bc41b2b0bd184edc1e8e4d20c6721b2f0b00000000004cfc1ac30b9584e981e8a4d2846796f33ee00000000003c5414910710029560f9307d38471f73a66000000000000000cd50419c12d7056bc1db50b3f844d81f3b91eddcf3ac0000000000b6d03294103304a8c1595075342cc8112e87d2e481ff56a1000000000029a40cd9033cc0d0d035640d5b58a940c482100404018965cb22287c82ce4545c00c624ca6cbd8aa7e6c402e360a2c00081018204264a0a721c4d0b400188488bc22858168a53753d7329300000219046b070509f50d4f113015be1b3621f62f6738134307518165f1f7fad77780000000000a6902e1c0ba002e840bd5030240c3d0315c0c8b032fc0cf30349c0d75b192b4874b0f10383800c64918568577c798d1d72f60c4c190005b37ed5ea68ee61258d43e09000442a1915329d0e5376a52bbd59c838c30d609e00c0005221c94623f24) (i-2048) else
  (PackedSmallRibbonCues1.atIndex 1024 16 14 5 17 13 0 0x32879b8fa3802cc529c8cfc04b646a45e6813cd84303b2600000000258a0000000012c080000000095e0000000004ade0000000025660000000012ae8000000009550000000004a96000000001b448035c66408a0403e24e924cf000002af5466700000000252a802bc53c4793802823c464c8a05b342853239000000002513801dc43989878019e2e90442c028527132e0b00001594a2fd00000000127a00126268c43c001291c1925d7026d9cad98e580000000126e4014623ea436200d9191621a9012c949214cf800000001263400000000630200d313dc257800ac8f3c90b8016f50974c5900000000092a4006d0fd31d4b00628af590a1808bc8fa0b4e038c32e5e7a52000000004917005589b210878050470ec94180c3a85ce61f40000000048e80047889110700037c5f68836006be5a4c599a0000000048bb000000002454800000001225c00000000910a000000004873000000002430800000001213c00000000907a00000000482b00000000240c80274474c7048016e2f20401401d123c128000 0x84cd3942220002080c101043883a6e84684e4024250e161200100b34536b7ccced4c212328484558410010819fa653b09998ebe5e712fe3a1721476a15406393090a12f01a500000670ea4cb574939b73fc198125c11740000058c41a5b0804423e20a14031500f4b451e71927c73352082493813d2a16db9b6108000005e0c22fd0bff83b56149e8650d1ef2c8f1e2cee1672bb3554000005e0c22fd0bff83b56149e865311ef2c8f1e2cee1672bb35540000048d816cd0766823c90a8403904114084fec1789c6a862593cf9925d3f6e6e4000001359060d41c9808b542d000dbfc42cc135e85c9319e1c91573d4016f6bb780000000444c1547062ec1d63095282d840d720410914b846a8225870bc6f3f07d7ba4bdbf00000043a011ed051cc17eb079f4248d0ac80322d0f56c496b166dc77fc2dc80f5da5cd86eba6000000f630479c147305fac1e7c0923431510f568496b15ea066e51e108b7203d7697361bae9800000000000000000000000003991d2eeaa7763cc5ef6fc880d41c621916d8eb491657b33eb59273573e29180b030079777a8392a7ff656e91964208921c0600010262f412d9fa0000007c809d207c205ba83c70273418ca0cf1080185868329b1f309994584e752cbbcc4c0000000000000000000ddd038440e45039e40e3c0397c0e7903aa80ec703c440f6018109a06d22cd07c90d921200608903a160782d088080018048503e3daad991d8796be51d4362d02c413304700002313a24145d6e84d486c151cc5ea51acc095fe2ed60f9885ed4efa46000000000000000000036a40ddd038440e45844051a71281045017000b48066402b5e307e2c9967d644b3227009d849fa0a1a2d78d8f819d2944105f08f0ca0ec0d8070000c423c734650000007f809ce08fe0660045b82d9018380f6009ec86322401f286ea3d2d9b234a51bbff40000000000000000000da9037740e11039140e7903ab40ea303b1c0efb03cb80f609582633f2a140031a6919681868b9095651da00d051188a03d14000442a19150ecc68d57555eb49735f2961980c33170310000812283825ec8cb10d8449e914b6c5cba1ad207c062e9d0f8ba5d5c6effd000000000000000d67036400dc3c6af9e8a5d3b1e0009153b0c2c5990c1887255392d170a08000b021326395d81aaa246bd4e388831044806400044312fd1968aa30beac34d40e11c392d0f5ec421a1203c539315df462862140cd3ec5258a7ffc000000000000000c36c71ca5cd3cf3d27d67d9ddd5e07e2be6ee91ebb883cdb8c1391c4e06f44284d8511b06c0104f2cd976f412d1c060108000e3364a6ee91d76c5d344a2e71c81e713313615100009f19835156891014c385c331a0588b5c2b57ce1b952ace83be0000000000000000000308c0c71032880cce952234ca501f3c6478c001ac0a43505a7a9a6a3e2a291c080e14001f394666aa3d171b32082f43b02f0300240001f0a909d5b32ecdf56d8280b453d6dceb13d1231924217e26781f7004600007751af066f55f59efb1d000000000000000000033640d270356c0d960370c0e0e038f80e50039c40e9c593d364100071a3e5a9b665f56514a579a3f1888c2a0d8641408030001e241f9bb2f97779bb4f7254152c420b19114718a24a38500020855296d1545c5fd21b6f480472fb9901c2607ff0469000000000000000000033640d270356c0d8fd3cbb4825c3f1f111831001c41559ecbc8a7856544382b150e17002d40539ac7a490ada628738446c3c8009f4920580a52f4981be5200c7b835880e7683ef3114a84c541545c5fd21b6f480442fb8501c2607ff046900000000000000000000000000000000000000000000000000541518584737e2222cee60ae97c00000696c259c0b49c34c81488061c21ca2893e65c56ede8e000001a0d095682cd50d1a05131184ec712b24cc17173b7ea000000617c21370c8e44bdc1b2f0bc695ce66ddf600000171b07ea42b620d5c049b71b8ccba715db96ef0d0000016e70696c23320c53048db1ac90b8e55d482ec970000000000000000000befc4cc11e7f8bcbf5eb2aefa800000133f06904286f0d9b04cbb1def4bd985e77ef352000000fff0465c1325058c41c490871434e01317876ea2f3f179febcc68000000000000004b90196408a282fc6116cc6d75305417d4ebed8c0000000000f7d04cfc1b4509a943226114ac54611ba18c24a60e7f055000000000003ab4130b05b9c1fd70b6d044ba1501c6e4a3084584cec25a80000000000c570349c0cf20349c0d6ed1a34689cd1a1a346801a68d1a68688f685b342734271a0d000d3427345b911de5e1423809418830060000d8381b8be5da3c) (i-3072) else
  (PackedSmallRibbonCues1.atIndex 480 16 13 5 16 13 0 0x12c9800000002581000000004ade0000000095740000544d2a580000000233a000000004a50000000009458000000012820000000024f20000132245c200000000933c016e4b7c86380454d7490bf023bb8442d6800000000928800d23efc74d80324a8a9292013fa51c2d0e1161fd7671e400000001233801dc8b08c61007f987120b2042d679e59380000000121e000000001830004892c51c520149379858780d231578c090000000024000 0x12768569a1cd2889b43828d73bab74a0000005174193a0785c243c0b50037b80000052321a434928a2de44f3fd5eefaf2eb0000014770608c1d110aa0034f0114b85585199448f1f2ce04ef0259756c95b0000014770608c1d110aa9034f0114b85585199448f1f2ce04ef0259756c95b0000000000000000000e74044fa13a68639622f5ce5fd550f29cd400000123b0000004bd026f0109a06cb829550ba383e64124f856e21a2788163299d4e3f557bcacf6d00000445c26e616950d9b0800c4cb02e051d98920e8a04a685e498a2dea1e9056de2b6754000000000000000000000009a8c2bcb0d9ec39d610dc45a891d98c8c922b8c0e877571a2ad29000000e2403c30110304e84172006f8420d10a34032680e728442a14cd85e1f1b0bc7ec326300bf783f9897c09bd1800000037a80efb0433c1322059941a7907ed027c00c0a037601087050d016bc068641eb3c94122e930f9ed5d932eaca000000dea03bec10cf000000d0c0eae0c920a4f0741848bc2efa1ed611f38aa8467ad407829ca9cd97632abab280000000000000000000000000000000000000000000000d53035f00da30373c0de4895d40000e1f324b6a94c6b6a2968888ebb89a785134180f000a16202f577fe7b79161821d31d8000dc9461c2830b6905348a7dd05ba10a50489213e1c581218ca885f028db8d4d34dbde5b14000000c09030e00c6c0328c0cc8a36a03a6cc8c141830026a70204d8538168983716084280b0000808028aa05058c4edd9a28c4106048d8aa0ba0580d800478ae226c56b9967478465af6548cff12c386cb0df4133000004c0db8a2a5c7ae61389094a9ca0ef40000030180c330319c0c9e032fc0cfe034f40d57036140db3037740dffff6c278b254c1c020c518abeebba9a725d462f3201000732467295e1b511e3dfa2f26eac91a9ac1c20cc0008322a7f1cfda50f8cc43a712a5c52d9174c06a761f0a8951e2edbcfb945ef2efc27000000000000000000000000c57c68c8bcafcd4cf3d22d4bd75dc3df4e24e52e89688c4aba47c80f042028e0018fac2523a45888c09e05c0780a014010000290b76569011bd1ba3486c7015ca4f641d0a001500001c0fc2a44f0825d17172e869eb1f464976e2f79cff0660497045c0000000000000000000000000000315c0c68) (i-4096)
def cap1_2 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (PackedSmallRibbonCues1.atIndex 1024 16 15 5 21 0 0 0x40f414a4202dd02271c400000188b20556bc8449033640461c01f05e2509815990b4824000000cbf901e5f0c1f481120024f5c0b237d278a05db0fa3b100000065cc00e9d6e2e1c0af1cd16ec0733a99364051fb3cda880000032ce0072575164e055d818b16038b69c982027b3b68bc000000195ae0000009ac4028f32c55981b36c24a84124af1451a12f99aba76000000652e80000026928000001346e00000092250000004d09000000267fc00000133d800000099d900000048e3800000266d00000013342000000998e00000048be000000265a400000132ac00000091440000004c9880000026478000001321600000090f9014e20c07480de67e0364000001318c00000090b4014635445181222ae224800000140fc000000007e013b4a4436811c07e21700bf11f2094000000004a0000004c1b811863620980bc74d2028000000a0000 0x21f711f4c6dbe25c10d7b040e5130e358b8998e574682115795bc69f59bc73b10880000013a1c53df0e47c279a85b028e155227745071cc0955bb9c42bfd9a8655e8fb207173af713a13715393617052b1871491aed0d29a2c34b4e638e563000000003e4b2041096040ebb04434704833304d19505483300000b1d16b523062fe63d294b7d5af66a867b5a8d8da07bb4b9ca61e195fabe00000756c73d848ee2c3a9a0d0f2588b164eaa2c1098aa6d9c777e4c1c46402939c4000001d3a0ef205c9c1fc04a3f832ec8f5774e449659264e1dc6bb7f3ca381c9e2c6be0800000054dc0b1bf1178c189692069528a5e31f313c33647f9553520615e66f7347fba491c0da4cea0b402a060b7c83427c81c35dc0f6f57887e0684bafbe2a96c523bb412277db222104400000001b3b280e1fa40703a003a71808c03b257649000018fe25902bf432a239ef41eb48fd51345a3e646f81c374dc0000007ad04048300808d1c2c0d0d80440a183e4e33879711687d8a77aab701b418aeba96fe89dddd7f96e1ea590afe68a8a47aabeccbb86800000307c197e09eb437510ae5439570000001075081e00945d0a8560bf7f0c3f20d9780f2c97eaf27f072831a11f73f2293124bcc2917608cfcf84a3484281a4e15945105d9e283261b439e48a2105f31361371a6a1451b0f5ed50f6ad5e5a400000000705000392ba00000c1e0cffc9acf65f942e222a6123ad99ac510d6abf769cdbf2fe547b5ba7bf13000004dfc51423f8c258998e50fbca9ad65d06b7ab605432b5fab795b4130c379f7c000001db70efc85c701f2e8a0d431af4efff473854c2f5e211aeb77a06a28dc9b6a6bdff0000014ef859ae11d751fe5256f60e3f19ed9d4bb36b8af5c34d38c1a79a931dcce783a5b0e008531b0467e7c251a42140d270aca2885dfa8033c2701cf2451082f989b09b8d350a28d87af6a87b56af2d20000000037d13000003ac07db675ef7d7eb6392302b21bb98074fde2a0e76226babc628a3419db92c0000048e84b723adc28c097534eb548ffa564eb3081ec6d1b06a1d3dc0bf0d159f35000001ba40e3b058c81e6cc9a002f874e56843cbd3d175b5ed9c7c74da60ea59433a97190000004d970a3b1103df16de51e720270a630e0a3cf6f496be57fe0672927a18d90cadaa5c1c63130c26cb06a2b343a3ac4202d01118b8e09cd7b859296c32b3f01da13591754b0a72dee69a85146c3d7b543dab57969000000000000da231c4d538334751eef599a04d248db78d9652b0365adbcc4119a76b391667b0ad09dd000005bb45e40408e298919974f79a923b4f0a2d9e1a1aaed87868ccd54ab44582c300000165b0bc1849231931c820f287acc2d638c8d07404ba2d5852618e9b69e7967e1c8c0000004229088740cb9811b2816f931d09123ac92b43933df93db9c496e455e336475573a07869020000000664501ab330553fc0f2266288f20699b38f7bd828b6fe666c70fdd2b2848d165b725027576b45067aaca36994cb6a2dbd40000000306d101932e80d2ae406eca803aa5a0203c4011f5400000000000000000000000000000000000000000000000000000000000000000018368b265d69572dd951d52d407888faa0000000000000000000000000000000000000000000000000000000000c1b45932eb4ab96eca8ea96a03c447d50000000000000000000000000000000000000000000000000000000c1b47265dd2ae77654754b501e223ea80000000000000000000000000000000000000000000000000000000002ffe463ed4d0c7db725ba1c2806311d13400000000000000000000000000000000000000000000000000000000000002ffe463ed4d0c7db725ba1c2806311d13400000000000000000000000000000000000000000000000000000000000002ffe463ed4d0c7db725ba1c2806311d13400000000000000000000000000000000000000000000000000000000002ffe4c7dab431fdb92fa1c2806311d13400000000000000000000000000000000000000000000000000000000000002ffe463ed4d0c7db725ba1c2806311d1340000000000000000000000000000000000000000000000000000000000000000005b4acbc03d84c5b27b269472dcb59d151c03188e89a0000000000000000000000000000000000000000000000000000000000000002da56bc03f098bc9ecb4a396e5ace8a8e018c4744d00000000000000000000000000000000000000000000000000000000000000000016d2b2f00f61316c9ec9a51cb72d67454700c623a2680000000000000000000000000000000000000000000000000000000000000002da56bc03f098bc9ecb4a39dcb5ba2a3806311d1340000000000000000000000000000000000000000000000000000000000000000005b4acbc03d84c5b27b269472dcb59d151c03188e89a0000000000000000000000000000000000000000000000000000000000000000002da565e01ec262d93d934a396e5ace8a8e018c4744d0000000000000000000000000000000000000000000000000000000000000009d95287ee0000177d32bd529a9cf8c3cf69fb82459ec7baddafc8b757bfb5deedd0bad6df000007262849199b214329b832c048a454c944cb4ff187088eb779157f9b866a80e5103c261caac20d6852110c8761dd6c45c28c77f1b7ea3c67485679246f27ab0000000000000000000000000000000000000000000000000000000000000000000000000000027aa300000532c58c04823341dacf71b67b08949f0d5fc7721a7a285da88729a7b843ebe20000047544b0a32e7241297a28ee9c91bf57d3b3ef1e8a11bc299dc524eec0e3797561b7063791655db67607696df6bb306e34070cf173b5c7694e79f1c7d78b817d785ddf8aaca000000000046984c123da42c7e9e3dd879ceb018bf8d35a71b299fc9d89ef0fe3b1a3e9c4000004198448435fb218f15fccdd4c876f511baff59c09104e7966150a2ab13b7068000001abb0dc5c55321d2f4979b2eb5ce23b438713b5f5a6759eb27620e189d980a2ab22000009dc654460a9d67569aeb41b5781e33b766c544e3ef1e289c059882ed10a4721dd5450ca000003f3c407c322422f314c4cd06c7eac4bc12ca99a29af0da8a9a4f1a2a9b56a3d0000018190c8584e801b0f48c442bb00d2803e7d925ea54d0581956dafdf0a88c36e79148a7d5000000000000000000000000000000000000000000000000000000000000000000000000000) (i-0) else
  (PackedSmallRibbonCues1.atIndex 1024 32 15 5 22 16 0 0x335100000000000cd120000000000313880000000000ccb00411b4e415212402bc8e25e04946c0000000000310f0190ad9fea0841c000000000032fa8115ed2c6888bc8092377e48324e900000000000cb7206af7691afa0d480000000000c322059b74f8d9a2c003f8f66fbcc9ada000000000032aa01261d7dd7892840000000000329480000000000c2220000000000307c80000000000c9c00000000000326380000000000c15e0000000000304b80000000000c0fe0000000000303380000000000c09e0000000000301b81577d61d30884c0000000000300700a5bcfa9ee70000 0xfb3fe09c8684518cf42b14b31745f28d14cd0c32a3f14f418000000019136c0cda6c06c67003949301e9c40108ade093faa052bc102d3d1c1903da0dec2907d59b04678202820fc199f89166a7e16ebd3dfd3036000000031ab581959d40d45520710fb03c5358209a9412226a0a162e0582a6831708c1b919a0f881309e2e6866e42c5e12286504ba940c1300000000c6ad606596803501901c43ec0f14d60826a504861a8286520161c9c0c5c2306e46683e204c2780f419b90b17848a195819650304c00000005c1e6060c10066a8706e9cc07569608159f09121509d57e0acc030bff970d75bc0f29e011e4c919750f270bb245bf9282f606fa75e400000005b26905f67906427706c04c073c3407e1dc08e11e09adc50ab2ec0bb6a20d59cd0f158111070309db4505abda032ebf22ae1392871d728bfc2a8594b000000002d934817d9e40c897606c2c6039e1a01f996811b3ee09adc505597602f02f01ab39a0f158108838184eda282d5ed01975f915709c944c90145fe1542ca5800000001565640b495005fed49983dc03669d584348f13ab62f01231719ce10d10b5d05b004cf0d960f5c1858208811a60ed80eb71526190700000735167324063b3f3b5d51dc74779bfb997cfc1d3c701e5e5f6ac6d294b21c4be896d634af9e2a203a54de80919bc826fd59a10675a3a1e6c141502c3409560000010d50a994568c21e40ae2341a0952d46ea2a4c93d8e0ff06316218b171a1c1866a319c03f1b6ef51d65501fb5242269ee25d9aa2a73e5440b5e80c2ccf9b154000000054781058ef605e7a306470c06a4a306587906684c06796d068cf106a00606b59106cb4c06e48806fd3f071adb0736fe075b4b077d34b69fac4c989283b075c7646f561823961ef9169e12cd18060000058916302ccc20ed1486112307cf0ae207350766075c115e2036297444c655e96f5c87e4b69b070683039cf8c18f70c0ca4dd067e0503534041b70ac0e2ca1075a3e83d09501fa5de106a05089af4047eab825cef013dc3b0a7f858595d942f9b8c19689c0daeb9076feec407e9c23a74b13b7a48b19c9465beb05906f858f7c558f4c10000000054781304aa5a15ab47104250a1a38fcf8be6cdf2e8a93e50847e386517010a2bc435826f7131f8ae5c61ec291911c7893f845fc23ff0000010ec219c1b12179d0ae488db06092c7a3efe04b693eb8f9a809282209c04258778f9ae31678a4e61b7187ef619da8711e1dc98d5ea437a984f01fc4000000e12057b8382818d60a21939b552e555f141ff189eb0f1e7209ee1d853fc2c2caeca17cdc60cb44e06d75c83b7f76203f4e11d3a589dbd2458ce4a32df582c837c2c7be2ac7a608000000000000012a99009d11605337602c66f017fd540d043a068c4f03532b81afc380db4a406f9cd03870c81cc7600eab7e077fdce287c983b5e6a08d90df6609593d4be545b04034389e3d0a48985c7d419d359426a0201f1669184612e7016b00000b440ffb1aa731b749765f568833aa90e2750bc48e0c08030c5b810cba320d24a70d98b60e0c850e94ac0f26460fd91d10856a11b1db127e901332241421ab151cce1632181750e018d15e1a5e001c59131e8d92214fcd24abad29272236f57f57a69180661dfa8016000000000000048ed723d198ca51990d4e0947343621f338e5596aca3146d452498b547eb232dcf1bc68372cf293eb48b360e6d02be80c08000003de068a868f05c5e4b87270092ae0890a4793c97117effedaf6532d69cfcd29b9a314142b567df44ee2c5c82d36369692accaac84c2705f4506b9e061740374000000010402b90109d05c7c129143ab50c1fc21073576aceb2ce71fce4b790df0bb07a279c4290ca250e3714cc2a8bc13406cae183fbb4e30a51aa0b9f198c4d279050fa0000000000000094ef804e2e1029422015eca80bcf1e0660b603387e81a27b00d450806bf9a036dfe01b90e40e0e48072a6003a9c481dc0180f187407aac31491c504d099f825bb0ae0c307a0f2804a9817d007b0326544a9a32b9c8b0572edf4c24033448e15a301e8d0163a86d004a48ed9421d59b319aac71f9e09a891724000008548523706514f83441201b10fc0e081e0748cf03c9c481fc2e410989e08b70304a19202723c214bbe20b162e85f8b043392be1be1760f44f388521944a1c6e2998551782680d95c307f769c614a354173e33189a4f20a1f4000000000000010edbc08e33c04b06b04fdb20558b905b9b6053cfd057fa705ca0506120706709e06dfb6077c8b08046c0940600a94630c4cf60e98891183dc28456b1a801d43474c583e51822332ffbf7d00000004378a04703104b38f0503ff0567f205b9b6060da5066aee06e9ef077ff70833b90915770a37720ba8ca0aaf8c0df32f124ad81677e31978a21dd5282074d128456b2e440e36b31543474c583e51822332ffbf7d000000042648045dae049fe804ee8405587805b08b060403064e2c06caaf075e6f080fe308f3b105060602dda60155d0e0e06b30989750677cfc3f3cec27802118d9830ec390c8c526856b5fd373b15a519891c5fd7dc453e80000000000000087bfc046edc0256d2813e8b40aaa1205b08b0302018194d880d9db4076342040b47023d9101425900b7f530557438381acc264a7e19fb490fcf3b09e0084640d163b0e4323149a15ad7f4dcec56946624717f5f71f58ec0000000ca0720d2f371ead7a40000000c97da0d2c771eb555c0000000cccb10e0f711ebe4680000000dd6890e10cc9ed09bc0000000eb1341eb5437c0dfd0000000904750eae3c1ec2997c8aa7000000094eaa0e757d222b887e4d17000000094eaa10253422a6787e4d170000000a1a4b102d8422ce5f7f122c00000006f4e008b0780b7ae6130646292e66822f6900000000000006edd508a9680b79c51316732973258360f700000000000007fab509879e0d7e26150e562a546488841d00000000000007f71109838b0d884b15309d2ac2648a548d00000000000005a2fc05f06805e9c00729ec07245c080c000a27ad0d541315700f2c677e92c30600000000000005a2fc05f06805e9c00729ec07245c080c000a27ad0d541315700f2c677e92c3060000000000000599c705e99f05e2ca072348071d9f0806320a284a0d638415a3df2d15a8959a3d000000000000050fe1055269065e5506fe130893920c4aae1203761c016f3d10caa3a1bf000000000000050fe1055269065e5506fe1308ac5b0c4aae1203761c016f3d10caa3a1bf000000000000050c32054eaa05985b06d5ce06f7d408ace00c5c9d123d471c85b23e8c8ca84966000000049bcc052071062f3006fa5a093ccf0d42d7150634222119460693c0e419000000049bcc052071063cbc070c4c093ccf0d42d7150634222119460693c0e4190000000494ee0519ac063a22070b55093afa0d6594157c2c23296648aff4c9451300000003cd4703f1e0041cd204170704835d04c9a0054d9c0496860489f2048edb0493c8049958049ef404a50d04ab7204b26304b9eb04c1d904ca3504d34904c9c304d20304dac304e45804ee8c06aa1706b8d906c86f06d83e86a5bd001b60cc36b56a1259e902766d9f2de01271874262bff0f9d852e0178006ad00d4800002b7a16b20c8908088566c390226e51a1d50bdcad74509faed39bdcd0d2e0c58840cb0dc0ce0120d36b20d9b7c0df7960e765d0eeb400fa00510483a10ee4611b4ea12aeff13a13715393617052b1871491aed0d29a2c34b4e638e563000000003e7260413260411650445e20485e304d426054d9c05590c0563fe056fa3a4ca132672d37537488b6137c26801b400002ec3441cd4d8c568e0906a6d57a4248c8f25f06ba155c56613585cf21accc444097877eae91f) (i-1024) else
  if i < 3072 then (PackedSmallRibbonCues1.atIndex 1024 16 15 5 23 18 0 0x1deaa65e54000000000003323c0547143a644f90003cbea8d9a27c7107d97e0bb7a4a2f800000000003311800000297431386602e65a3faa67c2402917d68f4d420a048c033ad8e270040000000000197d003e6d9bf7147bd90291d52fd5e41e4843a830b23e24edc00000000001973c0364c98bdae838e02365d059e541bf02eaaacf82722db400000746c3976ac00000000000cb3d01f9acee5073d9701c9a2a9f35a2c7427fb39c5251361400000000000caf101256cb038e3d710097626d9449cb5009063470c90f58a0c6a2b8ed8a92b300000000000614d806fbe53ff69ea300610d36ee6cf4fa05f2ca5f32a826d0000014531a512c800000000003290003ce52997b4e46402e869ade407a2302c3bd24acd410982c716daaad248040000000000193d002930957ab479d901a334db4b23ce5016a0297d14206e800000513099434c00000000000c98d0000000000000c680000000000325d00000000000192b600000000000c94200000000000649480000000000324400000000000191ee00000000000c8de00000000000646280000000000322b002abd2bea24f13a0114598576a6890012ee4e55403841023176b0e44a41c0000005d640970b200000000000c840012804b444640180089326becb9e08408bfb44919900220a42ab7a0d288000 0x86398195f28474e00d7652216b0458cfe0d51f61485c02f9c0870d1911335b2fc88e6e5df50b62a4985226222cf5f5ab640000000000000000000295984159d560c683006ea9a037a5e01bfef80e172d07187583933c01cd6f80ea3e39594e55d4bf9ba81ffc1acc00055799de12dc65a7cf91b0c18aaab0e4ac4ef2777c22ea30913b0a350c000740ac7835ac668d47c38d0b29029b2778bcd06e94bc7fc9d745f3db6d0dd827e00447e00000812115f54515e53f816bca6fca3341412c9540a1db6c5546cc275ccf14833b8ad1b645cf202351db51c73278fbae64cf5fe4c6532bc189950000000000000000000000001e135059238f3774770ee6cde8c73eb4380eed098d228794678d8ffaf267da5ae84d3d0170800032c9dad4a6df3dae7be5471c4ed426a0243198494c67d08d48b8474d7508ab49f8f9d6ceb4ea733b11d530bf200001d881c3b231b32fa4d6774d2356c0454dc4932026150feca0b92000000d6b1195943d95d21b92c38c9097f6392892599ab5b15a36c8b9e4046a3b6a38e64f1f75cc99ebfc98ca65783132a00000000000001296b400000004efeb0299efc14e4480a97fdfd41cda7cfff8aae90f8eab17be0b9b475aefb6e7000038869c727297e94ac6d88b87f1963ec5d2b48044f87410857d7504f000011e732883b596f42ac6aa339a0174644552aff387e479690ea240ad00000015580e99476a4226e4fafc7f7128ce51324750a1e270568b0a2532d513c7bc8aa01845c38123233781bbbdb8fa3978cd81d8c4acd0c00e5a000000000000009035b3f27353d82c750082af30b3f00000b940efa1f1514c81a8e1eb01ebd36673f1a204d201c2f8c4b08573781be291a255311c919fe0b03000011640d11223f2048ed9463f8a5a3af5434fc81d5a54b3489c92ac317518000021121edc9eb52bb85db1e000000033f74152738458800c6b48230404564d50de3c10ef3a8277ac866d7f10827b29756c685fa90a603ca7bc163fc11e21ad6000000000000004833d825c250133df40a1fc205118d828d21814a2760a8ff905625e02c34781669a80b6142d7079842ed26b15d69a000053312c36a9383a3ed7e762dcc993db7526b838ecc3b72dc2ceb8df206187250317e0000078489e543f2091235eca3464e432b1d8a5c2f89e3b118caa7cfe4ea56a13d10a7c2aa2963bd2eecd2835c5cf88f538c000009282ae17816cec48c757106e65f03e671533cb67b1fe08f10d6b0000000000000000000000000008d2850492de0252a181249ae093177c475374dee2c4d755544f843228000087203c803c0ae95eb6c0d2bdb622e51ddc3ad1a748b9ee6a16799d414595ce1a1dc82db01d40000e9946ff17364f67ee33a056124dd80001fd9228458f07e39c544d4f122681678b681121c16159d1d34c64f58d022c414812ae75adf9a098000000d581475cc6f938f9204431ffe4021ea69247af1272ab02af7fb2fb73440792771e302d3ed0d00000000000000000000000008d2850925bc094a868c3edbc95241d9f2806980ca62841300000b6087416913e8ecfd5be3461536906af8f89b1ee90f8da710b51ee223f81ca06d0056e000036345b51b3ca8a2800b6736458139931f0521d60ecb1c1b07ba00001f63248f477d6b20a898000000bce81611b209792f12d3eb6c4fe9e625d57819b8e853a6ffac3ea673566897a8a4543c0f81114c01893832c4fec742b486217bf158d2fc6c77b7f444ecdd324c30aff7f1ee9f87c0000000000000000000106f94089901e0ead946c4e04190e7150faa000023a46bd1c3d16652a9ae9b72f83618f062b0d69ab7a78bb2d777ae1b8a1e5c3e8870685bd00003bd861d0c77a4cb7f3e5710486a2a6f1fd509d20d970000134b0eaf0fc03669406c6966a4c8884ee11d28066208097bff618a6945467fbbb82eb525dfac7000001fb00e23b5e6f621330f8c59084389c46773225ad8314641c8b12b846153383619251e6a649185500ccf8c0c380a8c49717800000000000008006817e5d21e4f3bec24cf229381d7081d117c57d463f84c900001ac431b8be6bd896f5800009762b6a87f56854d51c883975ad1ed101b1bf4feaf605eb9b1d591658f5f43de2c11331a22ef339f2ce0000021294bc1593186558fdeb1cc000000b575172ec24f2e33b9842d31536fe6531e79e6244220572a5687e57d12c92a67acc8ccc201119dcc896b60c5190722c4ae11854ce0d8649479a992461540333e30311d467125c5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013125d2084f7c00000008f91888e67609892e90427be0000000470b7446de764bf0d781dfed0000000259030175c09140ca217ccaea01db9400000006d8f884b20602eb8122819442f995d403b7280000000d94f507b91184a3d4c52eaa227dac42f8cc2c04b7d400000000000000000009b15848e85f686d2d9800b77800000017c32a0edaee10e2e28a086f892f2f486d2d9800b77800000016150a0ce23008f15489b2f344d9b7e49c76443aca5c065fb800000000000005eb19854b2bc35df5620bc5117129892442750de0dd01c1bb000000000000017ac66152caf0d77d5882f1445c4a6249109d43783740706ec00000000000007ac5d054330c340592209fe6171643125b11d102b85049f0f0000000000000138b300c6e9b07913a050669437eaf82bf0292f14e5417dd64000000000000000000025b3f01683bc0d0bb607050a8449e4c2e40a420805c16b5c2178a72a0beeb2000000000000021e13c12b9c00b095a067fff837f98c22405217276a1054590b70628beb6af0aa82b00000000000000e96a408863804e37c02743dc13b69a09e66a6f8aba913041dfa2dd8421458306b80680048800000a905841aae0b9b7beaf1c3eda049293028e7c366095000013030836234baa2df3d5e2f41b1499bd9e83603535041a84120338000075460c38cd9a6a497d033ba9ca77d19c602f300000216d7729798432514050e3e38934c1002baf4ad773015cee9a000000016f700627d81420403ab1e0a28dc1b4328482240be8301fb6947b4a5110595268da45aa050e22f5c8371f86bc240000000000000072dbb03e1278221ae0112354089d5d0454e6822db841189ee08d3fa047215023d5cc121038091c17189d0b370000e8b0d11cba63a4968f8b7bca68f25793474c38fc2c48215418930154000014d7970d21b66ae57fbd1561609620da912801714171010a009d966b754f57573c4a24611058000010ae065d012c033e0c1b1d9b3938609e9661cc1f55702406af93a7227b92fa0228b6bf37130d3481d1000000835933dd8dc39831) (i-2048) else
  entry 26 0x4599041199020473eb8120a9004928f0128f9304b6b3c12aa45045748c11d797048acc012a95604cc174134ac604fb2141461b1054170815c4b7057564416212b05acf6c17059505e8a9417fc4406251d81935a7064192819c442068d4081b011606f15741c3df907479841d8a9407895501f3206080da80214ac4088592422e9cb091327c25a99a09c7e4828dd300a76ff82bd14a0b7b6682fdc070c9179c2dc9140be39bc31eb900d1dc9c36de2f0e91db43dae04107dce4475a351370b4855beb517f38bc708fb2213eec4a18e9c34abc8534b92c969a538000000065f7fc1d3a1a0925b6428ef5a0b141a034a38610cdc7868e5651f50d58901ac7275741884b4c233d00092c01fc906e75000000006543a82659ff0c2f0403d51b11ad89e47f257f23447a89dddcb26121b11d96ea89e0fa000000006543a82659ff0c2f0403d51b11ad89e47f86a923447a89dddcb26121b11d96ea89e0fa0000000056407c1949130831054289ba40b5d9a0498de514d412c5b187e18c12fc5ec7e21f66800c500204767d72276193000000014e9860646e281dc274098a6643a8c5e115c30c4ece8715867086025971a1e6ec7724172ef439d1160668454be400000004f5a8017cdbf06ba81c2032630bd4f34379efc0f70d20456080123d9845984621dcfebc90e90e2edcbb910ab5883f07b00000000447bc4125e6e057121418c62009d65e82e506b0cc3754382835100d848497220129e2605eb58922992f4b3aabb4192429fda3a4000000010611c049e15c15c485063188027597a0b941ac363053100d848497220147eef45382b217cbf088a64bd2ceaaed06490a7f68e900000000000000000000000000000000000000000fbd3a03fe3ec11326404557d8117c5d04696d011d23c04808fc12369f04daba813a32104f84181424dd051be9014c2d405b71c8170ee605d10a8177ccb05ee27017f8a0060f4741885f6063515419289f06d34881b830a06ef0b41bf9c5070f0b41c834b07340301d22ee07985901eb15f07c21281f66d507f3c38204158083abcc21780008858cc22c7b208e4594257817099367c2742960a1831c29d2b50ad8ce02d4a770c13f9032bde90d85cf039eea40d68cd8390533114c41045425512e8d2864385a274289d0453197e48b80000000000000000000000000000ed27303bde3c0f208103d35f01054770422a5810c5480441460114aba0465bf011eb0904ee27413fd9805125b4149d28053e7e41561f205b71c8170ee605d10a8177ccb05ee27017f8a0060f4741885f6063515419289f073653c1d15e80755a381d9b9207799301e363207a33041eeb1a0810c34209e130840558216e4508794fc2268a6089c01423104408f0fb8248ef8095d81c28d5bf0a7354c2aec530b0eba02d08a50bb66b83114f90d337f437b0340f03fbc404b3c0e7de203da930114c4104b78bb14a41746e237d218b538ae2f694114c65f922e00000000000000000000000000003915ec0e59f7039c0780e884403a89a00ebf3a03e45400fc59103ff884103bb0041fbc010c8ab044682412c55604c1dcc13503904e82b013f9fa05175e815516205605c015b494057aa7016241d059853c16a2db05ba43417343705e14901b779d06ec37c1bee01070bf381c762607307bc1d1424075b3341e810e07b68301f3bbd07e998c201b8d082740c2178dd0884f5422c11108e148c2463d309a6bb02794200a2d3a82a085e0ab45582c89a10ba969832ae1c0d55214391aa30f5066c3882340f1756c42d60f12224485337fb172b50c84b3a52b226fcfc971f7b18e50000000000000000000000000000e457b03967dc0e701e03a21100ea26803afce80f1d8703cb80c0f3f4403d48040f65d503dec740f928e03f42ec10156304185fc10b5d7044529c117f1e0554588158170056d25015ea9c058907416614f05a8b6c16e90d05cd0dc17852407023c01c39e9071b7781ca58507384b41d212907597681dafaa07a04381eda0c07ceef41fa6630806e34209d03085e3742213d508b04442385230918f4c269aec09e508028b4ea0a821782af1ed0b2c6202ed6eb0cb6d50358cd40e6a9ec3db4300e208d03c5d5b10b583c48891214cdfec5cad43212ce94ac89bf3f25c7dec6394000000000000000000000cb318033866c0cfec503449cc0d2fbc035186c0d71d3036b0880dc5a203761180e1afd03924f40e7bf303b7bd40ec69103c42ec0f68d203f23c0100e16041b45410af7f04361001103a10452b4011792b046cb9811ff8b048d214128d9604aacb41305d304d3c6813929e04fd664144123052cf181513c80564818162e7705a3adc16f97d05e4a3418bd53064ec9c19c97f06a4a781b433e07335741d90b5079d7e8201b38087e6cc26c3320a277bc26418c0a151882a29680b3d8ec368b000ce2c2c38647611cf29c692e8e2b492bd439a930000000000000000000000000003337800c8eff03299f80cb8f70334c880ce7b7034145c0d222a03516c00d8c9e037d3600de2e1038bdc40e6c4903dbf480fa9940401ad010481f04096f8106e07043a0981139ad046cc1c122d4f048596c1249b404a897412d9fa04cc4a8136d8304ef8fc142d23051c8f414c3aa0544440158e8f058230016623b05b833017747305f0270182fcb0633ef0197296068b99c1ac31406e2d001c766f075c8541e691b07e1a00210aaf08926e823bb80096c0802787aa09b0cc8289def0aa0ea42ce82d0bc919032ab610da2c003add9b102cc684ff63d188b9f87ac6642b492bd439a930000000000000000000000000003337800c8b39032766c0cb58703326b00ce47503408900d1f53034ddb80d8682037c2c40ddd47038ae0c0e690d03af29c0f1e5c03da7f00fde6703e2f38100150041ac9810f0580462270122dae04778c0121f7504a3cdc12d5cf04d3c08139ca804ffc5414834e0537f14153db90577cc0164afc05be6cc17a5c106148f4191c680631804199fad069dfb01b55cc0715c741d7bbd079cb5c1fbdf00842ae422734309072c8257e1609d380c2972130af5a782eafd50a70fd82bee7f0b9b3bc31b6060d4f18039a6dc0fb3dd4451214137234c68c08e1ffad48a5be433cb01edd9c72100000000000000000000000000034eea80cedd30342f540d23090350f840d5e51036eaac0e3e4a03a63f40ed8ab03cf50c0f865803fbd60105b5f03f5714104e8104363401140f004775c8129432048a13412686404ab71813248f04dc11013d099051473814ab2e0550bd01590b4057dddc16a21105d233017ef16061c32c193b57064550419e55806ae1a01baed70731c981d93b607b6be4201441085998c22f6ed0929008259a8109e425c29b3420af33a42e98ea0c75adc3562780b9978431bda90d9297c3ae231102055c471c9213f3d905b625f1ffef48abed063e9cd29e92cc000000000000000000000000000034eea80cf5c50344dac0d2ae40352e4c0d664f037199c0e3e4a03a63f40ed8ab03cf50c0f865803fbd60105b5f03f9284105d4d0439f401150da047b67c12a44904806bc126f2a04ad128132acf04dd8f013d6460515e7814b0ae055226415a4f7058311c16b6f205d76fc18053206326b81953670647d3819ef1f06b05081bb802071d3f41d995a07a32081fd8ac085e2e4230a18092e05c25789609f5c1c29fc970b0910c2ef4940a682142bcdc20ba6de031f93e0d9297c3ae231102055c471c9213f3d905b625f1ffa5f0abed063e9cd29e92cc00000000000000000000000000000000000000000000000000000000000000000000000005cec9019ec9e474f21a1e9b2588e181561b54800000000573e301dfcd709214b029dee1173b2406c8c8b1d3c868605fe935f60919de464000000015485e075f20823d7d70a417c05af8ad1ae3bbc71f94717efdfcd7457a675d99000000004dac7819e16a0c489a844917b1438500712b8634c392195fd0a0000000136b1e06785a830d8680e8a44444917b1554180712b8634c392195fd0a0000000129ada053db6028ec570c9fafc433b43146aba86fb501345719993a00c000000000000000000000000000a57ed437ea0314fe3b46d25a23337b9d8ba657000000010313d052cf78285fb90beb0243b1e1d14fe3b46d25a23337b9d8ba65700000000d8221038dfe80fbee704744981f7258093bcb82d5a370eb5ce452dcc41b0f5a4cc39e862e50080000000000000000000048b1781513e106610b820c0f40b99aa03da13d1a8a46cc805b860c67c400000000000000c9a9d03e96d417bd8407ab11c257ba50c5f1183b04ea103cda86a291b32016e18319f1000000000000003717680f3cf305732c41a8a5808964e03133ce0eb6cfc40dd021a735c4c8aab7617011400000000000000aebdc02e1ad40d6887035fa1c0d9638036bec80dcb8f037a8480e0b4b03d0a240f5a1f03dcce00f8e3203eabcc0fc9e603facfc100f36042aaec10cfd1043e02811240c0455108118925046d66411d3c1047ce1412149c048e11c125d7e04a165812afec04b744c130d4104f72ec140b2a050f1d01471c8052adec14e967054b1c015750805755dc162abe05a21e816ef8505d885c17e215062ce2019429806791bc1a9db0070afbc1cfae4 (i-3072) else
  entry 26 0x15b9fa45d0f8a1d35e6088acd234c3dbd9083b4c10c26c00000007477902532240ac31cc3252020fdb6d04d9ba9000000061c9ef1dab6d49d5ca63048e48f99fd16420ed704309b00000001c6b9908618b42846310e04d084789ee16541b06b32e81c1a63c952f9e2dc6164ecf8f8561e82a99209700000001c6b9908618b42846310e1fc384789ee16541b06b32e81c1a63c952f9e2dc6164ecf8f8561e82a99209700000000000000000000000000109b0e44e391d14054a8611f881fde0c4c5743c472eee62002ca00000001a985207745642630fb0af1430342ebb1027bc84fe09c13a84005c01a119488bc70d84e2018ddc96104a2d9cdc8ebe17b55c1b8e97d21a0000000194a7e06a96581e9bba099deec2b56820ce6afc3cbcc712794bc580d5615b7c946ac8362398224ad644e383b20d4757ef9eb44c4000000000000000000000000000000000ba5708339b2510a9f2439482f101d23451ab39199c598771f722400c7cb94db242c895e00b29d000000016257005fabd418e50806d9d202110890a2a7282e0b3e0d1ed3c40a3671037dfc49b186159d6d85f30841a9dab479358d2373d84ac960a37f9cfd4652ab9e3766000000004bc14c157975060d2e81972ad0798b8023a2070aa291c32b5fb0f0407c3be5f4116c19851ca64168aba064e5ee1cda24886e4662926794d5ff2a4e24ad65fcd00000000012f053055e5d41834ba065cab41e62e008e881c2a8a470cad7ec3c101f0f0d59845b06614729905a2ae819397b873689221b9198a499e5357fca93892b597f340000000000000000000000000000000000000000000000000000000000000000000107ec1042ad4c10f9c5044aad411575e046368011e35b04880c0120a730497f9812c39604c300c1380e604f50041453ee053394c151d720553ee81584fc056f7581621450597ac816a05a05c5604176e9a05ed4ec1801060614b9818d51d064c2b819c81606971d01ac1f206cc6201bddba07178a81dab8c07838f81ea4f507d39502040a1087aa702350a6090c82c257c7a09a71fc2acc2e0ab2f482ae6eb0b299982ea3300bfd28c32b5fe0d3dbb8389f160f20224411c7a11d9f505abe351a9f1c085a6cd2ef12215cd3b80000000102bdd041b5b8108e69042a99010cca9043cb10111c770440dbc11253e044f704116030045bd5811be5e048f25c1297310502538148844053b12414d7b905431541571db056a59415e4410591bb81686c305bbfb417349c05eddb017d80406181cc18b016064d16019e2f8068f7c41aa01d06d33d81b607307076e01c928a075731c1de12707a86181f497008104d420ee5b087f4d422fe5709327a425fd9209d200028cda20b1e6cc2c78df0b1e3ac2c78f90b938942fc46c0c5d98833ded00d902283918b20f307a0411d6511757d04b1312149f0e45bdd6d1a54dc47cf6622779e78dd23c46768cc800000004085c41062c00420f2410a009043089c10e87404449dc10f9c5044479c113475045398c1156b60469c2412288a04a1370132f7204f39a01442b404fd2601432100529df014e913054bb0815ae48057e5c816769d05b0750174ff105eaf641806ea062ce4c19182d0679c601ab55706cb0181c08c006ef2801c4587074de281e368d07b64e41fcc2d08180682199bf08b94d42429fe09610ec26547009f1c8829778f0ad8d282c79b30b1e37c2c78eb0b5b9bc2fcbe80c6f25833e0d20dc83e03a5dfd0f8209c41f3e411eab804e12431588e28607da81b938d081880927779d0cd87254b2cf7649cc0500000000000000000000000000000000000000004480f81136cd04599041199020473eb8120a9004928f0128f9304b6b3c114e340472614121ccf04a949412e83604d36c813edb3052284c1547b00584a20154296056225c16146c0597f3816f5c705d1d6017d79c060a1b81824550635bbc193cd7067eee01a6c7a06c72581bed80070a0501cb1f40769ec81e94ff07e3da42040160831d8422049508ce6b02482f109836ec2616d709ef7e02981eb0ac71d42d22310bd971c3262d90d33afc2f38290c58cd83415600d9daf039d8040f7e99c423b8e11b42d84d2c1415454805f38e61c23ec884fbb12863a70d2af214d2e4b25a694e00000000000000000000000000000000000000004480f81136cd (i-4096)
def cap1_3 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (SparseRibbonCues1.atIndex 1024 0 0 315468521 0 30 10 0xffffffffff7fffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffe7fffffffffffffffffffdfc003f8007f000fe001fc001fc001fc001fc001fc000ff8001ff0003fe0007fc000ff8001ff0003fffffffffffc0001fffffffffffe0000ffffffffffff00007fffffffffff8000 0xaca738cdf46d5774dd1c410ed350be23c600c000 0x12be238649ddcb99229055e4764430918d7751441e760d0b62b9341ab6461017dca53ef625e8f71356d3c42fa94ea7666839384314dd83bc8468fe10116cc731448246450d65c0442c2a5ad069fc144190e91d02f9ee63fbcdd48fbfa6753dd080b0f398fcf3b266728e753fee38cdf040de4b4b135fe5278d3945fc3260051cc0333142f5ab068b4953fa24be3320743ba7417f78f32246dcbb84aa923215bd2008082ff61ebd2d4d74d5daf5b28c1a26ba5ef59ab98de96a3edfb1a5cf90b68ab82c99f7e1446708c60d987b8a86538b00191371e663467125890636f613237b9800e2a35ee4b4e176787665c4574b96b906c7596077d56343505581eb6f95dc008456a3837957aa23a5524df4d50e77005373560d4ad77a151b827a943eb9c2500aeb8d3c5fd674e0a56c933f79834bf3b5712b353ce49ad555121bc219472cf515178691043d738c90a68c534164fac0ff8bbb63e9d332cf49f6c63b9932d4e816ccd38669c3cdaac70e34ec3a04cc475ff3117fca0bc9fdef2d4c983cad11fe2298fa6589f1a70a271c73849648425245714788bf5be921acf45c823844a1f4a781c7774c191c84f5446d3ac6519e56004627dd781746f3205865f7311b3ed503987dea0c315486929b40da06c977e8740f739d43a2626077b2792c86eea3378cf7b06e1416bb9a23dad74577eb416339ac8fcdfeb03f544ab924532aca0c61aaa30dbaa82be68a95548e698b5fe6a823506e9ebf92fa73699d29aaeceea33f519a94a314aa4ac6532904c57fa37379a9a1caba566c89e219316ea662eeadd187bf53e60cf17e97effd435e9e19bd75d08425c3ccad96c0622959d3025d61f9c77574338ad5770cb2545c637d4b763b592b6cef248f7e1391b3d7b6449c0839084bf82480b247919022ea44097929074187224eec4f88bfd26e20ed9308791a24e208833e87b3c8b21c7b97149d80ced2a94cbe4a49c365f5858ae7c4cfc51f065ca07a7f98a90308fed3efb2694ef01f5d3924619d9e95275649524f0beb51472c0468b09fdbec10757667013dfc06028819040000000a067449e7a96f7c9c48276a5a4e81a90ab65fe2ecc78c8723c68e06af93080e8e0fdfeac1577e76a411f4edab97bc6be25e93857e78d28e09dcbecb0759ca0f5d14c11173136a55c751efd707f3149bc51f4d6e587905b375f006b5d6e2da65bae767fa9ee1980d5fb643121258875af160094d3d7bb4a9a5dca2cb17246cfd5b7add1568c84f458ed658d5eb46615652da2153ca430537a83b147e92345044fb2d3b7a5ee4d3ff6812dff96649c59f451f387a345d9c3410ee443441aeeb78fe4a01d3d5f4e08fdb9d4e503e982d3acaf674ce9adb933949f34b44efb12556fb246ffc3651fe43e047db02e11787d48450405710cabd3841ce2bfcfee58943e397534ed590fd39082090d9b9ea133a35080c2720b62d55120ca6dba480757667013dfc06028819040000000a120539e7a6a86b9d01808a5d5dfab915f880e103ca8e87d5898a09515ad818eaeda01566de7f114d45f7385ca7c69409deba419c797095bddf40fcb7613c0f5d37754073ac4389c999c1c7102b3cdbe5bf246ed42019b5679a96bd43959a8a9f45686ad8a59865fb26429da45889b2bc5fd8c7097bc1a6e5dab0151723399c5b6ef5bd681d44f58ac65c15d460ef56036611528e038534f1729465d5b54ff1375939cacb94cd4dd092c26272493ce1551d30ebd454067910e24b1a4194a16cfdf0da53d19064ceb0df6f383f9530d6254a632ada224bd612bb2c3ad548a4728a92631a5cc8af2aa91f4ea5cc7179dbe1af2c6b063c09ed1716fc0c555a679138bc58c4ac89c31120e0cc3d17f250df0668c30931040ad876fc27e657c08963a981d980ab06351fbc0000000a3da35227de7f14a0ba0df6703fe9e96ddbc36450ad0d840f2a3a1eeb3678239cc42055830a80341101fbc935e7da6ac9df13d93b7ac65461e5150e9779c5ec5d7dd7a974c0d305ce2b9fe7249cdcdc3873d86f7ac691bae14576d3e5041aee375969fe2c19a0fb92d66197ec990a76916226caf17f631c25eec5f4976ac0545c8ce6716dbbd6f5a07513d62b1970575183bd580d98454a380e14d3c5f8519756d53fc4dd64e72b2e533537424b05f84124f3855474c3af515019e443676de905a04733f5d79ccf3d14fb3aa299f4e07d3e13566aae4ca2f1fd2f584aecb0eb552291ca2a498c69f622bcaaa47d3a9731c5e76f86bc165f18f027d05c5bf0315544edc4e2f15b136ead7843fe2fa0f45fc9437b923d0c24c4102b61dbf09f995f02281534075daf0019f3619053011e30a6e2f8bd786d4adfc1508b1bfe74aab516309ff859e64e7324dc29b8be2f5e1b52b7f05422c6ff9d2aad458c27fe1679939cc937076d112bca353c2dbd7b59b1bfe74aab516309ff859e64e7324dc1db43faf28d4a4b6efcbdac255eaaa9a49e8e7958a8f91e9122b0c71a50bdd19176e0b0abfb1ca99ceab18d8f9ef356664b4a60cc31c6942f74645db82c2afec72a673aac6363e7bcd59992d298330c71a50bdd19176e0b0abfb1ca99ceab18d8f9ef356664b4a60cc31c6942f74645db82c2afec72a673aac6363e7bcd59992d298330c71a50bdd19176e0b0abfb1ca99ceab18d8f9ef356664b4a60cc9eada6f17a2e64c172dddef1bc517b70e9772c4946bfaaa9e83a7bcd59992d2983327ab69bc5e8b99305cb777bc6f145edc3a5dcb1251afeaaa7a0e9ef356664b4a60cc9eada6f17a2e64c172dddef1bc517b70e9772c4946bfaaa9e83a7bcd59992d2983327ab69bc5e8b99305cb777bc6f145edc3a5dcb1251afeaaa7a0e9ef356664b4a60cc9eada6f17a2e64c172dddef1bc517b70e9772c4946bfaaa9e83a7bcd59992d2983327ab69bc5e8b99305cb777bc6f145edc3a5dcb1251afeaaa7a0e9ef356664b4a60cf3a7ee4fbd8aa98eaa7504395b2e9cdfae07df65c60b3cc49db8f183c7fdf4d13c57c81856deeb954a3a7bcd80ecbce123afcd6ffeb1482e39708845e8e519c7a130501e7a959df9bceb79e16c213f924605fe3e373138c603a4e242a8237d7c4ddde28a9378630734e09135db61f9546d7d03eff6de5203db1044976a1e33fd9f8d6bf6547b7bd3e15d935f4436cd73b26ab5a1edcdd5cf2147543b8add1ba0ad74443513d05bd1f73df13facea47b03379a355f20447afb67df8fe8bc4b9f8e010cadd97e9af5cf3a76c9acae5b0d45d38bc8b7302d461abaacf0f20aab2ee8da8c464da9abb45ba4637a1a89b9157a0d352fe7cd86d59d5ffc6a6dc367b9a2ca8c2609d370961d9c6a4fdc8a891ad117a3ca9d9f8c98374227196eb86dd5046144bafa838ea67a07f85a1803f2269fa971797cc8598debf223678f0e269dc30ccc750d903dcade61a7099d679b8e62186be45ca5a55c8ec66d489bd8fed2266120246177eb6bff304b0ffba8c14de9d397bf91ef6d2de9d9e1360be0b7ca9de4bb10d42bebd6ef45ed7a6113adbc0656ae39178a98def669d6f7d2a52991de8cf18b6a19ae8ea7fb6a829e1376827077d349ad8087a63cf0a996ce962252489b8923e3c1e3ee5ff88d1889aa28c6e128729ee4a168792b83f2e0d20946bac80bf6801fbf5cde7d397199ed2ae29794db935dd24a097540b769cc13d2b70c2a5c9b9bc5656c142785a650cab66d981059021f7061290b2d7828389f2e06b03ba01979e9a61c57916673ade6eadab6039fa6ca72d6471030b8dbd3e632ad70c094ad8adafeada9093a96a47d29ce2275a5011ece8c73757a175c99a7f369cd9def6a166fe9e429ab4bf8a632d66296a68a3e51bf5079211c1b63de403d8cede7ae2865a518724e8fa156502b83d368e2085d2b7808d97d1fb2590d7d0bbff9ecc81077925cdcddc9809575199ea5cb79402709800cdb9257e16bed9429a5b89b966b3d4698f777b460fc64497778a14) (i-0) else
  entry 31 0x2d90e690549b570caafe6d2158cace52b41498e55faca08a4525dd93c990a30000000099b692e1216624f236d6315458d220287e45ffd08bfbed9fca95573d2e89087722d6e8e712d5d1c0603f233d4f1466336d7f8bee70ea184167cc2d3e15b6533065c49b92002800000004edb11cc959014611e6805022f62c38446cfdce852c25a9000fdd49ef0a3e43c35999a73a44c30e030b5c99d51e672fb04aaa605ef2d4b2c4fac154d1f5328f80ebc000000013b6c4732539fda447a7c4888bd8b0e111b3f73a14b096a40174bdc7bab9860efe35149ce9130c380c2d726752056cbee25f71817bcb52cb13eb0551644cca3e41f5000000004e8cab949a2c19612d42e3ea49a69cc47bd93008a8ffb51095294ca04811f93e7cdff4788eaf48e32b0e99ab8b301353ba9ac6361dec4c26e13b9686d8832a7f33bc5232c8880000000277811f44d8a031298a2cee92805b57a412dcde46027eec85e3a6cd03553281f4a23783cd8509e743d0e74d49741719547a6e302cbc105c460704c53bac5970bbf662c4ef9fc554c2134a81208d800000004ef023e89b14062530c9b42a4f96a184825b9bc8bd9d0590c37ecf206aa6503e9446f079786534e87a1ce9a92e83632a8f4dc60572e50b88c0e098a7758b2e168136587c8728aa9c4fb9501c16200000000a8b787d54a7ff35285154a44e5151da981e8b5d38ef12ea6ed08c54d8031609a89309d33658e0a640378b4c2daf8c976df5d12d0a211a57a29974a59eb4e9368a2fd2528acfa44e9de8480ad2ac8fb3cd2d1e08150a38fbe66469222f28c4dbc35189edeea2cf928d450b501a8928c8a10faea77a1d8a5ec4325fb26850d7a7507755faa0cbc460415258409e01a48d2badfc5a3bd008143d2ed2682527078fb065899e53642c3c1646c27719344cebc64fb9d34aa8d39db8df8725d2404e2b6c751bf761573748792e7a890bccf2d2b649e03e8803ba2b15075ef7314e92e1b99cca18d138ddcd5a70affa68de66b091b82750b3670401c6b5c3098d13cb0019f9118e37c915306f3aa22cdc8d48a1b60703f363285786b2b72d0d3b2a801a230e9f3384fef4652574bcbedecbf967b77b42b51c53a00000001539b0ed2994e96651381c269e9e37ed3462cf027882fea4ebac2fe9cdd3319385b4b626e10d864d60c89c99fdfdb531e94e6260fe3bc4b98d99696606bbd2a3065f250e9bbe49703de891b7673921a4fb2a3ff4ce647881ad68e472cb91a8e930a36460ed463262748b65183114935be2243cb424452aaa2877e5a350c603ba212a446241ffde2a833def8158c13cda7cab5924a3705d88d45e3910da126ba051c32a3dbb327077da969ced84bf09d5002ac3a1521307326a680e43160f1c209f1a37c0db126e0a2998f2469329e3757623bca38de76b5a470ea6897f9cebcb8e3916174070aa3ae8de9a5171b86a2a3363510d06b26cd24d330c031a14257c337c4c9c6583e924c9d700598f8dd9531581c12615bffa8c0ff11597c955552f1ce92a5d183748b7cf288962a6ed42b41f378556ce57800000002a7361da5329d2cca270384d3cf9d66268626a64f150eb29d7cc039399170426fd17054db9f6fc9ab4dd4933a7687a63c1cd04c0e1c8497328b392c8506da53dd36249fae20292e4c58d2326deaa4349f6547fe99cc8f0ccfd91c8e5972351d26146cc30d08ca591fd16eadba2298129d4494b68a8899a2610ec60f22188b421423ad6fa83de047d0681a6a2b6133784ef7b1a2954623551983a1ba19d3c9240a386547b7664e0efb52d39db097e13aa00558742a4260e64d4d01c862c1e38413e346f7f1030dc145379e48d2653c6eaec477919ab0ed6ec7f1d4c60dd39d7972c722c2e80e14f1bd1bd2a104370d45866c678e88d6488371a6577853414808e66f89938cb07d22993ae00b31f08b8062ade08cc2b35f7181fe22f2f92aaaa5e39d254ba2c00f96f9e5112c54dda85683e6f0aad999a8000000000000000bab8379d6db8f25ac9bdf3e56e159dca81ea09d4575d15a89e9ded50a4301ea09a20d93f15349278b0e344ee278749c67c611366938f2672d23c4cc564f498c208512f44ca725a7ca504ac61ba495658f95283dceea4c342b75ef3e482b2811c01534b13ba8107fdd4baba0208ebd419917d499aa1f1e25a4256ac108394e27904c6cf1204e1711401a324a7f76c0e8fc924879f3fe9213debb4807aafc2e0f2b595a1dfe6cf13b5a3cae752860a4e7dd2d01c8e3eb33ff87a387ed92f0cfb313c81f021f273d3cd5e278e5e678ef0e7ce9d7b59dc3a2c96f672781370e1b409e9b8667fd3cb481e079654578f0d73ad9de8d4f13b55868c75e6881ce94d4ab9cdd224a3902b98070b41ea4de3dde09b5cd8de35bd8d8667581418c3f87cd97b8083a2daeeadc0000000000000002f3b4ec45c88e3d2b4a1278d5fd702d2a80b2c3521c351ca3b32d61450de4e286b750a502f01d69f3fb8f93e4c36ea77985d34e5449ee9b53960d34ba5a9265bb9b44c35583e976674512cce86aa5bcc7034ae6954e94b6c079271938f248adc4759e9d708a89bfcf53cc9ed5a527c1f547980e528acc20050e0329a20d65a6c41229af28117938cff4f500a007cb123f8d14dc7db92ac4f900f861ebdca013cf7718a78859a30edd69901d5fdede39e8ece6726f0f4cff2661b9f8ad97e3e5f0a2e7b14d440f2e45c41de4b3ca3afa03bc745b6398e54a55b1c2aace13775e4306d1b1888d5a2b931a5a9f4233ddc0e86602e98cca3dc8b18ea52fa313b03ea60f9c9f8c03aa5c17adfab02ebb9a805c7ccb50b6990b316989eb72c3276ee576ecde4ad059059564cfab0000000000000001768a3792ddd202159aee090aee5d54d5339ddc29120f0951d7a50aa286f271435ba85281780eb4f9fdc949f6425553c48eb2273241604dac4cc29a5d2d4932ddcda261aac1f4bb33a28966743552d7bee8a56e515c4a3f59c293592a6124343612cd66bc85428fde49e325a092aa569d23cc072945661002870194d106b2d3620908776408a415e7fa7a8050035d411fafec1f3ebc4ad67c40ac6cf5df85d9e5fca553c21e75a76a08570ead4c4c1ce7d701393669467f9330b8fc56cc41f2ec77b3d8a6a2079720afcef259d39d7d01de3a2144aa72a271dce1557749bbab207368c409e6aced334d2d4fa119eee07433003eb0651ee458c75297d189cec57307ce4fc601d52c8bd6fd58175dcd402e3e659a5b4c8598b4c4f5b96193b772bb767005682c7e0ab267db8000000000000000cdee647193b59943160ba1260642f10bb8fe6596d22a27b3f6273a66de5606cb8d3c45937d53831d39e9d6ad7de80ce89dad193bd61e301821d15ccbedb6b20a9e255508176a8e122d539da95ca96e339d8d2fc4e91964051b30a555ae5c9af7400000000332371e363f6020cc31684b17b69c58ade0b32a599783daaf02898d562e1fdb4bf0ace5ac36b609cbf6f891da4c8ca1aad55c3f22db5487dd263cf20de14208ec2dc3edcfc2a7b0bc9bceeeac759d7d692a39006da46f9e6e30d9f68579a8af656338c084663b5e8acbffb1d6000000006719f9b0c98efe21895f1e4afca483e5c3af0f8b39e9c1d5ed4da8ab18ac7d537f41c0bb332bf54227c0123c8a4884399e11c7e747ca90d23d1a9dcd6166353fb2ee63510b20befb55517202f172da50f88596242e8b0c0dc815c31eee2b14f04e55b86c74a9d604295394065000000000000000197fda73320d326f61ceee56be598e71716cbcbace7a70757b536a2abf46d5db385280ae968b77501f8c1c8f3fe67d0dbc8fc1f8d76934348f4b677358598d47eae398c5ae8e2fbed4865c80bc5cb60ff42965890ba2c303720570a6a84ac53c13956e112c2a75810454a600a40000000173b53b128673878451ba55800000001740d9f7286dd37c452785f40000000182f911229a29dce4848869c000000017c44e9629a504a4484eaa900000000185ac6322ad11a0c4b99422400000001b61483d30b5de90559b8ac8973222f8000000038f3c26c66653eb0af7d2b3136b150a00000000707eb898c69061c95f617bd2786428400000000dc325d018ca1a1a2bdba84a4ef883b0000000020ba6f5a3bbc4dec6eb29784c7f2c43166844e8286d0c7600000000000000020c6669e3bd1ab6a6e98f490c79875b965dd632292a09dc0000000000000001fa782ff3c07d76c6eaa3d64cbda0de96faa80b29ed9ee60000000000000001fa8fb443c00c1e26e602feccb3a86c9728fa792ac72a4e00000000000000026e6c00b4bfc424a992aa389172e2e5a35ae1794373ae327d327ef8e91fbb29a5a5b612f4efda2566e9cdc0000000000000004d7122ec9719a081305dced229aa01c45f55aa284cdeb5cf4002929ca303e234b4b6c25e9dfb44acdd39b80000000000000009b6843992ee1f38262616114554d7c68c1aeb1509ef5871e6aae1e3910ffe6688ed264be92b39961803f000000000000000015712d56a9f1c8d54d7349bc94e251711376d8f9ed8ec6b3858f8fc67cc5a30bc117aa960b208600000000000000015582775a9b10a994cbc5c46933948710bfa64f1df6c9093858f8fc67cc5a30bc117aa960b2086000000000000000155f4f7c29bdafba5179197a938a554d26c8d0fa17a86203b9d423c6e3b4680cdd93fa17c1bf602d2d84cc00000001777d6b4acae69ea519cdc449c68d38d17224949f4de2ae380c4d0266bbd5ecbc56d22961a429900000000bae54b51633dcc6a848945f4ca5b80687d6f788fa6f1571c062681335deaf65e2b6914b0d214c800000005db84438b21200f942546bd264e90b643cfb97077147ec4d9049aa99568bfe2f795d005abf6bf8000000035dba83469e08d3ccf8a74e1a19871231ddbe71610bc6ccb92d5e8db4e66bc3700073c6de35fc6db8c4985b6874b036bfae036d58739cda5e7331b42c23ab66b6ede6ca02530d8cf36d1b0a9515b667c5596c9d9040d8d45d05b0bddc8b5f7e62453825534a63c4cc94b7bebf293aa16952219358a3b1601945b7c9ca88648e950bde94ca0a6b7f93fa273fa7c015464f16b6749d72f10938e3091a6e132354d40530699882eb13113963a5da56be4b291bf295422f2d26c9eee2495373248a85da8902cf0211dffb43a375f9e3463df6728b52d5d113f53dca215805b4b2402b0950ad06527523d924881d8148ae2360900b0ef11f742ab23a8bf5646b073fc8c6afff915e08c42273e16c43e4412e863a246909de85320dbc62f40c8e47680311410fabc2fd9eae91e13cda1e8877260258db1582a992ea8502f7fd67200000001a8252abb3ec703c6833827ecb8638fd8c17e102ffc9cc15bc3e10ab6c24ac56c6404b2d54a3d25a482e1cb3cd2fcd660916fac8da1f558aa8e6eb06eeb055f082022b9ef1ea56c00402ac70a915568bf8d2a84b4d754722d6aa78c63394c6cb15a9250cdb51e914f2a33dd63945347b22874a5b05094a9c4a058e82d3ef472427aa6c294f0010fa9d1f9ee13879966a6c8437d4d2183c69952a3a13094662a5d0e3ab (i-1024) else
  if i < 3072 then entry 31 0x2ae04fc64fc9a5a89ec3e3113b5e39726ab20fc4cd1fb2c96d4b9112b433222799ae9e4f4f96189e57f5693a7efed260873364c3deb4c97a1c18922633862310ca7444c40b940000000000000000000000084095be102ff5ba98495f3c2dd3409e5b9ffb58b76fcc516e9a0b92dd7e9a45bb42624b75f61496c3970c2d9309e05b1705b0b64c27b96c282642d861a685b07dff4b5f5de69672c9c82cf2754259d3a79cb3b6c2a9676494a2cf528b059b65498b348701166c3f212ccab4ec59760c24b327d019662e08b2cbe3b0e59673e6cb2d6f71960758402c171c325859d96cb0b412f9614ad822c3070d85865142cb0bd2ad160deae52c192a24583ac28cb060759960b4de12c07eec857023c14ae1745e95c430b82b75d85855d9b2acabfeca8958e9eea29c679c64fd19de89e76c82935e630f2679a9624b65970495ba50613e4e5a727d89d704f86e9b49dd8b311319dd34264b76bc4c1ddbdc91f1f1511a72b3a22aa600e0000000000000000000000041f4c42c815702c0c24af9e16d440182db6afc25b625048b6e7b8c96d770c82dbb11245b76a890b5d6c3996c15a6e2d7c47145ae52248b5dc7f896bc83d12d78a94a5ae6c4a8b2f24629664b03f2cd21fb4598ab8b4b351a8a166682492ca7ea3a5940e460b29fb5d164e81522cae4bce5942f118b235965164cf9d62ca2abd8592d485cafec1c09601060c2c083a3257f0d15cb013fcb960e2af72c0e3d4e58157334af9888c1602c0392bff389c57df0920afc9cd495f50db02b811e0a570ba2f4ae1d63215baec2c2aecd95655ff6544ac74f7514e33ce327e8cfdc4f3b64149af3187933cd4ac25b2cb824add28309f272d393ebd59927c2831c4eec598898cee9a1325bb5e260eee0e48fab4608d3959d1155996c000000000000000123d7ea98000000040d1b726742a85a0e6906cc1c0d0569366432326c2910a4d666c941aa5813b34f0855e69558ddcd149cf919ff933033ba277e66a9c5a8cc0c85199c710b933052384659732f4c929f1998e857a0318ecd6e62e0e204c494b7018746b1030aeaf0660fa88bcc1090dc980530ce2fabe5a85efddbc4bf0171097bfd8c82f3e60a65e23afb8bab1ce497306ae72e465f985c025218b6fed2296c27cc62d1f736c5a1ddf70b2e5791163b69b42c328a2255b1cf88a96db5e14e5899c2974899e51de2ee0a0a197793e7ac5a272b935e4d870d6898df88d1516893229cf2b7452b5bf74a36337714393e1f27f7e49c4ec0d3dc973b508924808a62254afc4000000000000000250ccbde488fcff68a4c3b1cf5985821e9d2a1d3c652c4a76aff73ce5e387a1b6f4fcf3688a6d26bf13024d6fa9e01aa760c83503a298695aa378d0bf92e19f5a80934b5286e68a07734cf6ed4a99b31ca03317cfe464fcf338cb61ca51946716f324e73266406aa7cc7958e698d7a606314a318a623dd714c3721dc98503b92305b90dc600a5250bf5abf797bdf6c02f40084e5dd992ecb8a917716f22f9b2dbf0e8c5ab0c16cb5de8e9968e49872cdc7b04593a519cb7e03da9514a37129a6a83c531ff6c8a31ed30941ed56527bb5aa84df5ff209aaf47b13005f4a2a330de653a71814a5774e3946e551d28718cf04ff28d7c9d9bf5092f07d7c24b324f44824f08c0000000000000004a0b70fe90f26ae913bb4ce1eb30b043d3cc90c78c91c54ec477599c3586cc36bab4426c81c49cd8069181ada543e35584bde6a03c450d2db1d29a273c6433f7156a68fe616cd04781719e7830c334cf48a659b191cc9ce65e1924407631fa044e639772bcc5f5cfa98acba6f3108fede6175fb44c1a8a6998250670307583f460a15f9cbfecd4797ed15982f71807e5e239e68bb8c510971522ee2de348165b7e1ebcb56183116b27a322d18fdb859ce4c14b22e6b816fc07b52a2946e2534d5078a63fed91463da61283daaca4f76b5509be84a81355e8f62600be94546621e4a74e30294aee9c728dcaa4050e319e09fe51af93b37ea125e0faf8496649e89049e1180000000000000000000000000000002179338a3ed541e27a633cdcfb7e3129f2667a83dab9c6679ebf30cf05dfe79d6cfd0f3ace0ec6759031fcea8fa791d34978f3a0ff352739e378ce6226071c9ae003389ce50c70b2848cdf0b5191bc70741375ed27e6e43f060e7e92759cfb076339fa27e073cba528e793a951cee79ea39d014e073a9f32ce7163d71ce426ef39ba35d673710434e69347a1cbfebc23958f31872ac3578e49fce59c8f2abc38fdb8a871db5200e3b5d2e1c478e673889bed270c5d4ece11b1c81c16c1983810150e6fc61138df338991bcfdd8f373e0fe66e10a450dbe16371b5f61b03f39f434708b5920de841be1b715d78361b40846aee6580dc3db401b54475436203d966b092200d5620e51a2e38c833ead75e66b9cbb8ca484fb1902148f3130e27260ce4a00b982b0015d826d829e8f436000000000000000000000000000000085e4ce28fb550789e98cf373ef603ca7cc07ee0f6c5e319e83a9763c4043fa7539e760ea796019d46d0ae3a66ec80745465b0e7317451cc53d6f3953fc5671d4df5ce2ce2121c3a0c4b380d2a506f863064ddba8751b7be078368f25e86cd3bc8cd92dca81b013f5d35d3e1066b40e028d52081d9a92678434ea9864693729a0d174f491a0729ae33d3d4546715c038cd24e3e998d5db532b5aa3864ff5948c8a58ad18eda37a317bc310628c3b48c4868fc1858f41a306f35f6604e3048bf434ec97bef7822f070af85d535a84dfc87ed99730b842e039cd45a141cf4b16b2c815e23e202b133cb254f3ea50a79f86494a262ec2e1eba625b5c56b8b499038165b08992c2ccace579d171cace0f821567c7182a52b5cc53a65888a4cdc9a9456ad3f279353944a5296bc901e86a00000000000000000000000132ade59a3171e5a42c8de5e838345ed049eead9fb7949f3ddd3cd8780094c0e9e9d131dc333c43a9b4b7e74a58114e8852dd9cdde0323979debe7281b4a4e3579899c42a3fc3857dd566fd1804cde374dd1b8ee44036b1848e6cc2ae68d73ff1f9b27ebd73622edcc6bae5820d64f54a9ab05a943528bb5a698b37a4d2bcac39a37cba53415be9067c89d8cce9ab8b19a5563a332249a2658a8c78ca000ba9919665131f5e4f06308afa8c4fb8239879d36d30a44b6e60c7f280bfe401197cd99482fc593b05eb67dd0bc252999750b66938a591aa6441a2c8b5ef16f1676aa592c401bc257753ec4ac61d139781228a2e63c00c5c03fcc0b63d5c996989cdb2cbb7308586c3c94aef2c1215a86c972ac52ae854a670aca74f75594aa8c7028e69a1650c2a2e89d20a221333c7cf257ffdd40000000000000002896068a49d6939882b6276905b4f4a9ffa4fbb3f275cc27d1e5034f41c8329d9171083a739ed073f1321ce6b6c789cb6297339228e76719a7c7ce1f060f1c178a7237b8f0d46ed5611cdfa3a369bbca2cb3707d9ec6d37fb40d91ffec9ae3a9bc35612b1e6a167454d3a02801a56be843450967068454e3ccf5b22b19c89f843344036c65f10664caa9ef319593b04327e810e642d4b00c76e2b218b630cd31276b1a626745e8c315bd01828022f300b3f425f7b8094be543b417afa60a2f0e23965d522358de3545c98b4a21e2d579aea59661a60b056cfa15cbb1592af7dc705e048a28b98a9839700ff9a2d8e422c5a604de4b2edcc2161a88be2bbcb04856a1b25cab14aba15291b8329d3dd5652aa31c0a39a6859430a8b4274828884ca99ca095fff720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f70b0d07c7e299000000002b7fda1e46006eac82d913a0f8ff093000000005764cf288c53dd8106b0f081f1f9f0c00000000b3c16f595f82930249b72e440f7b7207c7d05100000000301ab11658fdd330affb81312844c3f21d35bfc405a951400000001828f84e2ee04244596fb88c7c7cb041294427521ef529640994d98000000000000000000000004a62a45c8e05df9108807cd1fddaf1200000000cd56c90986887ec21f180e449ab6c0891913df9172a84c2206e9e600000000d06645f19413f812e78d9f63f2b1dc89c5325b1237875a22fc0652443ac084000000000000000362ce028576b31b8a35b3c714e3e387273750b0497c826c8a951b090b1e3630000000000000000d42586d951f488227d3378053a728d89ff42d7931e9a9024c6859847d5525c0000000000000002e24852e546123e8a1d190214f1f5ad2808bfcc4c8eb50493495e811fbd9e30000000000000000e8e92049b29498434db674a60050df0ae6b42394e445b92563095c45cd56bc0000000000000000000000072fe9278d958b9499c5098a331f3bde63f4a498b065516947f968629f2a4f64eda10788cf74ea800000000000000077f031e4e64472f1b62e4b0337e285a6643dfccc737be895f938f428daf35e53c09f189d92ee412e928fe000000000000000108d523a9f3aed543a10ed3a74039488e83dcc39cf683c439ea57e873c845e8e7726ce9ce1a15f39c76080735245b4e6aa0191cc2fc0139713cdc72b15f58e5731209c96ae1a391a72b871e2fdb0e108eb59c1910b73820ce6c701f7224e02eeb51c03cfd738027d7e6ff50adcdfca0a39bebe33e37cd12766f7cf964debebbf1bcf3fef3799d1ea6f0a0ff8ddb24029ba1485337451dc46e4b6130dc4989e9b76073436d1e75c6d877e20da4776d1b52f7903677043c6cc5bf6cd926eef9b1606ed3606a7226bd71ec8d7215519ad6a3cf356aabdc6ab3e8acd4104a11a6d87b1348835765c804e98b8de9ab97127e402e1c37565c0ee718b7d6cb096f8ab262dcf2a205b4b0918b5cb77f969811632d6a855e5b420398b74f7ea9700bc7d2e29b6ac5c87df50b943f031722ae6d2e18735c5b6d94dcaa0643415773ed52b434a1c56cccc7cac7cd819395a5a12471e5c4000000000000000215e48e740c01fd07b393d20f5ca5a79eb374e73d583f087a9068a0f48e25f1e86e95c3cf3673c79a9ee0cf2c74f31e4e88a13c6fbff6789cff20f05c5329c6d92f338d34dc0719186d8e2f4b789c574dc738adc6187133d0b0e2062c99c3ba56238781da470aa8598e0fc4659c192f42380fc59c6fee6b70df5d1c81b44974d366df4ee6cdf6c0cd9807189b2f8f90365b91ac6ca6dc30d8ee7271b17fbc2361162986bff6964d822d261af77db735e1515c6b8005fcd6a33d91ac5a62c3578291c6abce570d4f71221a6f952534b70bd6692cd804d21887c1a2e5dd9342741e267e299a4c58d8c998335d0b2dd0d7705b7ed3b8b694c7b16ca640a2d68b8085a64d064b3b5307968f76882d5957885b1e30bcb70354796f5cd6b2e0bdd6a5c392868b85755896f63d35 (i-2048) else
  entry 31 0x2bd850a056568ca4a9d6fc494dc9df728f3e7aa504887889d2d19113eb4c3c2bf8476054b81e70a54e86b13ecc06e265f41b64c302f2891e598291fea62b23aa960e468c3ed48d8557d11a4bd7322fb974645beb57c8a63d27913e283e2243aa2c43ffcef4895142c1104acfc21ed46aa435e24d885d07cd90b54ab021291774426b4ec084a610e1075b3c720bb0a444118f658821b4ce1042907c2050ebd256b35618a1c4e8112be0554241ba21846f228088b7260311379ffc21e2fafe4917035c911aa7411ea077d236c97b6466808d88af3fe49138ce25220da3b24327bbf0847ff301053ca5320318b803e7b8a687c7f4f68f8fc9b21f1fb2283e3daca87b6d4fd8000000023aaa1b846ce5e2c87f09ac90cc94b821f74f48441820b88464a438d6515461a338704331cf38066440b50eb98a531c982aaa383bcc7c6e628f380000000247b0b3444e553e88cd6215114415b81a8e105e3443a6b06b16e1f8d5bab6b1dcf9e0639cc1a14718ed7200000000247b0b3444e553e88cd6215114416081a8e105e34346ed46b16e1f8d5bab6b1dcf9e0639cd797c718ed720000000024f538c24952f3cc8d3ce11110d51aa22949bf03a7bc99c7460cf40e96109b1d9bbce43e3f16f87c7ba428f21668c1dc28a1a3a6a6a100000000131252c7257cd74849266e288b42dc88f900f8f1dd5bed23b68e17877550c28efe7ba91de3dfca3e3f0bb07c33a118f4653081e03a1620000000099c04cf92b2fbec24fce35047e6f1c480e1a6c8f8fb62f1f1f67603e3e73f08181d488fbd82991f1f54ac3e3f00047c7ed8a8f8f90191ed347fc00000000c6a2f5094f7d7982677279c4bf14d6481b6dfd101a8bf0203c10ea3eea85c07c7ff168f8fe54e210b43164031d1207c7e52c0f8ff2071f1fbb643e3f23d000000001a94b8aa2972d89a4cee509c97e29ac9036dbfa203517e0402c40dc7c7ff168f8fe54e1f1fa51841098f84801cc0f8f8fca581f1fe40e3e3f76c87c7e47a000000000000000000000000000000000000000000000006043a13cbb27a0715828ac92b0825625614622cac2cda395859b5f2b0a3116560e4164a7d91f694fcd0d729fba01853f541c8a7e228b94f958b0283da52c5075598ca0db6fd9418f119282cbf18504b96f0a076bb89409d16b280762cc4ff430489abfc919360288926d00c4a4dbf66489bb6632937e2b85270a15204e2ca8689a6fd361359047126c76ee64db966549bc829613820b8a26ff9fa64e1e429c9c6fe0813934672272c22424d6ca82c9b2c109936df1dd26e69c524db908049e36001938378d8261621d44b20d000933c2f6920711f12648f5344b98c2188be20a211f2e19d236bb4b4432dc6b87df9d5a0f8f8f651e27664e00000000000000000000000000000006d134eb0d57e6949a157fec32eb7bbc59c8cc20af6920415643e2729aeba1e51194d90a030c1213ed360b261e0ea04c13d15497f8e6c92f5a97525d5b1ac4b67a7dc9248e03924bb20424948e764914d4c4921f40692414c352479f49848db8f1091ac145922ce191222b686c447e144489433b4912fac4322790e1e4502a1148a4b854915792f7224d8ecc44bbd0048a1609c9153e06122d7d32845f321108d6856191bd2c47239acef84770d3008f4ad5b11815822233345944945a3648cf1ac591b128932320aa30459261f887fd19290d5d0ed2105e1184137bb148d2b435118e98c622263aca43bbfb5c86f1e4b105cd86a202cbf7a3f2dec2c7c7f2770f8fa39300000000000000000000000000000003b7628ba75cc52d0e80e7a99c8c831b38283ff46e571054c4bc86617f85f172eadaeac5ac64eb8b04658e955c42af29558b9a4db6328c9b10ed7135a3a1d269547b24cf53ef8999b87092d18e222595be124b2f90709616bde92c10b06257ba17e4ae34704958b9ce92ad44d3253adf4c45689efc8aea3f9116e34af22ec4e3445f12e6c8c04ea51192215723332a6845c954848c0e60d118e57f4233ed3f446b3cc708e1b89291c0b00423a369384789de8c8f92ee1120159e1239d47b4479473a48fd539c9487cafa2503e3c047bf1cfc8e1c9b59143cc45223f20d64372e278851395b91cc58cb235c16c04547243889ce76d90ca78a42179ebb840d78d6c7f699808f9de2041f1fe7da000000000000000000000000000000076ec5174eb98a5a1d01cf533919063670507fe8dcae20a9a205d0e33c98596669e6b38cb34ce09924041b31bc0ee6624e4eb8bebdfc0171711bc2ca33dc6561cb764a6ce64914bf4a8e25a31c444b2b7c24965f21112c2d7a7258216024af742fc95c2ff792b1739d255a89b04a75be988974196913b2db4228ecb444534ac788af60ab116f000322f940f2460c996c8b92a909181cc2f231cafe8467da7e88d66c6e11c37125238160084746d2708f13bd191f25dc22402b3c2473a8f688f28e7491fa39eb290f95f4491ef2508f3343e11b8abbc227612204456b790862f488909239032398b19646b82d808a8e4911139cedb2194f14842f3d77081af1ad8fed33011f3b06223e3fcfb40000000000000000000000077a4c658e92b3739cb07b8338c824866fd4c18cdd169ff1b08f4fd348c8ed667d4af4ccdd61381918e0eb323a164264654be4c815c291927ad95322df29864140948c7834d418e8378631abc6666310d50cc62b16f98c09bb6315f340262a9ca60c503b14188ffebe3116b64461debc24c41e4fc986d174430d0047c618b6ee8c27178f184d0798306a87ca60bab2d4c0b508397f4201d2febb83c5fc7bc70bee349697905d932f22f87c5e3d63acbbd68f1177925ea2e5947ba5cbdd9e8b96f8c596fac605307de82c5ab0b628b2d672a9779352f2e3888ce5ba6b708b43b98f14bc0d942bcd826455feacb4a5103291388ea7a2338b3da437ab08c0000000000000000000000000000000ebb91441e8a07603c418a2c774065f4eb05dd09d0cad65392ee8d0709decfcdd249181aae1e4832c74aae6667ddb4c5c540c181115be2b71b44856a0bf64ac01bd0956cb9c52b1ebdb65603baccaa820cf153d4d512a3552b853e6f308a8dbcfa9516872729f43c6a53e434d4a6c9f9416074afd2c1c8300582d95fcb0a4f44161ed5112c4561a8585bdc6cb06f310161546dc2c17a00257e7df94b04699c960e157f2bfffba457d1c504af09ac315e5a6b12bb11d345712e6a0ad8a15515a3707f2b20f69055ab6528b6a47841655cf832bdd12045676fec8b149efd15e6e9bf2b5edef855a29e7ca9df0d414dd2f45291809de5129b6b49fa779d1387e7cd259614e64980a6b08e7854b912414a100000000000000000000000000000003aee45107a6e6740f23d6d59dded7873b10f8dc74679ef4e5182079c32643d37b0c0e26b0a10b8cb8257f99ab19ef318812266066a1a4ba0868d165702dd2b9913bc564e21e0aee6bbe95a7e1c92afeccde551f9feca875ab894d14af72a2cc0da53fd3778a6a159b14ca44a5293d822252308860a3b95501450ae0a2871045050c6fa54a035bc993f4edb4279f03064e887ef09c6a20f93650d9527577eee4e34ad4c9b924ea1356aee5267c59324c7531dc98898fb12f4ea8c25c0558459e53ed49d95ffc132bb40225cdd61e4a67727092686ad91f86298271274804d73c360997c04b92ebb9532570702649e9910092193f9920fdc15238ceea044f35c1087c641410b89a7020d391ac405447040000000000000000000000000000000de476a41cf3b40638fa8cd6709137acdd5a0391b4c73f4342fc178623b9fecbcdb33d16fbff912c2159c85673b5c0ab4bccd953ca4952b4e340455bb7174a98cf5b9514fa7f29aab040525a6b1ca72f50f14d8b1562990a808526e226ca44e64b1473abaf288e56a650e45c74a05859b9404da8827e5dbba4f21f3ec9d575cb1387b84826fd1f604d5a249c9caa56d9376c15126b8f8f64ce8b7dc98d11ff1314507825e415ba4b70e9a8cc125df957896c426565cf04c82a0a0968d1ac92863434249b588847ee7bd08d3c23d115bd359265f19fa4ba2f7d8942853f1245973a2407b1d84735e38c8c74ae9114d3fb421efde8e41e4ffc481bc9b68fe59a4000000000000000000000000000000003791da90734ecd6ce2fe6dc1c075235371e9b166cc37340cf95519188ee7fb2f36ccf45beffe44b085672159ced702ad2f33654f29254ace14a015672ec32a56eda65411bba8a67d2ba94859f6d29fcec2a535074b0a622bb51497c32b290c8f4651c1d260a245a8c94361a63280f84104ffe43949f41a9393c6dc772741c9184df4a33c9af7b58135409d72715d0224daa1a4c9a965c69336bae626658c624c4b295c983e38212eb41e8326c677e555a0fe89923917932b0bbe257a3c8e49ca6a0c91c2eec91e783a02720a96a4d8c74189918ae112dc74ac250a14fc49165ce8901ec7611cd78e3231d2ba445335a1c87cafc890793ff1206f26da3f966900000000000000000000000000000000000000000000000000000000000000000000000000000000000000033bcc32c66381108cafd3c01a4522aa3b7a96246fcbe0780000000288cce844e675fb4985c0e212f911511a3814e233610ae868e4c5d0f8fd0cf1e8ded3c3bf62f9400000001476c5fb2781138c4ce3b6c499707b98d3b7b2e19d3c73435161bc87c7ddbc8f5fa52e1e30149800000000acb04029470074d1f1f8e123cb731347c66d8a8f8fa9431ddd585439c3778c000000014fd243728441ffa3de3dee4778589b0f3955811f1f84023e3f90b87c7d5310f8f7aaf0000000055a6bd84a891dd810417e371f1f01183d633d2c7c7d8f58f90146e1f1f5c183e3df5c800000000000000000000000000000008b7f24f109c9f601f1f3bc43e3f282c7c7c4990f3680d5000000005927e844ac6ea7a91b6bfc6209c400040bc9c787d0eea8105926be1f877d763e3eca4000000001ae9e96833319a3a5a4608c0b088d341185e939226b417042b21d1c81b9de00fc2195520f30efe3f9255947c8981d000000000000000000000000addaf3095dd28b62bb9335c564dcc6494dc8c3122e16c120bf83f23e3f9e2c7c7de29000000000000000071cee984b8fc8c6949802db292f3ca84baa943c8deb43e9127c6b5242f333a4517f0ec858c2b1905e25430000000000000000b8f9a5e17599d7e2888ae6e522d4a90a704bb091c1d9f3225710be4883735c8afc9ac90cb448a20f2527e0000000000000002036a45e382935405d9fce90bb2526297666a652ec512ac5d8a238cbb061df975ce0b32cc3c02c59801618b32ac3a966113fe2cc780445994ab3cb2e15011662ac232c1f91985839653cb0528f916150a0f2c29076c5864ed48b05acbb160fab512c15a716583432a0b0b2ce196167a902c29cdb258470b6cb066aa8160eec2f2b6c4e0656c79fa8ada4d9695bcc5a12b84e85657169774ae3466915d287c42b895f4e570e06a0ae2de2d95c3782b2b86493056f1b7b4ad1f14a159effcd2b3eae1a5672de68aacac30156dc923 (i-3072) else
  entry 31 0x1f1f37b83e3f56407a320948edb8b111c1d23d2314ccc0c5f492348000000020044fb83e3f72007c7ee400f8fdc801f1f2d123c5be14400000000f123f7f1d82377a39610fd47087b2f0dd64a3d1a48ee7233ada094000000010246a251f8f0d8a3e403a907c910ed8f8fef1e1dd02fa639cddbcc78bde1b0eae4f941cce3df838ac38a06f5a35f8da9591a000000004091a8947e3c35e0f900ea41f1fd4163e3fbc787740be98e7376f31e2f786c3ab93e507338f7e0e2b0e071bd68d7e36a6b0e400000000000000000000000000000008666cf10fd552eb20a58eb23e599f387c7e1cf8f101b251d1f8e423815c8b4000000010473f99204c14ba3e3f72007c7ee400f8fdc801f1f96443da913747c7ef438f8f76e41f1f18163ddefa007a160e58f0aee441da01f063a500a7c728b3a48e09f34b0000000040d4671c842c56c103d546f1f1fd4163eb793c47c8089d0facf48b1f1f5ed43d221ec47c7f0a40f8fbc1d1ec29c4c3c92a66877289e78ea37b881cb798b6000000000000000000000000000000000000000a541fd292b35388211966c64bb7f8589261e00113b656520d323623fc999247c7ff018f8fa6121f1f6ab23bf67b640000000115ce73520a633024282247484cecdb0ff309aa1f1fb0063e3fa82c85b55228f8fb05a20b5f7583fdcff9c7c8038e8f8ff7391f1f870c3e3f46587c7c3ae0f86d7871e8b498c3c00a0b475b10bd000000002c256f9648b780cc853278a90f7ab0f20b0891040542c5c7ec4a3310d9b0791fdf96c643e02fb082b31998fe6b5381f524f023e4011207c7fc888f8fa2f11f1fa2ea3e3e7cb07a65c678f0283a600000000584adf2c916f01990a64f6321ee87ca4161122080a858b8fd8946621b360f23fbf2c6887552ef905663331fcca9143ea49e047c802240f8ff9111f1f45e23e3f45d47c7cf960f4cb8cf1e05073a00000000000000000000000000000000000000000000000000000000000000000000000000000179aea4b2e8664605abafa08b2acc1596062a352b51f09c546c9c8ca6fe1d894f4a4c02a2091f854552468a9967e49520d6482a6f8152549b57c8a91ac40151380a42a24d4725478a030a8dd6ba150797ef2a17f91854245ec4a7c2a4894f5247d29e82dce53e2a084a7ae81114e2638129bfd194533a6f60a5dcbcf94c0fff4297ef6c452afbda0a57a268146fc7ec28fb27b8520b241ca4095d8146f4e08286b876a50469c88bcc51c81743133c2e1a9886573f62b8b073da816494f992c105c3456fcb388adc5c6c955bcc1b2a689a165358164ca450c131442d3c727c40afa4c4c32e0957119d12259b2e230b3aac43296d3c000000018441c672f7a41625deda548ba24707970307dd2d76646a59bc6058b4e5c14165f17012c6729ec57dae2bcaee59ea9557461e291d205a501c617090e468b91fdeba623e0daf648193a388fff02311e72ffc23c1984a476a08508e0c40e11beeac82349fa2e468ae6188c374899193131a22eecc2445c80a348b0ad81914138a2227f513245d4e734916f0f5924c393f24bc782849bbc9d893c343f12782b4924f2fb3649f86e9093a2793927d918524e4bd6649aef9d0922cbd1923de81f298754e651ff35289ddd53713f3719f2856c75251cec90ca1dbe23942748c2281484aa4f4388009d2b0b3936fbe65265741904b8669649539f51927aa6312466227c47bba4008cc31c4113c9ddf219f0a7e418eab687e873080000000030b43a405f4c9e7cbc85cfa17592aa82e2e6fba5b3af72cb40a84916ae94182d03df3059101ba0b0aea9b960765112afc2ae252b6c674a10ea649330c3c224c4199647ffae5091991271225292c23fc575247c37c1c8f38b2e11c17337236d8cca465194748c73ee6116cdd4922c1233045560c4089829291126808d21f66b1e43495de8864fe8610a819b521b65eca43535e2485773519092ab13211bf25441e38cbc83f11fa9060d768208b979640c74e60aea9805902b7867203e2d6a492098008ee6f7a11cfd94d2422a4f04959d51492fa1321216fb5d23edbe32475f469c8c78556115c5a1322581da0442425048607d1e9088405f20964a76402c19d07e3bccf0f8fbacb1f1fc9de3e3f05c87c7d4588f8f6c2e00000000000000000000000000000000000000000000000b34242b963f74ac2bd850a056568ca4a9d6fc494dc9df728f3e7aa504887889d2d191161659342a8ac67252ffb5e89f966ff139321772610d22248ee22cc8e7ca49119a200c22c89c24472e6cf08df79c411979e54231544d645915f988acc96b1139429d22587fe04522f7dc89123e411173b1521e3f14443a698cc86701ef10ae7f8e2177f48042c17650848c1c49078714620be4c9a416c5bfc83214fc9047736c206422545c0368e8aa1a3fe90353ff5275622d64902b4188f6f77591a1ba6722a7027c43ae1db88598b0e923847b124115ce6472a4cb88d709ac117216dd2259ec6a43f3976886e009c90a18cdb20c988f04097e3b87cf71518f8fe9ed1f1f93643e3f64507c7b5950f6daa0300000000000000000000000000000000000000000000000b34242b963f74ac (i-4096)
def cap1_4 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (SparseRibbonCues1.atIndex 1024 0 0 211958084 0 34 10 0xffffffffff7fffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffe7fffffffffffffffffffdfc003f8007f000fe001fc001fc001fc001fc001fc000ff8001ff0003fe0007fc000ff8001ff0003fffffffffffc0001fffffffffffe0000ffffffffffff00007fffffffffff8000 0xaca738cdf46d5774dd1c410ed350be23c600c000 0x167896ad159068a9a9606e070e573e4e2b958fbeedf54ea0536d4ff1c5af52ff88f7947d8add050e8a27953ecfe48f4e84c1009353be62d4bf5b9f7d2aa97f95424e3abbd0432e1763fc95b470f96bdd2d3d5890ef8f035d2a73b2f378d4e7b00014388e76004dd3e5e3835c3690ecd178abf23280bbb68c340cdf62f2f5ab2cb59a9fff2b62d2a4ca5fbf26226e9aeb0c913b8b8b22350fb7c7d599bbf14b15bb602bacecb904a3609ba222dcecf85626554614963c9c8193c4e09f657378c79105b16dcbe0db4272504ad35c7490b94713dfbeadc2cd0159701eb726dbe2064f06ee63828db8f5efa36d95ab365b374af056c21755a5ad73d8c26a8d781cda6fbcb9568d3fd6099fa23e7866f320bc997a198e5650af981d91dd4d7863f36a3698db5843162ea2e8758944e01d61bf0b92984f54be8608c75b457f8ea52a5f50a95457a30260a5dd4b99397473b3565c6879b816e87576a5ad1efcc96801fc675922bb879611027175754af4b55984aca854e8712ad4fc4b49c52f41e7c94801d66850deba1453ef93d9b4e920fcc5355cd4714bff278852a5fa3d14917e38a51e31c5be45eafa9f910a7fc474263f7ce9022c89313e7057d88f0b6d57839b27d12cdd094a8f34edd386cc9f4cc273003cb978b659da832b0c6888ca181b89f25afd41848c076d1e202a00550754270eb1a5a845f05d6a82280d51e21c416acc0f90166522f22bf84350883da3d822196a38d8559caed2075b9fd07e4071a81e9c12fb5768ccf2a5d0ca1525735ef05e5cb4a97197242f3abdc69fab1870fa99d49c184d87c6fb637c49bbff9c5d6e3af8051b265543d6d0c16c89b202d68e6bef42c7dad55db5a69ba9dc9da8753fef697c14985a336c843681570fd9859c03bb6018b8e297b128e505d47002d9725d0adf5bd5f8b4d6c3b60d85a3ff25cd657943e558864866d5e78222c56bb83331572a1f7854c3cbb214eedad6852a75e5654625c74a5a73c198d67691ab959361ac916224fb0f57d188e8d5fcf1b8f574852fa15a23044b55c676cfd4917cce8517fba93942b8f1634fc7e3fc13d6860494e79f9a913602bdb33413f4b88cedbe2aa32d75a5e1190bcf2c44d8346310ee0093941f574b84aa88aef928dde2c5899eeb43d243efed54ce4ad5c9308831dac7144322a1936fcb0457343e84093d9f254195f0311035443de400ad3f9589178fe5a1e63e03b85de56ea6091965f37e65ba11dec5e5cb87826bb71dd270f8c774147a1b9cd7135a972888fa1dc68dbc4e70d125fe1bf6cabcd6ee07d0d5b75d19cc6ca8a95b9afe1aee16b30b2a99a96ebe93697b53569a23851d0681dae58d9caebd4966275522d94a209a563fa903a58ada18b5617cb050d80c357f15ed25803578c745c95d711579172fd6b175be98f6396c5d35a95a457b295657ab05c5892425cd5e99138956bdef1d95704ffe254c7e0a514e6b459252b8e0879465d2f5f5067e937d3cad19994de20c25931ae85b74b1bd969d27114f5c4842ce34d1200896f3de0ab890f1c781b63ae40a684e895fd5b389f1033cdbd37a3d35162ca6cd299c68d33ae076c4c77ee56f308272428baafc16f2cf9e885cabcf5ba12917e41f49a6978d12446d89b086f4406b1f06235ac7062632318ed91f5c55d2b15a093d9f254195f0311035443de400ad3f9589878a3a61e7d34638654e7b8a0ac46c497ed67bfe9dc4687087899108d5d4349242748490f09cf28c6627301aa071c867eb49713c72105c1466a8b6f4dc75d5b9011eba6d2a81445b19141cb6b961bdf1ab0442f869e4946d5a3e39d2468851abb99e4431fb668b70f3d95f60f03645904e258ba23f6661af510e1816992445f0bbf5bd7929f8155da1ad6f1735c28665bffc67696d0d7c625a687cfed662ac06358b7b30fd5f2db16c56c08291557719e3154d0e1e314e9a677652ab321e5462c7ff650573b66d3c38dffe4dc8cfc5932aa7f9e4b4ef36552789375b4874b5a991b87c77b452f9a2250d9977114179e63e0fd59d55d3d4a57cdcebf3224e38c7427d0d96b4d4633a0b4bb8c2bd13ea2d402ecd4a866805b26fe019988f9bbcdb20cb1bc80785019251b0b0d2005f9731a014f3d2fa84769ba0a0ee9faec430504d34091345c20185e7aa203112736000ad3f958b42cae2e220ab3c388cc3eec21707ee35824de9c75fb1cc0317711a1c21e22794ab74fc0086dd210e15173bcd390dcbb7bb127213d4271c4ba057c703ea6861bd1006946e3610329b45f7ad96c5654f39ae14f2726ab25babda74c27b968e9b18a5a1d45bbd67812d49199ed5f9365768ed4191472ee162e88fd9986bd4438605a649117c2efd6f5e4caee517686b5bc5cd70a1996fff19da5b435f18969a1f3fb598ab018d62decc3f57cb6c5b15b0208bb55dc678c55343878c53a699dd94aacc879518d04289415ced9b4f0e37ff937233f164c9b145bd2cddad0449d20a73d218e4f7946cf872b91476d2a043569cd1d05ab168a3f5675574f5295f373afcc8938e31d05f7365ad3518ce82d2ee30af44fa8b504f0052a19a00b49bf8066623e7c7568832c6f4c1e72b7b506bf3ec0617e5cc68053d15d2911da6e8283ba7ebb10c14134d02458cb79061675b1c0c6a27f40000000022e4d8579888f4464e15213cee81a088059f6a38141773889da5c212d1ab8b93615e6223d119385484f3ba068220167da8e0505dce227697084b46ae2fd75a1e88fc1ebc2171f773f81a088059f6a38141773889da5c212d1ab8bf5d6b0e23f07d5f85cb0059208e05cf97e429ae69e02be8ae715f20556326aa3c5899875e8e199e7d8982d2103b5fb837ff3784379d69c751f8338c9aa8f162661d7a386679f6260b4840ed7ee0dffcde10de75a71d47e0ce326aa3c5899875e8e199e7d8982d2103b5fb837ff3784379d69c751f8338c9aa8f162661d7a386679f6260b4840ed7ee0dffcde10de75a71d47e0ce326aa3c5899875e8e199e7d8982d2103b5fb837ff3784379d69c751f8339068d42ba38b67e338baada76e236ecb7085d010b3209d7049a7ecfd387de10de75a71d47e0ce41a350ae8e2d9f8ce2eab69db88dbb2dc2174042cc8275c1269fb3f4e1f784379d69c751f8339068d42ba38b67e338baada76e236ecb7085d010b3209d7049a7ecfd387de10de75a71d47e0ce41a350ae8e2d9f8ce2eab69db88dbb2dc2174042cc8275c1269fb3f4e1f784379d69c751f8339068d42ba38b67e338baada76e236ecb7085d010b3209d7049a7ecfd387de10de75a71d47e0ce41a350ae8e2d9f8ce2eab69db88dbb2dc2174042cc8275c1269fb3f4e1f784379d69c751f833921a6e3da3fd775928d99111522c08eb4c882ab0e12140636997e5ef004ded16745b75eea1d79cd020861705601b2db8e1a8966eb53c06db7e585246d2d9a4edac4de8876bc1610c5acc3ce146a9af9b09a7e66fc167f6146a5a259445367ecf15059ce4bbdd667be26e994313d006427d8c0992eec5bc63dd222cd83be8c69606a6e0dd854bc50e60d077f1d814c31e75fd1b87a97d1f504f5d29e9d91786ce7cb5d8bd40c973cfd90d5c55b69896ec5a8f95a34a71f566491c8d58ea7005560bdfd7a577259b2d5ae25db291d5497c23efd697b8d668405a2b6459528809fa33a13d4195d7e71eb3b1ed967b36781e9a849d2551ca7709d71e05be7e552e6ea133af5b67aab6a6c7878601ae59f6466ac6dcef1a7c59bce691b547c9a0bd6295678fc9fb99a77f0d965a1882359235d86a63766e3018914fa5d6105b249d7e99986e5e398db5575b109c65cb2114dd6fa68aa25b21fc121693af7315978fa8d9621cfc1a57a37f7f55aca5bc455ac4afe952af0af0538fdc40949abb777515b2e4414083750e4edeb5a913632c4ba4c22e26b52aefcb1492558b61a40eed6eb8de53e4562d59705088898ab3215cc97017ef0ea725ef8696867897fba99d4196d8171165bfa9c023f82b6f0958891b8266c946cdfdac7db025305e6b37b9385a991eb2d698b1b105a271ac09680024ee59c0f23d16607d93e993df95a163d9050e18aa3995c616347841801a8c1b5e9a66791774600e65d1d57881713d41d65b8011f756a94d6db59bd6b6916369db1b57f5ba1355bcde47f55fcf67c553d807fe53cb5123d4aae89e35197cea114170f25b4f2074c25372677e24c4ffb6892bd5325b92469140a40b336a88dce27c9a2d14e164887430e721587e7467ed8fd645ef32ada07883aa7cdd3d44bc47102e5eb5bfef32416ef5d9bd1b7ee533f6ccdc4135afe320026b299390da94f605d697c0e2a5a2344a2167f0548659bc13c1c65fa5dc05939ed52363c70ae3d8a33a229615073b257fc81a315e89dd9a976c8b5365cf88ebc570da68fb5b63b1d516a5a370b59ac21371631925ac57e24fe515b915fbb55e9ab399538b56f553ba4e3d94a6354a25185b0c714129a7084f0ef805136eb8d7e4c3d56e652b8c58a1) (i-0) else
  entry 34 0x2628ec99082fef20e1f2260e6c7502587b1afc834e8608ec1c90d7b9c54c13a5c2e2000000001d7987ff579b9eb191d6fc5bea715bf5d59b1a8665f66ca9b4617db8408a5872faa254ba1fb754d20025b91cfd600644054c5c4fbe389493945fd264b0bfe1411ae7b24e838c3a22a056d3dfb4000000007432eb845dea52203770cfe581c93512466d4d60bfd9ee6743960ba3effd66f2b19f543e14fa537ec37ee47f5eeba9134c667f3a28d5464b125a69719ee0a0b0326c5cb304744dd38000000007432eb845dfc19d867723d0fedc93512466d4d60bfd9ee6743960d47e8d166c23ff6544848ca137ec37ee47f5eeba91352629e3a2f4dbc0b125a69719ee0a0b0324ed021047435928000000007dc4440f9e786b9867569498d9bfa868446b73f51cd93179a995d8b1428161ed2cd353137f9d5352ea84348cdeaa61115e260b3a1fd050cae0c00211cf1e698c456ff05109bed1f9c1500f63b000000001fa0cc63c7aece3051db6f81a571707870db1a0fa2a6659f076d7af616cb598d1f40d4ee4c5a84e7e322c11f670c65450d7ad7cffaa7a1d39ccc31f0d0f358b12bd0483ac6ea42c660f3210f0c1f384a5003fe8df1c000000007e83318f1ebb38c1476de5140dc56facb36c683e8a998f4fd885ee4d419166347d0353b9316a1397137ba47d9c31951435eb123fea9e874e7380b83343cd62c4af4120eb1ba9950103ca217ea07cde7e680ffa8f02000000001fa31d8227a5496039d74cd14170c0b50e5b554d0416fe72c20dbccf8a2f6e8b43df5b6b2a8126cea1e1a9b0626b266b1c335cda94869da6957e1461a0df31ee6740c15cd9781ce5064a13cfc58da1e0ba622807e05863d189b609b94d717e793e585e961ffd1762bf5685d387463570ec1b7f5b04f8749672d0ddd5880c0a015e5b9503564cbf661530f4bf4533655c314a5c298751d2b10a50d3d839945bc60a211f1ef89149f2694a52e1caf6b4cf497705384c558c4d202f969313cf5d44b3f248e529583c63496d70f4d214f0527474405bcd1888d71b44e3535f924f5308a48183de191beec1a145cad36c911c662a5430815f2905c481783fe486534f9b947a13c91295aceb7c306a38f716aa4db9ce242343e2c9c4c96ceebb2d03cf764acfae32f2944c1bac9d6e2fe1254acc43c8cabfd0c20fa1ac847aebc1401c508924466b4c2e910e414e4025ae3b40050620588000000007f717e115edbdbd4676d219dfdc93824216eeecc961c5a2f30770c3c7df5bffe49ec6f2722e4db95f1a226d7685f91b266a2436bbad26edaad3101669a8432cda25161c2676475f29987c214164e3755998e79db2e62b221411874a3bc660b6ff2997edeebd55ec2313197a61b4465d5f2ca39710330115b11d5b0966af540658f03d0155e60884d56074f4a951f9afcc53a5365794b9761ff3f0b6b1b90bdd976246273321d211cc2754a31d72c12f59be384d906df213823a0ca4d340649d30eb57694b4dc686528cb5dbe49320bd4120688d4246f060b6d174032c749f7c15a924b440db47f742d111aecdf31456253a310fe6e40c4252a202502cfd5a63f18e21b0f5bfd9433b6ee83a0e608388b376ef7610d56ebc053312eccd0c283156a2de2ee154ad92ca6928bce045c97c1a2c92348b4d10814d1f111d7c2006069e5d0121760f034037334ce6070f1c5180e482e26000000001fdc5f8457b6f6f519db48677f72383095dbb6a97fb713c8df31c26da4236fef09559bcd2250c6e4c4a415b5b869cb6caa642fdaedfb8fa6acc15c65a6aa734068b0b2edd9d381fa0661f70c0992dde9f3638926dbd8ac8850461d28ef1982e499685fb7baf557b08c4c65e9d748357619d5e55c4908f116c8a013f59bd353d9639fe751575f0c7b1580016985487d16094e44f94052bf70954fad310c24354d8601179c9176486e26dc129356fc94bd66f8e13641b7c84e08e832934d019274c3ad5da52d371a194a32d76f924c82f50481a235091bc7b7fe45d00c9cd27df056a492d1036d1fe3600546ba4108d158f66ac43f9b8f19094a880940b560114fc690d963d6ff60f0edc0d13439834f26cddc0b1e0356e41920cc4bb33430a0c5618b78bb8552b65a36cca2f707d225f13ac548d22d32f205347c4475f080181a7a0637c5d83c0d00dccd33981c3c714603920c76c000000000000000020f1fdcf27fc625b45edb0cbf6769af3019c4fccc336b9f1ba39ac7e69666a3938745a47d1a4168232abc99c8b879866391a1fd94404eb963da2ebe58a05cf096209a37418452da936018f0fed7caf916d5e0f2bdb576a995625c9b9237d6e044f64464e5922523e8cf3d4b0db25113504f1924f5822b55456e98e052050c3814bf43c35538ab17894ac89f1e520b527b54444d95b5042334353eaa153c4ee7c809537a3b13c4d1050c5130727dca4b03ea1b527fd50a84905de26d1f6fb13946bac53f51616181a4a940a7bd261dfd1f48407d45d1be42b5f4589c32b91020ed8f428a4640903ac27b13f43b3ed0f59179b13bab4db3ce3f8856231d1d4f98c0048e332e1de43f0b0f5f9e82a6647d8ca26c04d426869b99c926f77a022722b9388137b4f41e04886186e9a7c44190dcd0204dca52390ccd3d27c23ff3b9a04c5ebe980000000000000000215927ba28162b38bdf41db4447833c060dc9f988356cf661de1b085c2ad6b3eed099a8dd85d3693bed82da0e02f0167abe2ed599aa3de26528d4b218ed8ad4762faccfb9885e1049612bf5ffd805bcbf35f08893ed7cc636325e34b025d73c1bd305bcc82b1d6a3585d548ab1859d2d3006114db07ad2d3fedb9f95140786c14920d421532b571414f1000545307fa579490ff7fc51699aacd4503272c5057549c13da0aaa94e86d6e313624fb6b4c6e53ae12df359964a60b34b5256189204820e250d1bb9b7dd4b904baa12a5ec3c149539fce920031f164682e862d1434f8314371d07ed072053c1401e69e84f8adb1833c59ee82ce96024e337f9a6a24d6868a09335f60a8cc31d777f2da5640d8ab628f66281185a08945d4488224f737647ceb405b1c28e74106499e2831604ac7d84bc808930ca9a8de4260470b70656d389c0cacb4e50000000000000000083bbb740dffd4bdd87bdb2d939dd7204377211c557db35f25d06c23ddc8dacfbb4266a376174da4efb60b68380ba299e94665c6663dac0194f867b863e2808058beb33ee62178412584afd7ff6016f2fcd7c2224fb5f11954f5780719e95cd2d94bd6ebd761c5a5c660fd231d3a3b4b5d6283136f12b464fd11be414501e1b05248350854cad5c5053c4001514c2742b15245cfa8d45a66ab351084a6f1414763f84f50a38d939bcbc334d5136d4931dac3d04b649804d2914f1314921925a51fd83acf46a8e607d2e412ef74a97b0da52554f7ae4800c7c591a0bed32450d3e5750dc741fb41d513409007f46f93e2b683ecf169bb8b3a594f604dfeb7c0c35a1a2824cd7d82a330c86d0c4b69590362ad8a3d98a0498e9a251751220893dcdf81f3ad016c70a39d04192678a785812b1f612f20224c32a6a37909811c2b0195b4e3b032b2d37c00000000000000002115039c580747f769f1267a3b777fa6eb1ca0517fb6db500f59a7e2ccda65f109f2d87466e205e156f22966e1f4644ea4c00812a622c154731ec041026321eb3a73508b0d12eedfd2de9eb9e89f3b758717ebc7818718685a70f96fb9c83139ada008ada0a241279578800000000216a3acc381cd77e79f5b92c2078bf5a1e5ce7c123a6fac6d41db00d5b5b68171ead13c96503054350120561df6e5f572df149947943be44c3263851369fd95c423e3b448bcc466bb27b32a1408ee8c1621f5a2f00c74a05d4e18403f1585618b49c129c4c57c3dfe562a0c2398dcc21f1c746047869e000000000086cb1ad1a0bb825307e867ae8de7a65d5d745b4cad9c0786b4e6c7344599a4c3287564a3a1d154ceeda3457b88740561219c2c52f8545bd35958ee24e61e5a5d0b40bb16368356364ab5c1f962454885f077bb1a96181393830529be647118fe8afc399f402e0b69a83a4222378ed05a07fd5c0b4c4e170000000000000000085368331e071d98667db9ba6e5e5258ad9747f83b21c0786b4e6c7344599a46748ea4dfb56f614d852df957ddc297560787b5952f1d58e13538dda04e61e55310b40bb16366d2e6b8aafec971245488ed877bb1a9617fb1c0e4529be647118fe8afc39a07be30b69a83a42223872d05a07fd680b3d89d20000000017501aee232a4c1d3c32014ae300000000175afa5bb32a7ec17c31ecf54800000000162c23d702e3a624c42ff645770000000014d649ace2e33881e82fd625a9000000001331bda0029482b0e42db14a00000000001c185f5234cd60721ca4e49f5c0b60e9ce4000000006903a74bd2a3074a3244b61e402bcff5b3000000001a8e8518d44abb03948f048a4a0ac872b380000000063d2c6a591271c2ee23a43e1582ae895cf000000001edf4a67c6ba1348415da2b76f39e8e2c88762bfc2f0a40aca9400000000000000001ef41fd1d6bd540d1d5e0fbd1e39cfa4b447599791009ff085c800000000000000001bc39846761b0ed0bd298fcdce33681159c705fcb9e097671e1c00000000000000001bcf159e161e5763052967ed5e33398ffd86e75011c092bf394800000000000000002067d71477dca2a3f1f5a8794970f0e6071bfa5a8db67cebe28d60bad60a47c960dbcc3d73df81a16309fc22437092000000000000000008230f3bf5f9e2a0ad7e2d496bdc75932f671097edd1a55a674b5a534248923ceecb030f5cf7e06858c27f0890dc248000000000000000020a7242807ec4e0f55f9c06121720f824e5c53ff9e16983dbbe96a222d2148ddddb64c376013819876af4c20f222740000000000000000083a432dc5ff77423d7337fb149b3af350c5f8712a192760187e36cbb9acc980bd3cc13136c2e81e2ee7f900000000000000000843651b460266538d743a817ddb84c325b60ec97d6d2f70905b36cbb9acc980bd3cc13136c2e81e2ee7f900000000000000000846cc3e1a033da2c87d0748255c185dc026e575f05183cec14a4bcc298f0dcebc843259cedf0049c950d7072d467ec0000000084b7d2289f413154c70ef18d71a0cc7b1457999a2b10e1246322f2e1aebc7df2ab58109d019b8198b01ff000000002152aa9797dc1961e1c563ee516922dd6f96761b24b4384918c8bcb86baf1f7caad604274066e0662c07fc0000000085b3b436df86be093718316f89a4f174095a0ca33951816c6642f922313c7bc5c56f0fe2be96017e8be440000000023458cb5e8a3b9409e1caac0c88721e9e45ffb6162f7bc657c4dd36c4f88735d94e19cf4ee4697373ca159cc537e8272ae0802dc914ec5771d5f5ff1c58c1a4170df48cf1c17ba4496fd974695bd36e8136eb840495bbc8eb3b6e64e74edb73eabd76d313367db231d742668c41d05987bea94657d3fd299432d57a6478cf5d98f3a22ae634a9b6ed8ab2b67861e9ecc71855127cb60af186517fdc9ab05f3003b31798a7ebe5da7caea57353e6285c0794f8d6c8856235a37adf6964ff5d18584d0923d5cfbfba155cb264fd53071e3553b0f0a114a5141b85168b126940ce2a144ef35aee535fd89d64c25064792b0a8f5f43819094909baf72b4144ac85d000e8db23f182e748f79ed0653d24f0cfcf0055a603ac135938e66e76e038308080cdb8bf22a35231df60ce2dbe7732050360cc158b9022e6c56714b28288c52a23e28749e817aa6259c8f5608b4822f71855b2e343a1e3984081bc44f0000000008b8423846214b654a881c18056122d670d80854f019f01bb53975da2d045d5585f9874bf6ac6dd133501773bc60e99cca2a47a728f93fb9c7a027bb7142b9099c26a94336fe1d87e5bc99a9926e60b71f1b64437496cc48c9e5af9687886af4ee8f9a7fc3b3a68f6f25559fefbc51678b000119bd492ec666849c61979b96b7654955cd9930934c9643442e698e38b59b62de64db188fc285a61909f9f183cbf80b6038a49217dcc4ca05eaf03c2d7787d546 (i-1024) else
  if i < 3072 then entry 34 0x2a523a81ca8c1d96e29016d4dc9edb144425e4f452c92041d33229f5aed48451513821d6c742081e1f6191ee56f3c8742cf8381a3132c9061d3b8af1650e13dc38cd943007b72b41c102876410000000000000000000000000149c4e0b5504c021856c99f0af5631dbd4156e74bed551ee00015279236853fd0f4ad4d53c1c152a80ccf947b0a5225158083114370f0bd5041637093f00b42f4f1dbdf5939daf8f44dcc1bae5310b4e004b85dcee92b7a21874a186e2992528ad4c485e910fd1e903f5c4734a87f91aaf1acf46390a54917080295451c135c91221432c43f34496d0d6af05142a9064d1045f94504075b1af4fee951843f1361090f99caa2e3da47cc94f3761c2f3c1229c0cec4c272d3a2dd3ac8e4c5549b382eef838dc5b782435f8cfcc8d07e495432ef47918c6a1067c305c0e704b8fbbe262cd4a64a0ad04e37929ac2fc84a7c521e32892990249a55e0c725205b52c8c6a8b0321864816c8993a70e20f5188807d33fa4b1d58dd9a869b776fc189e5d9f4598b1a580e1a18dd81e5bfd3903f3b2b780000000000000000000000000524eac8bd40c7cd5d5b267c2bd57aecc445555e30b553682eaf543cac3d54edd7bcc52ff4d7f1493c3ffd51d035cb144f7b6bc50c37cb25411818b24faa793853c28959a4e6542bb136f1e28c4c039b4992d222f214a8782489276bca0148f6ec5a9208e4b6a475a30f9d1bba9aca4668ece4117e2041f455b2a585138578c8446a5cd750f01b49a4316332fd09fbabd140d06c38900bce2723f8a7e280fbdc4b283e3808e60f58649543cafb0cd0ef95aefd3ad3f1248e740c5a438ea9e17ce0013db736ef2c548d758a0b6341f92550cbbd1e4631a951b28c17039c12e3eef898b35299282b4138de4a6b0bf2129f1479f0a24a640926957831c94816d6d231aa2c0c8619205b2264e9c3883d72de71f4da87c47563766a1a6dddbf06279767d1662c6854386734290796ff4e40fce7662000000000000000005381a879c0000000057cb9606170f913345c890b175763423105e3f2a98d7419aafa5b8ccd665688460ce58ecc14f1600e58d656caca0bd568b3502548e471294c6361d051fa161b9495e21c150ed7599d3e33fde44e028ee55315bf2734acc725d1283915ea49148992d2189a76e47565f2411a2111f94553584e91207b822435532c3509b2d3324212abb5903b9a1643fa4b15f8fa89c7a83d62b1210efeceaa13ad679eace6b7e35c38484a100db59963a3563b0f04cfe136d2328f40488c43800762f6566104bac3b4062d2cf691caee989692a6d5f5fca3aa5a43271d973309697ba0423dc17f0c88f4f9e0206dff1f88a2d110120bcc5fc07b16a3911cae1bfd86a4d3d06184f3f1b4576015d60dc9d3ffc1daee64604043a8900000000000000000153798c3752ae0af0553be34f25a0e3391568a919335ab71ca6d6da62bee5ca592f057978bc125cf2ab1756e26f22b5a81726e965628e8b581224ac15c1dcb46559de5c95515fd4d45520aaac54f5c3bd0525072d79426248d24f1d104b535d5f5dd4d5a28ca5315be2744b9e2e72929bf818349834c14522abb0214794c11691a8456584565ca8e11242be01435bbcc5508553c56410531b54fe78ee3c3e8b7d1a4f45093523b2647c48e6b9291838699d3e4db941d8835dd76ce4d0f3980532a92f2b0c3c2e9592cbcd8f18b8fc08bb2ca5f9e8cae14171429b666a80a0428b7326627164891add69822cf20b2c83359c55231bf1cb484dda4f41f291c5fc73ecc4a31ac5d4f8c61b3115d15e283744369e26800746419ac0f0e35750000000000000000054d0372154af47b1b5514356156838ce455a28b9f256adfe2f95b9787f8d755f4ab65e27a9c4971f1343b5b96b04f56a9f4fb05966fde2160d791b657160e17956535d3c54672d905531d59c9537bd44a54841de085071b60f13ad5b7bf4d32bedb5324752674b8ce8b492ae5e90a49ba0ced123246c5e479d555c91b615a7745865e21511e972824459ee07d0d2f7529420882069038835383f925ef88f8b16bd03d09a8430ec991f1239af88100e1a6714f36e507528d7224ef63418fb2dcc9e522e430de3f8a0b2f363c62e3f022ecb297e7a32b8505c50a6d99aa02810a2dcc9989c592246c3ae388b3c82cb20cd671548c6fbe112137693d07ca4717f1cfb312506b1753e3186cc4574578a0dd10da789a001d19066b03c38d5d400000000000000000000000000000000017d660f5f618e6c92189bc2e1e61891fa65875d8ace622d4c1298a3c7dfc6305d79098c98b4c962cc4a759891dadb36196712d9830d5fdd5fbfe4c757b9c00555e035d57573610cde5b42e338169b3290b58e1287e15ef7ff1656c61bff1572f14105040047713d285ba34ea2acbed36f22f704d1ac9d0531f00be24b9af5a7d2b9c7fdf4a458a60526181b8d48d1d4fa1202298c44742be3e119475a3c4559c8e51125663cb439cd78210b6d83a241df52e7d046c0aa34039b9a18fbb9cd103e0f425a4f43612f63c34b5f50ec71ef053a1abfca0e3c55a0837f981bdcdb211a753559d495cd075a90c330d1b630c7269cd829e97e1dcb60f70632c63ccbdcacaf298129e72a060a2e7ae30290387f689fc8586d26b78b9ac9583399a2452a29388a92199921435f33c7ec00eac1de1b0ee470744add1a0496c2c5f1b6226124b222202bb9343306191285000000000000000000000000000000000017d660f5f618e6c92189bc2e1e617beee9987331418622abc7a18a172ece62f08b4e58e5c9ca263260ca5d8b32295262165d1ed85062c9160395fa357d7d67a55e5e612e5751d5df65c827e8ed6dd88e285a336fd516473b9e657fa250755aa23e07553982ca552579b725402f12654cc1f1805284607a5475734b450f1a8135409cee4a4f70afbc939b1176f4db4f81ad32d677014bd32d8cd2c47a52f49fd200bd2418622c47f5f5e951be7c35c45ad72bc1131399bb4376372150a2cd9e541635ed41004903e33efbb00d4f651e3493c4f4b418eb2b2e35394d5a098debf22ae2dc78e4b8c1d7e6ae330e15dd8c7d23d9030803cbc4bbcc03492d4dc0920aeb6edd42a038460ca0ed08372b0dc8890a56726be277f8e82896950a9723a0cf1f886b2bd761f74c66fc752b3d221af8d3d24622e3d4315ec0ef804d0839360d85dbc2c1dfddaec03f6cf16c00000000000000000000000005a24ef759767bc0795f70e6f317ff7ba6560501b46d84edbada6212cac9d8c4680fd63a40b8358d4c52f863266b9fd89d9b634618ec1d698271b1c75fbf92d317b007aa35da2a580572ce4b255bc4b7b8569fab883597a9c80d60be0d7156ed8287d567fc7ed542d325e951e25e8853cc263e14be60451522f8030d4600cf8b50cc128a93f693e824ef23045938dbaf714d277a819314108a44b9de50512a528ab649a011de52266ab0447b61be1d19bfee654570a7b2510cb9f354330d05b908a9f76240a876cecfe41605d3e4d85764f34cf49a3c4798478eb353b2e3953c77c0df3623bc2d682c2a8c37afd6d334c17784c8006a0c308b59df0bbd4a77f2d5e28bb4bdc8565f2dcd17e48b121859d2aa1fe5c8a3ec4b222730639b09508e772234c39dd8852f77ba1f1d678b873adafbe1a9a821dc60bffdc315b6b002c4c4205b40d5ca4b5c1c9662db03a134474000000000000000015eee42e25ba940b4d80d06158602aab15583ce86c46162c148586cd9179628616c158e22456162e85bd49861179dc60c1faf657f9875f25f02709dd774099d95ce258e2d6f0842785a9cd2b1966014c0f5a03292bd62e41e2a576c8e08558a197ab54da59cc94d2bff1f51ea70891442b11a9503dedb3d3e21563b4ea2d3791373d02ce4cd34f455304b9f874aec2933928980bf348d4e13a922068a3f4787ba721193731f1455075b391052587443140b7ed093dd59c40fb355a8fe89e5623e895e47cf47ee91c3c0f8fdfceb402fbd395920204df5a7e872dfd0774cc50155563328f7410c74e217a306658d4cbb6bbe3e2d443bac0bdc8565f2dce1457cb12182ba2aa2e8f98a3efd09b2730639b0950c1953234c39dd8852f77ba1f1d678b873b027c51a9a821dc60bffdc315b6b002c4c4205c80d5ca4b5c1c7f31d603a134484000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056ae853e0675d16e80000000045a3ce038aa6c31f51518d350819d70745000000001184ff3442ab7ffad0547dfb1f0678632d400000000409d6f2f0d41318f0245bb5f744409ceef068aa466800000000534f36d2504c8d86934f4f3bc88ff32504106b120a8196b4fe50000000014ea65e654b9f78dcd06b6dce2288a5875090669ec810638c70c194f7ca100000000000000000000000000945099d81504a5ee02f4e6b90066e035bc000000005a7fece112f2148dd2e23987709084a49c13f2424282d1ecb550612546f80000000060135725552d0ee8f41d2a4ad4ab158dc02373b97f04f600e1e0b3613444181712f900000000000000000567676844eb10aedc311a672249e593a441db866fc44f8db7860b57893841888420b00000000000000000582a64c90f2639d933238375a49e311f991d351da204cc968fc0ac2b0a2417023a95000000000000000004d3550b40f41bdcad33483d8489e8356901d28da5444c5789c80aa876b4416ba34010000000000000000061ff39d0d4877f96a452b404b8e374684f2c9a4355c75f7ddab0f3251a0c1737f17f000000000000000000000000019b261d785aaa37ee9487c77e74ce10e7bd00ee8d2b3560bd990a23859771c6defacc39fb5fe505c15790c00000000000000001b81386e8675ccba4d6f34b751527a92bed34765168408bc4a90d5ebbf4b287c0a8ac710e50470e5315f2c153efed1000000000000000007486772e5a5121faf6231e4c318795e9a46169a121584c60f9d60c668f298165af9b5fea8aa2d7e4adb465f05b19897aa09f925e13d32d176bd65a45d2d3b171729ab4595bef207e16ddad6435aca92ee968ca082a58a5ebe8d6183a5d6581979bed5f469e975770763e55c3d754956ab45cf1591a6e6e55df7cd8d5637afff5522e9bd552e0dc2a54488846d4f63ef3153504acc94b69a6f65263a878d47fa97c05156a03ed43596383503f045993edfa22c4f1701f91397c17ec4dce817c134768e3f4c9185de12f612f8c4b1adea35296aa92d499402c9d22d3875d47d1920dd1b57183045f6146f11324046e43d9a08510a711d3641786cfa0fcacd2e03e60d18b4f64f3a6c3cab18f30eef8d6083ab64f820e62cbbca3864f5e24dca31dc235d53c170d19b8236337bf08a4c9f689dd316faac84c123c58b2f08c3f08b6a420ba2c22950e8a9b757832879be3b898d3580e20ebfeaa07d4e5fdc1d76fb0c46ce39e131866b767839776d4f056e7f08000000000000000001d61b42516fd75f255aa5ad07d6a51dcd19a750856a695389c39a33b947368607a4319f44be22673d9b1859a97c7b7660881c019523514e649e74e798f46922b6313d448d770555385d554b6e5739b80175c732bb516ffade0a5b6c3686d6bc031da5a6ff9aad67507776591a94839622b3f5f57ddc32355c55d7de565bbb6555610c58154a4592fd494484ab520021e4146069b425117d7801425a67f65010e59493e2de3f54f1723d213a2fdb714e10f7fb536008bdd4cc2e218930a5a7e04b789171d2b63ee0c4a1f530dd258a792c488d943211ecb320346d4a1ee516b62e7644ccd6e7d0f4f53bc42b13183506677e3440790df04fcfb6b45409653684fff813f73c429febceccced333a13856ace33551b337861f054d89b3c6f34ab58bc8ceb61e8c32ab040e0c6579dd93069024bcbc88df582dbd2c230b0be5e4c2a70f4704a1db7c71 (i-2048) else
  entry 34 0x4751340b51e08129147b60b9391fac18584822cc01d2177b3d1489bf3fbd21ced9c54747c9b1d1ef510ac48074633521ca75e448de8098523cc4ad9496908a092275f3bb46f6c634914d0c52244d0050251035773442d7a10f9086528a540d52d071004628c73edf90ec4f6e2c3813da747778f15192763b7bdf288e85edd0d38d440084dfbe109c369e1cb98d7110b4b34c11d62ccd3af2d931efbeb3cc2374fe32f731fa80b9571acc2ccf956488524e056221a9be548bbf129923411d67888d74780212439b90809a31711f0a766207f8fbeb01ee76afa4770f9fab1c9b239386e04cac71a331400863c37a78178e139f8582ff90a1478b48744b31d5bb1108d4b943b874a560ca3443e4299c872707fa1eac815c7088c02d02b2f8000000003a856de54cd82d8412a8a9da6c99a235dc23248d5847617d14c17b3367f44a0dbbeb0fd676dd43866c2250ce852ba0356f4c4408cce0e9c18b722370344516040000000039c3ee104a06e23431ef629ff064201656123cf12d83e923c480dc652274315603d70b8151764194937db03547ae8c0000000039c3ee104a06e23431ef629ff0642014be123cf12d83e7408100dc652274315603d70b81517641948a3ad03547ae8c00000000430b3f7b4e6541cb92def834b898db1c9021b85cbe061112e461587588f44e8e3cd711cf94db046eda7bd0d61c4c3423104af60624ee52c0cf698850000000010ce2560c38db6b344c41ca6ca27eea381072d0a1e61936144d8593c23e214558ebd448797aa510ba1c86c386d14ce08f7fd06c190982680349cfd300000000046605da94f064f48735ace9bdcb80b4d06227549c8078dde68f1b3643c3460e765691641de0244a5bd5ac0e181658c2e6457fc08f73ef9018a7fa4d0336d98500000000040bc7af4519414d4840191115ce3e2276b29365a0ac8ce5baf01fee39c28769ae6b21a2c35b485b879319156bf12a4451b4b470c24def50256a757b06685a5c40d30e237000000000fe4e016b46aa8d63d0064403838f889daca4d9682b23396ebc078d14e1d1a2c35b485b879319147ff34044d7cf07a1138ead8030937bd4095a9d5ec19a16971034c388dc00000000000000000000000000000000000000000000000000121ce8e654940bf831259cc49648cbeab7d20a3cfe9477e62fa91b2ef49346107e501152dd119427ab875106decd1f40e850f0d003c5c453f2783c0cf8c8f6af3a9ffd0dce88e321539a3554e8e47abc6038951c8f4e01aafe3377260e28db67ca84363ba1094d65751ea32d85cdd0c9870a5131e7ee4bcc5a13e4b30e48aa78c1691ede2fca77060bcd548ef2dc62d308b4df891b2ca342350b01d76492b61e2fd0aada255f29debb94ca47ed3e6285508a5c9df6b9342698d425c941af68d242720d608cdfa4c62235e243c843bb7f81f5e87f0079a57f041d22b42407054ab0a1ad2919ec660656231a1f2dff4636976ac15f03bcb055ab903513d80f6303ec42aad0a97bd15819d34c8b036e2cef400000000000000000000000000000000011281365e45527a9e1182a28db46c9d97f5298b07cf4b0141c152e92a3ef4c4d1bfe533ea0ce24c85adcb12dc9feaf4752d859119f7639f458953b951234b75d43800d66909b285af3fd4156b0fd0209d93eb3ff57cf8b042c93d932b00cf3d9ba4c3c56ce51ceed4c33c3afcae5a0e93df35335b32df80d4a20081349b67f24d035acac33698f358cb5b92fc323066ba0c5cee0c92fdade9a0bd06356f2e845ca4cb71399022ced775e4b0714cc92ba8dc7d8aafbd65929c689214a302921627ab850e4948af1db241ab40ec87c4c7b4221783dc08570a7bd2045cc04c7c491b6c1d77ebc6c70b851961a93503086467cbac19f9f2bfc621dfca21666c312c52bfd55812f97d9783a6e13b80c2b4fc3c261984030674b29540d4f1a3f000000000000000000000000000000000041cfad69d0816ea96428d304a50c651a4943a8b10fd10fe04ea47d26ca212242867d49514c28d285cd6b14ae10efcd2ebb35e44c828d7c526aa256448d0c2c051f61b34946e4c74d5174b1e13449cf40510aea00e7423a453e9066c486a411521a8d01c657ff3fcb1d09cfc8544af3e75b17c8f6de76423d112ae48de8c4a6937274b860d9ff7c5935eb05908d555051934bd3e24ccfe97908334a997fcc7700a393125dda48c1b664582fa1a3f54bb5098a62de6cbab8b2fdb0402bcee8f3cab44199429c3eb9dca299852426b178e38965017692462c87847d4285c721b78c5d4854d759a20175d1547926a8051cfdd53dc6dc5760e19e388b0869c89ff218e7118945b9c646c1534391544b9ab4171104db0d830e45e49098bf35a41a8887f70369c3e640000000000000000000000000000000001073eb5a74205baa590a34c1294319469250ea2c43f443f813a917f682d046447ea191a36274346db7dd451cab10a0477eb1ef51f5d43bb48b7688f92677057b4a895da6d2deea11a4bffa379d2a18d38342ba8039d08e914fa419b12081045487b24071960f0ff2c74273f22a59d0f9d6c5f23db79d81cf444ab9236fc3f478d9e6573b35f46bc4cd5ef9e4e34de3217cd0fc6e2a33a187614cc41906231dc028e4c49775c2306d99160be868fd52ed463704b79b2eae2cbf6c100af3ba3cf2ad106650a70fae7728a6614909ac5e38e259405da4918e2f1d1f50a171c87f295f72144f387c801bc3021e3c376b073b806641b4d444806725d4431a7227fc8639c462516e71903c54d0e45512e6ad05c44136c360c3917924262fcd6906a244fb40da70f9900000000000000000000000001262d4e954a43ece052ac8c2d74afa12dc92d8c86144bb180fbd3108ab414cfa409a9351989174d7e062c1373de5eb4cc7ef6952f1573294a09c75c928800a8048df4ceed1db5aa1a45ef08f211359e9754375ac3910a51978741f07480d054f528f406f49058ff41f83d3f17a1160f8c3717a3d867a374f22d5c853c104dc9cec8fecee3a4e9841ce6422004389ec87a4df381fa036c9cd330d77658c534d222f8cce8388d732c13fe28c773309230c0dff94bbf0d91b2e0fe8630b45570ad2be2daff0ab25312a28f9099549f97a9f026bbea898942761b52156348187c377cb51e045f59079f69cee1d55be800711e12041aed343f85fad61c91818719fc599439a1126515420345464c008b6491b0135ce6b5000000000000000000000000000000000049f6ac24d23cdef2849566842d268a5f524a0c6c269296c404e4aca283512cd194ed4baf7e7f5325f50fe4dd077a3d36756f3f4e71e79893c3ebb83510d7b2454067d1924ecb7c501373989984e0289dbd3366a1124b47ef7b5287ba1b6488d167d11c224d9946fc346c1190ec90545493c4f911ffda0843a4dfcd0fe6052033e8233e48f4c73c8f3c4c3ad40ed1c22633a640e738e4add92f38032c064dc4a899b35f6d4f38d326ae583400b31a8cc1aa4d731da7a1c4c2ca02632f7aad6b8b9a9a5502d3175c6caf7fc2372a8b425b4a5257efb27f322c20996836d322e3179b88896c83620e99771c7f2a65e11fb381d507a4e60c81d79943a070ea35e41b16e1738666b1095181d718ac5a62f20114ddcaf5844d8caa70e81885e02f55874708a06ae7413181326000000000000000000000000000000000049f6ac24d238a251949327cdd526534cd549e6bb07d293a5a424abf387412ca74a954b7ee9d5d3212ee2b4dc43d3613634f7bf4e66c071d3c1f45514fd4494e542c3765050ea190d53d4dcf585004221c5398f72624cec10efd2cf817054961f1de91e0bb2f147eaf53f11cb7a0b646026f451146609d243e742e490c42c8504202f0091031a1ff23feba83a0fb8ef7523d88b8c98f23cf5b73b25c8ee8e7b77f50388898764dc9a25293733b752cd6a4ae493432b90e0cb2d0cb9313597ab4be560b5f2e2d580d0b21975992aefab5908ce1e2c325d291b8495492645240ccd1488ab672cb2142cac547ef4b99c20f1e04147e4732531e1e959e471e9d11c1ad8a399c644eb456174201050556dac19133bf70303ab1f9a00c2e6a13426196163069c172c00dca148500000000000000000000000000000000004b8d5cd7929cc43b64ae2c90a12cdcede24ba8fb921300c56904d25a4abd3a64b5d34f7f36bbd40553ba850f380d2143d6a5144f8ab847d3841cd814f3dfd5d936a3dccf4bee9e2ad29fb6aef48b76594d1aac46124758b42491a21652645b372bed121db84f43b0bcc090a9ff92f417fc4f0102328bf33f40ad428f9b76f803d7afec1cf077375f3abdad44ce6055a4b3867ba164dc1e674036bd080d4d53d176233e896a00c9a81b7e30c7478a8be0b2fa22dd40ccc8b107039d206031d3c90a5028a2631577009524c14223f413c9c8a5f3a5321492a2007f1ef57b1e334e79c727774241e2318abc71e844d61a93925f863308f3e16ebd7960540ad87012f384950430feed70c2d607982536055c06795e9f00d7da50300000000000000000000000000000000004b8d5cd792a46417e4afeeac052d4770ee4bc3a312d3071ec584d48e67f53a64b5d34f7f36bbd40553ba850f380d2143d6a5144f8ab847d3841cd814f17e58c135eee1ec4bbf04a8129bb748f4887960291a89216447a62ed3119f14b5345a7272ad11f143f543a65cd550a79334b41689d641021001a13f3929ef8f908713e3d5e6b0bcefabc6073aa3ac89ce5a0469737ee3b574db667c4836c104320d56421e833ee8e8a0c985926f311bd0868bdf474a22e1ac8b38b1d46cf020a7870f091252ce626286089095639ddb23d7318fc89eed87b2129723d87ea3cf6421033a8247e81ac021e11d208c71a205511a93925f863308f3e16ebd7960540ad87012f384950431155230c2e378f82536055c06795e9f00d7da50300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005673d7c513989b68445fb0440102a0bb84316f5df504c535f98000000003d076f174b6fe9c19268a3935486e9f8381555ea4a84a80f37310f34d1c045c1318807ed29bfc10d6f97e000000000f81ab5152e3570f009bc8389d22184472856658a6412b38387044c39235118d98a241f98f53d042fb91d40000000040cc84470cc433567223490488646df2ec14cb5e1983b67936408497364411cc198900000000109d1564833c1990408a65857d1e0e844046424783313b324d883b66c9c207f69b8e0108f539e000000001107f9ce03d5693dd89e28260c214929a9c6557e6d01494639383c2d4faf08071a91c10a82312000000000000000000000000000000000024c72ca107195c3c01403e366c3d97a3da083438314115e0f440000000012dfb74783cdc5972094adfd1521da255286de7619113ef9a5d83b0199bb081c9c3c010fddfa200000000130da22cc4bcfff1c93312229b453c1b820c0b7831d29ad653148b948da81b8ef4b5850404dad0ec68313020522d5e043f4fc1c000000000000000000000000044d1deb8cec0e540730c0ad23899bb56741ef7023c05f3158190f254b4a8219bc6cf0457791a000000000000000001366ddad44b91f7c40dd29ed1b2acc08f48971ae78e1e496b238689da46916ada0a6c39cfafeb07e766584109ebdb80000000000000000055dc1a75533a9eda43d14fcd80c641fe1f25bfc75f479bd3b471a34e37d45aacd4ff0e6da96dc1f594c8a041a8ac88000000000000000013f50a74755e61b4395ce3e1e156b5e3e8d5863196955855f9195362944a54245ee214da7a1ed4fce8333d3d675d214ec8009b9393371974db4c70613460318c4c925db312f4bc6624a071e95925a082fa48c61efc91faee08b472527fa119042ad545b838a6114d8303944c93332d111465f443a5b46b90c71190e428f4a6c90803e23441702afed0314945d3f056c198f9f9c0493ddf48c3cf4a4a8d13c7033ba4eed55bc03af61a310e84754c8393210460e1632019376945b14d9d5bd1b356b53644d16e686932d35bb04c6f67928308606830bce5cae82d1c80a48aed2d560 (i-3072) else
  entry 34 0x1356f083c483d06480ea528ea8336f7e5508c8a01501502319502d09ac4c000000003851bd370b4bb9c32270a4cbb0859828381a7f826bc593cd5bb00000000046e7bed60ee8a63b42e3678fe0997b3e281e29426604f02df500a6a3c73000000000e52174c93188246a4a6e95ce51df4c6b6c5df7fd93139d7b3c8435b63ca0f663128c2fab455709e41114c1f0e5eda056edddc40b75a3c8000000000e52174c931882482ca6e95ce51dbf4b1b45df7fd93139d7b3c8435b63ca0f663128c2fab455709e41114c1f0e5f20056edddc40b7560b4000000000000000000000000000000000017ab4417854a90a951421d05ac451e30d30d2f5141c23227188064b197a80daa2521000000000f3124fa536944dc90b005a1a42665a606c80d3aec01a0205b7854ef3d98155fc7fb449129284109e7f3b03bec5f880d56efa242e4a425209a92a4d41e5a91ef054f3d9800b2f524c0000000010094378d3bde802f8d3a3c8952bb0580b09a1c734b2090e7afc6dfc321d16be89ad44db0dbdc1358957003ef50a700bf05775c27ce33b807cb7b71c15c91bd102dc78a980000000000000000000000000000000000000000001c19726906ee0755a17e60623c62d0fd0016a01c3ec4b4e8a360fa9cea28373fa0cd0bab723202447b802064aa270c0d981c9f00000000113de6a7e43671413cfee8fd8e39f90f6a0c704c30c2954a0748920023ec1e17a0fbc68018c9518cf4221059371111137003e70469eee0b0fc949e6c37766d150bda28850270973cc07a4c3b8c15583e5902cdbb5e000000000411df94a91134cb41417687bccf4fb6d1934ff497bcb758742f26e42eb0c7bafbbd51b68a7d846812cd30171e0231850aabfb9128971d58429fdd710e8fe4a0031d6b8de0a35dd1501f6a733005773ab880b73f7b90000000010477e52a444d32d0505da1ac23d4021c74d3fd25ef2dd61d0bc9b90bac31eebeef546da2a11619f4563185c7808c6142b1a8f44a25c75610a7f75c43a3f92800c75ae37828d7745407da9ccc015dceae202dcfdefc0000000000000000000000000000000000000000000000000000000000000000000000000000000000001196dad7d468d649f91b86641847144bd5d1d08c3b54776c15151f1e4dba478b892f91e85cae146017044111fba8274325fc2110716baeb407334b34fc2b2d223da113560f38c96a13c564a010ee8c74623b0d65bbce8d74c8f398b306e0e3acf64d37f269abcdc94d44b368361aacd732e918351e1a314d0cbfc91337abca20c9c7bca0317e98cb4c2dddfb02ff2b587cbbc8568b2e16df0ccb22e4dfd2bdec7ff0abf4eeb82a179f2a4a3ed8838275be603c982697a82013096607d7e79701eb5fa4207481acb01cd606b1c71fcea7f1baaaa2546b33d8091a17598186433f9d31824461c85bc3373115bf3801851d2d75512f82eb003df5234e0d72470fc2bf7678d0811c0e441209813000000000117f1fbeb46491b2e519b8ffd9468d9b8f51ac8f93446dbb20111c18cb6e46ec53d151c3ea14a4727ab43d1d2c7c3e475969fa91e9769f94817c722d218f68a249720f255205e91c946edfac3d1b9e8474464c8dc69154ed36044b79971d104fe20d433960efd0a0e175941a71fa2103b091cd3fdec8030fd8306f93e547640cf6707ff33c8bae45ced4ed0c13a8ab18c0e45c584435b9b0bd8d5136b4c33b1401bccad447c731416e9b8c19f14a52f34c7880b8b4d3ec2cdf8de8caf807c642a9956978a5b5fc9427b0c06d499f694a4212b7e14c8135c38d1ea972e787975cc421e121a97876cb742f1cccd5d8c7010c8251b3168bd868c50725193c550c860d5bcb91707e3d445720948b1487872984d06710311c3a957440a356370e5529e9431345f7409f3733101d0f4bb804019f3400000000045effb1c118eed044466192c291a03a50846a66b25d1b3f40f446fbb1ca91b8843c746fc431d91c7a36dc4739744891d053147478f8202d2016a65f48553b5e523789a2e4953d7939241ffd12496d633c922fd1cb047a9cbbe91bdd4a59462fa6b4d144bdc54444ae3fc90d0595574276c30bd053ee315407a29360fea597e83e620fe6cf61b5a2e3c2097598eb3169e639e4b54f8e202fbc5388434190de1352953623d8314d2a361b6339ff179cc935ff9d3159ea41cbf5dfc8a2e53d5fe4b38f46d82132b3904a9a3f5c228f91ae948cc83d1a225562e0886503aa121293023882ea1ad01ffc12e787b48de531dcd2a9a472f85dce1b6eee26068af2e3818dccadc45e324fcb15fd72e1c51b0e07d12bf1d2d443d9e16e0f0dcd09433e674890aa548d8420b593160596d9e180b7a1e84000000000000000000000000000000000000000000000000000470a072b91c883d874751340b51e08129147b60b9391fac18584822cc01d2177b3d1489bf3fbd1ce2d66947aef77c91fed9cc5486f40089229601a448f467f4125a3583248b6a60dd1ba9c0e44518c7dfd1935ab7245948068d1185cb6443a707bed09b3144341a7c66c902108d0e3fd6a79b8fe13d4033e35e25ccf575b23c3c0d822bcec9ad7b539f97f964e293628538076491cdc6e9c5535a9c9688d13a4e9e32f3e4ffcc79e41143101db52cbe061e342e157a934822831f22184ab160aa5c833c226a266888cd8067c2270c68a0858bc20c2048d7e247c08c6541dedb0a907c00f59e1de8ebbc072cf860b1b99bafdc692ddb6318e1288c05e0728b81621f0c205236983312e0ccd18445d52530ee1d28e0328d10f90a6721c9c1fe87ab20571c22300b40acb9000000000000000000000000000000000000000000000000000470a072b91c883d87 (i-4096)
def cap1_5 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (SparseRibbonCues1.atIndex 1024 0 0 35018293237 0 37 10 0xffffffffff7fffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffe7fffffffffffffffffffdfc003f8007f000fe001fc001fc001fc001fc001fc000ff8001ff0003fe0007fc000ff8001ff0003fffffffffffc0001fffffffffffe0000ffffffffffff00007fffffffffff8000 0xaca738cdf46d5774dd1c410ed350be23c600c000 0x84524ec8a4308451da2201a54b65141c340928c00a245747c29b5da246d2e6bad278450156960e2595a4c4c9df5326b22b48153b304b68ea0ba2f48e51b80a406a9c5d0f37116d6f939e8cda6d904476dc71fda435a23b8523b5c744c93c839b8049f85b66c25593469a92e635aa7a9889dd4254d59916f8a7197fd6d53f67cc27ea23e22ea55220848eb29accba58d53cc96766ac2a382d458bef9b632da4db9e397042786ecbd2a7faae68f1ed062b9d53a1669ee296d0c23d39338152080946501015bd3278895bc642e49d08bb9027e4c259b1616ce15f0b2dfc1d3e5a4344bae2d7e8ae6d96f8079e34b98411d965da9dc9d72f4ffa89a97eb9906b4c1761884e61cfc6df2318492ba71910bb0980cb19acb52670139417343339b131a809a79c8d776a80b26d861032637c2a70ea1c113a5e98e2684ead672209b628399bd547f9d0d8f44e8ea9119ea87691ce7563bd54e4019e2e3ac4a0f44cef62c7b39dbf2a3e4d39e909f80d559a8ff30ffbce8130e20db41656c7b721258b49950cbb3a970885c3724545345ee2aa3233169391ffd9ec8c922110e6e4a1f0a6eaa5bb4d3fc53276ab1fe9bebaec254f6c9beffa877e534194a1a70f8ea8864317f560db340dac0050ee71688be55f4b8933e4355e67cb8bfb064ee74b18b61e7f00ca1bc1d7165e4454c2b3eec633fda5e6dfec2d68e2d7db6d11a42fdb750145451c1a906e58e4f5464277477e08873b26489d29e1e9771d0f4f9d95617ca906028bf4d1d535a18de01e8718c0e15e190a69aec88a2bf920745718d434c2a99004d416e0154c50c5d68368c6af1309ec3a2249ae010983113a088805908c460a82a58234a53f2d11c9fdc3008f9149d644866e3de6247685180126580bb6094afaa1c84b408cf4627ad53f401332d402f09ac256da04dff3662c275a744dd14d044cbb0a1662b654515859d9a291276b8114bebab6e97409b8414bdd3c5f6e614224f4931b929d55992979a8b4cc0c8effe675502dc6345f851041a8df24470d78cfb46c6d5f982ea3776ae1b41c2cd5eb00e4bb08056744a0dfae3b309bcc49e2006a8746b0c4ac8a35e34afc11b271b0c90daeeeb1bc6e7510c4c36110bc221b34f74b78db6134fe06e8f2c8a63d1e4ba5c1ec2e9c390f7d3fad1c7d087a2223e0a5400e1f33add918fb961c7e10c335680684d53f68b42b2bb2d091e2a6830c91184b41a48bc735cc251fe8b3a255787f10d312045a169e8eab18f51cb885de177b18b8a4c2f6ddb68b7684d6ab5fe6a74c73268a8ff826b1b2093b402e3fff3a5d196ff1560aaa3ad85720289822cc7a588e17392ab008ca662fe506e38887f23b153f3031f70b11e210e8efcae888a47effe45714088b23456762f91eb74c7cc921450fc44a6f0044825edc5bed935cf1d8c49e053fa46504d3e77a28c8dde2414b65d1654a8791e36255bb078f42b41b22e11606ed3780b37f450f85bb8d02162ec57a5c417f399fc78c3e36a204646ea4755337d0c3261a16f67714d395055466b593b8d23660c08651b9bf3ee34e03d6a5de71cdb856939d335a741d63afb2a8ef40d4cde79c6ca0a23e2265d629f9647fe8d0197d2e02837ecad9f431b7b631225851cb451933d1e369032689d549ddfb2c5a5df81dda537094321c97bf1e9693e271abec1fa6b69a31029fb1ffa8156c810741ed62fcb21ba5719151565fb2ea891b6aa9e44a624889a3230f5c151c00779f0912695eee49c28e064a5cdfcbd7d33e3edc549f5891a4051e7441f2aa405b15515d991db92b55549ffa5e5dffef5b1544d28e26b1b2093b402e3fff3a5d196ff1560aaa3ad8562222bc62ccf67a5816f770b850c8204b0b06d1f6c2124188715631f256bfaa10c37ee1e0877b9ce7244d6d2bc322fe9b6f611c980624c90e35ff7049db9f17825a1921481335a3c7b09d18406124fc182453287b0847c1490bf23aca7665d4465530cf7002affba70295e5401c6cb27a25bfc5b13ce1a22e85a8da317ed29d08cc3f4ac5d864634c095339b1b1591a15f24110d3e41953c6b5f67a9036687cfb61baa0decd4e0eb6485a724a102e13a09f33569d7f57fd34efbc4a3747a560e5683e6038d2f9fbec59d8102df81a428437b2361438890cfb228d5d79911b35430cc9084826b849f515bf7a5e99126fd380e9a360a07159ed252ad4fb8eaab5a0a99561aeaf488b8269d6665fa6ab22f31b2ac27459c3eadd68d73d401dc7064481143a58c23eb9db64ecfb6f3f8fd2b47cf776719bff08ab3f60bcfc5b4108e3d0cea8741930c6c557fcb32e34e9f530f217f484b2935e5e3654a94ce253a6057c73f7354db11f99d48ccc78d60aaa3ad85271110882c33ff8c715ab95b790ba694e35464c4cb1ee36a626d0120c438ab18f985b3e60864b0ae1843f0698e8227a8e3a6118662217c8e94df50a4889e3e1b24fe46ed212db3570f49a12832fc4ea84fb7b27ef531121445fd7f40a4c0e1b1653d57a3182aa750b4c158744b9bcaf65a0ce8595b1701a2da2a10b2974f4f8c4cbf694e84661fa562ec3231a604a99cd8d8ac8d0b9b0bb869f20ca9e35afb3d481b343e7db0dd506f66a7075b242d3925081709d04f99ab4ebfabfe9a77de246513d2b072b41f301c697cfdf62cec0816fc0d21421ea4678a1c44867d9146aebcc88d9aa1866485f3c1f5a50e2880f52fbba683c9c4bb6227505847cbaa966b051a5563be45b4b11febb465c134eb332fd35591798d95613a2ce1f52aba6b9ea00ee38322408a1d2c611f5cedb9e844d79fc7dc64be7bbb38cdff93d220505e7e1b138326ad424c3bf21e3622abfe59971a7d231b490bfa425949af2f1b2a54a67129d3000c73129ab90a1ce4e54698dc27e5ad0e2e16d30b2d80ccf1d56b872f830b2c40c77fa2a24abaf56615ee46bf10d3578f2042da6165b0199e3aad70e5f061658818eff45449575eacc2bdc8d7e21a6af1e4085ce8076303429286881d4ed20231031dfe8a892aebd59857b91afc434d5e3c810b9d010eb86852520503aa4c12fa211869e6112b6b1a2c8b3fd090fc6c49e6404168e5705d0cb67735f8726e6bf1040ba99c1024b4a8fdf1648c6d018d5c3214942d1cae0ba196cee6bf0e4dcd7e20817533820496951fbe2c918da031ab86429285a395c17432d9dcd7e1c9b9afc4102ea6704092d2a3f7c59231b4063570c85250b472b82e865b3b9afc393735f88205d4ce08125a547ef8b2463680c6ae190a4a168e5705d0cb67735f8726e6bf1040ba99c1024b4a8fdf1648c6d018d5c3214942608d69221514c6ae50bb91203b068c6ce01c3a810775420c14455b126352a3c8b2463680c6ae190a4a13046b4910a8a6357285dc8901d834636700e1d4083baa1060a22ad8931a951e459231b4063570c8525098235a48854531ab942ee4480ec1a31b38070ea041dd5083051156c498d4a8f22c918da031ab86429284c11ad2442a298d5ca1772240760d18d9c03875020eea8418288ab624c6a54791648c6d018d5c3214942608d69221514c6ae50bb91203b068c6ce01c3a810775420c14455b126352a3c8b2463680c6ae190a4a13046b4910a8a6357285dc8901d834636700e1d4083baa1060a22ad8931a951e459231b4063570c85250039b6a960088b4c1e0081bf4674063d83bf3045ccf42f02e1b5b45c23a52d0e41500bde340000000000045c078d804cd484b40459df2f60199f30f780e17c218807c23e13a06194658d02641500f8141f9d4f40a97e4dba059839c7f03fb1ef9201a6b8ef9c0dcac335c073cd495d03cc8677302371afd4412cbd635e07e851b50042aed2c882fda813bc188e260480a9a30bd00564e048902c1f73ad41691da7c00b955171c070fb6da28311acdddc19188483a0cdfde2d2069b2361783642ce1281e4e8dbb20f790428807e86c8cd040f77fad4214f83ed011056e5ce008bdb9bf80b60721e809b245fae070ff8f0a04d332a5c8322dc227826480aa841672212440d10f1103079970963046ae64da224b128d4212fec289c09d61a463c51b987af22a2db129515a2e9ef70b18c72c585b58546d02f0bfe96317faac0440c5bae825465e3488b634910177f1b29bbb080e12dc135874b5d8a6c3caae9a051f8ea79679029ae7bc483f1bf6e2435a8e7b722758ebee9197e49d989031c42d449c91fd2125df1d1339365aa87889f2341e2051efae4122a10553da95a9205af8b256c54a05c006df9f2f6e110e0988c65a164cb45e28a8698cdc8aa005992521809be621e008ca9176e06a4237330498fe63c8306c05d8c255366bc815f98ca540cd1bcd1e077ac95e6845b16056e2435f79f312bdf67b189b9d2fb4450b2079ec29a282973155eaaa9c8af8fbf57c5a5bf41e02e905e92417bcd85d40c3636074464db533e0341b4a3ea1af18b15b0df6954d3c73e65c08c3c51f35091f6e13658100ad64f3483424c830431056715223bc13239183d5fa648f5f52eb6497f1dee425b2580ae1356b246249ebcd0bbc51a08140029fb00de2159ace1f48b1ee1fbb85bbbdcfaa2f6b33d09988879f758cb301c87a6979a32170060aac78809f6027a808f03250e06b2c67d004a367b5d830a911a88257ef4caa160f24ba90cdf3245807806b0ed845ee7f15e244cb858912c96621309bf960a5050e7b55c029b7bdcfc156b544bb8afe83f2b05a8e86dac2ea9a7c9a17c98c8ce8c3d9924046516ec3e634354d5141b02baef18e0350fb10742b31d683c66107aa1f7035550101a7d35d883795131043442820a22522bec8118fbcb89c8fb43e83c49967b04925c593085935f5308cc9f0b18cf851c8072162a114af1e95a4e307a8b24293df85be690b742f80f07431895227b18cb9d6f67c69b12f4fc) (i-0) else
  entry 38 0x655a959b25af3591af46ae0082281a89f9dee769d6c0e971a983fce9e6e6f27a019c76b563f10000000001015b451d143ea80fca914c4937794658040c111f43c85eb498069a5e130972029d4ec2b41a6d427a79b0052cc77961953fb975905ae639a9ed796cf6eb5617dac05f180a18304665f57552e9b53ffc04173797ba5200000000003edebfef0107c0c9a94448c6fb19d180b7df53475eab34ad24731aded4bb1df8fd137edff15c4fded34bcd4aef125b554feb51e7d6c9961890618dfc325582d2dd80d670119eeddacb5aff9b6eae2fc6b40000000003edebfef0108cb5b5984480b334ad180b7df53475eab34ad24731aded4b9dcaae193820b6f95502566fef54aef125b554feb51e7d6ca0c3d13617fb0289182d2dd80d670119eeddad335e9ef6eac086e440000000003f173e4c4500aafea534184f0f0150cd2e7334446e22e3151a59697b6495c7b09892c84c2ba34d5142be8d3f293fbf95407dc903d62321cffd58d928c78578e261a275fff12914999433ed026b65b478d5b99252dfe0000000000fb3e879d33fd4781b7502fc9d4a9428e82dcb910580ce4545ef2dff312310a54244ada98a99134df9fb984f243786fd497575ec158f87719d572c0cb3ea60b95b71299136f7c515ed740382d918af004f67bf182d61ac538fab36c67fa31300000000003ecfa1e74cff51e06dd40d6c6c2a10a690d571441603391518097d8d648a9232ca52b6a62a644d37e7ee613d10e0a79525d5d7b0563e1dadd15cb032cfa982ed2f160644dbdf1457b5d00e0b64648a89ad9f7eb5d796b12ca5d4db1a863bc80000000000ec9ba37973c4668eab0f6786afb33f4246522d03c6a91ec3f51f50570fe65b97523fdbbd9551002008dbc40583eaefd026daca3f40da65c46904d656585419003489107352fedb42479c15ad0b331a69243233c64110ec7ebac8442cb0fbd511585344d44a0ece90913d66d6fe4570848de9173bc02e645ce2f5af1191f6269546cd69e7651ce93702c47d70e74812037a30c5489229757d24aeac16049d1c2b0f5285c44e5b4a5c4251c8fb0ebe1bc41d43e1f21129f2489b47ee439c752a1680bfc4d070059b13d72a5bee50032448cd4291333fd515cd152514806de2b252b018c9454e2339e85542d26bec154953dca956021e07753aa7f2d8f4f4ccc0135404fce620508a4555354555c216b522623bcd54c23d9f1753ef824659526f604235595be080159746b1aa5727fba23160da5901b5a30a0fed16aea6025b5556f4505d56439e59956340fd5055ae5fc505577d50e7b5616411836594ac1d2b968f7f55b05b5e8c6ca1734b63b1f618139d39599eff51d569b567396c0000000003acf0bd4d0efafcff8f3d37ae7dd0fa2f683574028c3d8fcfae23ff4f3ef5fb445cfcb410e643f6ce94900feac3ba613ff30a36b500f00a26740a00ce8f903941d217414ce387d906795202d421faa513109e0b91dd43041fec090df894cab43dd5adc7510dc0cba9449bb9447513c844652456133b08d150348f0e45c4c07e1518d9da39546b635a8351d186adc347770bcf09200357059489f7bcbad25725c48249afac07e9283ea75213a02bfc6f8f9682662e42637f998115873fafb4852fb6e812c356659b4e259d146540cb6985d50d7a5913546fcdcd2c5268efb9c54c2832b7f53b4352a0952e5a6b935561d2c59d59738598e4f74d8a68d3e73e2a5e505bdbfbc9437cc931851c65653994ad40eb4553a7d48ee5527e4e5f955849cf1f159473e2395779c8de01617136e7e5979c8faf169a8575ff5b6bb5f8957225659845d002b1ecd77435debd5ec848b8497f8113ca2609927c9ad87048e929628e8b99d18e3f12f8e64a40644dd9ece87ae669d5691489abcbdd3de0000000000eb3c2f5343bebf3fe3cf4deb9f743e97b1b1b900c82b76d3eb5374e44fbcd8479c3f3471ef18fe077a4fa3fb10e3540ffdf0b320404bdf23d902869340540f28de84505323e64841aa087ad108b2f2fff4293c6f7a50c098122c438d092f050f756b71d4437032ea51274b497b44f21119491584cec23453dd4886d16a0a49d1462f277fb11aafcdda4473a0200d51df1e27d6480db4074d22976ae6b4975ba19c12701371164a0e394f40e6a7c38d83eca38671d0835c4efa459bb9dc7921fa5c0ed4b0d59966d3896745195032da6175435e9644d51bf3734b149a3bee71530a0cadfd4ed0d4a8254b969ae4d558e4d746565ce134d53dd3629a34f9cf8a97941761675e50de28e02547201917a52b50356b54e9f523b954a15069355619762615651cf6a0d5dee49ae8585e1b181565ee6b5485a8770cda16daed7e255c89598f257400ac7b35dd2bbb8717b28c30085fe231b92d82649eb3a61c123a4a58a3a2e6746391c12e4192901913767b3a1eb99a755a45226af31096b80000000000000000000d7bb84b3f36f90470e4e0dcc39293997436bf4ed5eb29b33d1e4bcea4f4d0c74cc3d9d0d4840f7657b7ac3e384a2578fad1db1713ed96f9aa8fd5ecc4e53fc86b27cd013c2325240674b9ba502cd1826e41215b98c5061753b4441f1b8f53508040178642833be32d0bc7e34e6351a97ea08e0c886d0e3adb9fa69cf7e037e53413e5be1e912fd0001945fb0a7e591f79d4e14495a8019392791e86ac4a7d1433b52c53726264b9ac871e52ff69e3e94c9cfe188d353843c954df000d58d3a511919c4f551b9b794082dcb7050dfe3885d473645551528dc0b8c54e7ed885d4bbdd3c2bd31424b1b94cfb761d313753f8c1d4eb29f2f893e6042bcd506397e191455aaaf74524c139db94ddf1ad7354809749495949b79184f4cfd951d3d3c8167c4fde95b4bd414c9455250e57b3a49456b2ad6c521c997fc54b65d433e53c0705ec952649fad055a34e86a55b0d2d3795820cdcc696c8e870e85f5b99d2f987f49ca346522e65c9c0000000000000000000d56c73e8a365f75df78de5ebbea838f2865ba8eaf94f6f33c9de50224f329fd3363d2ff2e45cf5e891a1b3dee49c3d0f94aa8d073e5bb553f4fb36340e33f401d95e4fef3ed13840186a596901c73adb140d48c48f104e1ee67e419ba798c50594a770141d81c2a3d0919c9da442be35dd1d0d391d63e37d19fec8cecbeaf05c3ea0394859093fa7ce8448e19759119ecbffa9483bbdd2192807fad474a8c4bafe92c9697e714be40fcc1d2e972fc164c2e4b1d3933a7e5b434d9341864d39b16f8d34f00e7171d3f3e3be6a50bf69eeb9466357390529f870fb14df5e4fe94beec34afd32b36413d4d71ae2fe1396f43b704f47c37715417342ca25152b10211492ae05c8535b536059527d1402955c55e59255bfed58415898ed4f45666c801405ad90a51b5709cf2ec35cd7f8661d77fd329e95ef7b83f5180c92764e60ec69454588809be0e633ad36dc1906fe34ec6532ef015598369343867f6baa899a3a62700b69d68bd48dab2d74e2d000000000000000000035c9bbf59cdb3d8ead637f317a0e4e5002c8d83ade54e7a4f262757e53ccbcd85a0f4bfcb9173d7a24686cf7b9270f43e52aa43c4f9174b9183eb73ca608fcd15717d3fbb2182850061a965a4071ceb6c503523123c41387b99f9066e9e6314179d42b79077fc9bac425cd59de90b4c2f08b435569c9ecdfd0ff3e83b47427e90fac919170420876d815123865d64467b2ffea520eef74864a01feb51d2a376d83c4b273863752f903f3074ba80209853178399584d0cb4142936d8a249c4e707c9f6d3d01742284ff5a55ce143aeee51851a59563f94afb54992537ee30aad2fbb0db064cacd8ef4d35cd2bace4e5bd0edc13d1f5d1ae505cd10ead454ac40845259fe709d4d742a0bf549f3ffca957182437857017c6941626aed3cc599b2005016b642946d5c2919ce91735fe19875dff4ca7a57be686032603249d93983b1a4c18622026f8398ceb4db70641bf87e2d94cbbc055660da4d0e19fdaeaa2668e989e42da75a30c4e6acb5cdc880000000000000000000c52a14ac63235483844cce4d07523460645f18d6d862fc1370db02008c37cb2b97315582b388c74a01beb323bbb61c8cb3209bd52fa2c38648c4a11d4503234640c38d1e954f25363b87e314e150dc45c3a95e99be0f368ad6bd52b14cb44505ad56b23598cd3844571ffa6d315feeb4606d90028bb340000000000c663826f632a7a9b004cf3b60dd33527a67c90db2df30b7380064fd08e4de0011d3a68344378c0cc6ec60375777d370fcdf41b7b44b62f21492192b99164c9ed1a4a91f5150e3c4f851899352a45b367c4ce98b7c8539836aa0b506e1072414546e59c453c35c4781553b6ef4857159281e5643d25e375b53e8994177d4d9d4f610775e974000000000313b2d09f0c91ab3e83336bcd3df8d322eb0fd368978eb68df82aaef93918a93828e808743333bb46aa198d739ce9db3daf2d8709124f84f2f4824020da13217bd6eb4870c8aa89424e7096058d362d465791888f6e6174f3c309906195f83653528555d9c054929467fb20ee39a52f109796a30e65ccdaa944f5ca6b79f24d69ae00dfc64000000000000000000031b8ec13dcca5ada0c933ade883bcd3f5fb5b43678105bfcdf82aaef93918a93828e88f9d7082ecf5f1f3cd81f229ad3df9116419121d752e2484c79fef9329d175a04870c8a435424e709605901485e8d79d4a9dc76174f4bfa5906195f8365729c61dd9c054929467fb20ee39a5375b4866a30e65ccdaa94f279b6b79f2cf69af08cd34400000000018ed948c6b6ff27901ddfbca3af0500000000018e89ceb006fe385da95fb854be91000000000181910eaaa6d3982d83de9fcd21e00000000001874a2be4b6d34550e55e9db99ed300000000017f4ed5aaf6abbf1b3bdd8abba36900000000015adcc8b8b5fd32c72f9ab0b3ae1f762b2c0fac00000000053d37e23196f6f4d81a689a5a7985ce7029b8d000000000152ef745085e4d42aa51a2036dd3471f8ff9f340000000005652bab431799b8dd7c68a18cb321c841f0d44000000000128e6aed45506c2ce39d57ae4ec345dbf60b2119b14a6e456fe548b2a40000000000000000001288712723505323593557f2fdc865de3607ee19bb46445d6e3ff5ad40000000000000000000131bf81b075013ebccc557c4abef55c381613c99284ed0a96c98afd794000000000000000000131b309d57501c2aaa01588b77cde5c75b2d3098fe22658c6ad06e7e700000000000000000000fe8aafef741003eb835022e6365346201d2d51154584b3848482b30fd34ca1d9cc522a8a1a11666f96cf46236c7a98da7abf71e400000000000000000003fe6e6849d0558de35b40eb669efd1a9d49fd245fadbe6ed252a6b6a34ef72c14614daca028e599be5b3d188db1ea6369eafdc7900000000000000000000fed56b24241346b8175030c8e3f1468abb95511795cc05949364551113c9e4bf5a53ae4b521968f04c16c61a20469c59fedf6c3500000000000000000003a44d7d698edcede8203fe54df1e508d4586c846f703e0a138bfeaa84549a91028d6b31cc01e62b9c621b9a0b806b1000000000000000000003a82db0778ef1d57bb3406e1b03ad0b7ff0b2a48b7e479bd40ca1f1a8549a91028d6b31cc01e62b9c621b9a0b806b1000000000000000000003a71116d80eedbbb7103d0b8e43990afc8742342ce7d3d352304437db5090aaefe158eee391f5b74c82d4d876da9bde6614a9537c00000000035a9d5e458e087b21a73cf361970cfd5d42de54622c4b58534bf3569e54fe8b8e296e67407ac629b38f6bd9fcad977a0000000000d78be488a38735732d8f6a8bef48407f3225791f5ce779e4d2fcd5a7953fa2e38a5b99d01eb18a6ce3daf67f2b65de800000000035be536788e14858daa3da775ea890216c16df47f145f491429c511825769086f0572a70a6ce61ecfecc3996d969d440000000000bd1d152533009a855c0c3c0aa5ca30aa81ab08cb0c12431340d5638e4d96034f332eac4a5e58b978d01102e696d1da0b9d38b4da2e8327ba14ba42e7a312ea015fff8bac19d10a2ebec38f98bb4e1a1162ee9617a94bc002f4eb2f18b53bf8bb59c9e762eea6a0120bbfc0caac2f16a314fcbcc16f6f53bb26cc5e4efce4bd653c1cf05524f18aab0283c9a4fbb74f32c6914d3d131c5300f55589df13d8b549078f753fc7443e1f7debbcf9a44047e3eb408eef8fbdba58ac3f54263014feab638ae400b30680501a11bf7e40c8af085d04dd7298e41a3e28c65083c098b942ce4334b90cf50784b43a8b85ad1108b776bf44a2b7be111488e382545ba862eb118fa8d57946da2af37d1e6f98e7141a7e036d50893ec57a42b2af3cfd0d4b3071543a3ebd94110c4a3eda44536af081132a1d0ec455603413d1707ff9a3466ae6836d1bb751c4447de005c65226abd20a493a5d3ecd27dce36a74ae738bcb52e7202c9e4d1afbba713a398a45f4f222abed94272ff20956b35c98b9749a139c461e1c24f700000000002ff896f234c39e7742e30c0550890c7505532f33189abd78d257c495036ca225be4dc00d7be73727fce858dd9822210379c66c54cdf4ddb3e3380c834850e11e427083888bd0780e32f9cb6e39111211f8e57ec869539ab61d0e4e7f76100f3a59acbe4ceae53634d3b18ac9198ee1a6e2243bf584b834f1fd423dc3cc019cc30f3c7f787a3d2963ea6cf5b6200533da7c421e4f7c045c143e3e0d1bdcfa1f1b9b83ec439e518fc53e340e3f6760e708ff3e9827040222d612101f1e70ac40e0f5bb710517e6563 (i-1024) else
  if i < 3072 then entry 38 0x6a9ca516a9c473246e371951fc699c8dd0bf46740443fd91d297794467666247569dca6923b871cb7fcec1c6aa1f0fc71d42311b9c9e49f81e7594e73179d5735450075e500ae7de84bd0a4a7d7a99c7e1fdc8f6e650000000000000000000000000000126abb876b4af07244358036e72d564dfcf6735939744d1d64cfcd81e5937f35bca64d73ace69934d0202064d75aa2dd95b2ab59565569c3a9195926da4265569bcb8595c2c3903656eabfee195cad225c657ec306959a7414f6a66847fc4799a53b037c668d92116d9a3ec9fc2667f5d1da59ac37cb7b66c228fc699ad7e116a66d04fe2319bb95ed1866d1c0eb9d9b6727db566e831e5c99bf2290e466f8793359a0f3757c4682c52ea21a006439d2680161c375a02234d3b67faafdd059fda568c767fcef10e9a08c34a5868284a8c41a08013e44682a59e191a0b53c5b7684a273329a5582eede694c9d9b1da51dea618696cb01b59aa0b988346a5c4938f9a87fe72e16cec63f9a1c44e4f7ea71c21d76adcf65c62e4747cf8a111d9b0b92f47719d1be75c56d9161b71390814ddc5a871735721ec9085dd4a51ed7174ee93d1c5d612f82b279923e3ec5f333808ed7e9fdc53e0000000000000000000000000000049ba9edfd12c14c86d5600db9cb5594bb1ff8f651485eb6d947b0462f650e86c1ed948bdbd81650c6d23ed942fc3ba7658d43e6a195d3fcce96580faf241964c65a5a658a972831961c26baa6587b995f996464b42e66eb614bc59b4b6c7ac66c2223bc99b6a29bd666bdc1daf99b2f9164d671305e10d9c858dca6671300215d9ca0033876706c36a859c7dab205674618f9f19cb790b36671d1b841d9cd1156d56863915819a156f466c684992d6e1a1a2ec82b684fee04c5a08846813683dbfd5ada112a4871688cd18ea9a13bbde01685b4e1d01a1e91a99668747c4efda213db28b69560bbb79a532766c769498cb871a5b2c06d66a82e620d1a97124e3e6a1ff9cb85b3b18fe68711391ecedc70875dab73d9718b91d1f3e2a2a766c2e4bd1dc6746f9d715b64586dc4ece46b5716c4e8b49c87b24217752947b5c5d3ba4f4717584bdd801e63fbd2697ccce023b5fa75ebe61000000000000000000043686ece3c0000000004ade3dc72d49a3189cc52f51502e153b23c81b57389848dd5e9c0714f585365ef99630ce382659452f3a2166a978ffb5a2bcb25196a9cc94795b0e67f5596e9e36f4e5c24a927596d42f42a35c2192214d71e996a6a5d44274b4978169569a5e6f9c32c97a8306d315f1b7180857dfad28325fdf21416580c6a82cc6094effb7983cec62b361958f3e79878d55aa9617253203d878808c4c6253d385798a8817ef96355dcc9398f769a688640d827115922e23e9f6503dbc45595c317516662f36882d9939cf00e66f1845e119dc6e4e8a67f694e84daaaf82e5f6bb083ba91b38a2042c6d9d3b6a8dbb08306e770816e0529c53a093a872cf50a321cf245a816751efcdcc9b04839ce76cd9c1df61b75451a186ef38b7a05bf63f265c70f0c6b29dc94840e41762563e245e578824367f994fbe50000000000000000000109ec5c51043bd27e8291ad433f604e845f51993ad5c192b4fa7e9a151438a40c22532b2ba2495a4407f6f57066dcf795f37f1c37581f40dac162f77e1b559299c058d669aa856b5a5ed45e1d6b131d240599b401c5968bc414095adc19c1216e34c51cd5c04e3008973ca038655c66813a21736fe16e55d3de8e2cd76d33c1df5de48945bd78ecec7ce5edef374797c96cdbb65f930cb6d17fdb47863606a44abe983f25440a614bfee58d87a22c58f6250ee70318b8dd291c64408755b993014775d65050e6e2597105a1f86589a1d71598d29838666ae5cb3f59c9edc123649c32fe81b0684a9f66d30ccaeadb5870357d6f19a17541c1437d331717cf36fc1cd0d9e61a7402961dc9d6a0972d86c056e7a15b34188c146dcea4faf5bbabd3e6e6fdb198a7dc3b65bcc272428d27e1d7dee888d7901340931eabdbb1e30000000000000000000428674e67d0f400c9df46e76141ad3a117d4664eb2ad83b93ea2802a851361e12a9520c7fcb556c1eaaaf95da59cb1f57c158919160b5554df58b0435bb164b0894d95998e454e168c6a39f95ab3376f3567a83a5e25a8b57c1496bbc5dc2e5bb3a1e53171dd809dd5d0389fbad751d1e5ab5dc3a352e178365f9735e8bab46b57b185f7cf5f49b471757f2aa35ea6051b88b89821f286fb603ea98a1d81f263a55610d8cada185181da4a61faa6e1258a8854cb062f4a7616591021d56e64c25274c5941433ba365c416994596b227f28663b6cc1919a681a55e67498ddce19270cbfa06c1a12a7d9b4c332bab6d61c0d5f5bc6685d507050df4cc5c5f3cdbf07345a0603dd00a5877275a825cb61b015a037c6cd0623051b73a93ebd6eeaf56915bf6c6629f70ed96f309c90a349f875f7ba2235e404d024c7aaf6ec78c00000000000000000000000000000000000001230e6e8364cf1d807d13afcef9d04ce6cb12bd361628ee14e36e62d353c0a43d215001b8f94145e4c976851878f4ced463afd11b51ba7fb9c5480798c9c526f5180d54afe2afca53177a4af14dfee4cd15442c28eb55268c9143555f36f7b95694b847955e42ecca158d7890be528a0cee6d4a3d1e3cb528a36f4394a8d7c15452a47ee05d4ab973d7252be555d6d4ae10a79d52cb687d354b1ffca2252d987246d4b6e96eb752f4313d6d4c89c5c7f53534ec80d4d5b8fd9753912f72414e757eb3153c6ce2a814f6d1232a53db873c21515214661545b71b6895236abc5854b235c559534c8035754f997994954d2f38625551ef36015636cbb545610179e1159620073c566e1d0a0d5af1831444c863e2f0d52ce96099558bfab82d5a2db800f579da6dc59621126e50564ee6265d5b6ad4be85796b62f4d61c5458b858aff3b2496874530d95ac57ba2e56e6d7632f5cd3dce2d576cdf878e5f08482ff9815b2c0b063ddf201c1a3deb74e86ca2a3f51800000000000000000000000000000000000001230e6e8364cf1d807d13afcef9d04cceb5c25935c1757fc4e306553813bbbbcecd4fd27d2bad470bbf53951c13f70014756219015204a7b595493c0e14952c2f3afe94c5477f4b53598f16994f7d844d75425a6cefd51ddaad5754fd696471557b7588555cf0e4f3959bbabacd56fd830d395cc319d8c575ac76f095f009faa058016a1145612779aca58c7570ab963e7a0d82594dbf55fd67021f7c55a1be8ee296a4279e0c5ae7e4aaf96d56a09a85bb9521ba17001a2d035c9c6eea6973c282fe35d786e0f5177d2c6ce55e8e685fb17b9665a725f213e00c97f670fcb960493e2859830bac0f161560b440987943ed4862b50eec558d6b47f505520e3abb17145ae89064870ca075995ecbdce67a81a5389a33e103676a345eceddadc2966696ca4ed2c15b8156623464558c0f09949120d7d66225de61d9bdf635186801d38ad9a2ee297aa69e91710d1aafc847ce6bc2ceededb344bd3a86e2b4e20c9bd5221d6671da5f3c65df30cd52b7acce100f80000000000000000000000000000407ad904791721ac80748eb9d579927b4d51ba4a8720e93d31376f7744dfff61ccd4072d7afe51ecda28dd42ae7617751c4f24b954875319e75259f5fd7d4b5e708ff5329ee6b594dc6c707c53f99cb6255184d2719549c015e2d54b4da94c55a57ca29958ee199cd56ce75b7095cf2226575806e1b2495d52ce8cc5792f92c995ff32b821585bb144fd62911a11e58f4478ed1660d5888e59a3f878616803bdf135a8598886d6b3cf6d575b2bb3b2b56edc6f4545bf4d383b57210ce0c55cf019bcb975a6282715dca34cc457a02135325ef169e1c57db36d2745ff06f8ce981707ed0d61114fbc2586c98bdb861695bdf71888593d3062b117e8f58da64c46f54379909b57617ff08a6581ebe4fd9a39031f167dc140671a38c82a016a29bb3ba18af5eb48563d8639c4992280aed8655d7bcb6d9836b031c66ed86f3c59fbe5a79a68df049901a6dd0fa576ad48d7129af06f1c866ccfb49aa1b786b9aba6ed4e21b31bfff60c0f728b6de51dd2a58672876ed4faeb40000000000000000000f4ff971aa42b10e2831294dff4a44a414def7d2f075de424c9a051a7534f5cbc034eef28009944871baa751f52c97214a308f2b352e91ec70d4cebbf3f1539805273d5012c02a4546d131cc95344504aa556c4a772157514736d552d0115d557037114456592242b55bafa1932575f8d50b5604c36baa58a39ec4d1647ab259e59517143b16699ac3475a2e8ac5c169c9c71905ae37851716d301f4795bc143d85d70d4060b85cadd23e917285a6fa45cf275761976588102b5df445c6f17a9d5f9635f17c676797c0f1e1ec5fb9511edd81f6e6e5660f238592585db3ed4561bd004021886956a4462a88c2a7d8d6f9f83955a629ce597ab19762465c58990b59bf68927e682f161c15a4a5b8efd6a6c53a5518af5eb48563da60e281922805c79655f7f3a09983ec5a5366ed86f3c59fc68fd1468df049901a6dd0fa576ad48d7129af0f621e56ccfb49aa1b786b9aba6ed4e21b31bfff6031d728b6de51dd35e24d3576ed502b6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ef3dd7ae89bea21eb4000000000695895ea31f6a6d03d6848733d2fa26f5e8aa20000000001a3cdf627d7d6ec144a2108b4ebd689be5be33000000000066887dec2da1e2c1b8f793fea36721503503f389bfc8db4c00000000060d7f6a4bd9d884f0b5685bfb8dfde0846d41481190e1d1618f6bce1b000000000181e9f078f62f9a7b5dd9bd1a115489c023f251df38d55dd80c5548382176142ff300000000000000000000000000001deddb6f397c3df3ad120db6cdfac8741ae95f80000000005ba65210197e982562980bed1326de298a7b9979d2d2f319f7d9ca9df807f05541c0000000005a7feba08573b0d8a5563b25e63ce20c26cc417305a98c31e6d8549d97db5a32c4a00f1684d900000000000000000005785270705a3b487f946ef7fb7619b3a6657a472b364c809e38f8688d7eae98656209ad785ba000000000000000000059215521bdafb4a92c671458953e1b34142b4970e4e8cba5d4473da5478ce1a625dec6f6c8f60000000000000000000644aff883db02aaf3636fd4ae22d9b2b589b1870c9fc46b1d3e2e966478af03731debe105b9f0000000000000000000523b4523195d43b29335963ba3e19840448e906922925bc5b39fd16617737646e81f7ca4dd85000000000000000000000000000014c8c90a9a574bf0ee396d5b77bf35bf98151ad770c9b4c36827f7a929ba79bc75a6c8dfab16dc8d13b6c67cfb4bbb2400000000000000000014099042b7530cd1022d5acb35ad75b68e593496fd57305d5e0a0c5f05a1d1fc37c6eeec56375b2d45d7127247df7f35d87263de90000000000000000000497b2b453135638508b526e1d2bc94a032540e526fef2c0d4a69ca673529dc610fd4a95d6da152aecb02cd4b3911ffa52c9262d854bbb3914a52ed1a8a494c6b10f055334c3e6514d4e8d6da534e7fc6f54e295a24953a24ceb854f59823df54b820881153346846d54e3b7518553e84144054ff4acb495412b2600550b677bc5545770d7c552061fc45550e46e0f5551afd3295593d2d3955788bf085563d5534855958c2fa156c4c3b9a55d1d1c10158282f75156069f251d58c37b2d2564ae752e159fb17a1356a24dc4915ad656c3056f9c8c44d5b792e8a4571eab10e55ce9ac839575d26e2455e192c65157ba5aaf115f80dd8f15811a2d69960def317e58961812e962b797bcb5928fa90516590e5b9859dcd9936d9063236d8642836c62991289963f645a2067a592002006464a0868df592a216c6664e756fc5d94d13e894659289bfd1983ee54b065a221646d94f2b215e64deaa44f5922bdc96164418bf9959047b51cc63fa4c066d903d5f0bc6460fd9d31945154a766b60c694d9a9fe2078969d2b2c8bda62f176446a1bf7858dcb3ff0e0079ae7f55b4000000000000000000123ddf96974af027bd31391e371094e7665c0413a0dc9f2c4e93dd7c8d3a97698ad4ecf175be53b9e5da2d4f057ac6093ca0192264f500c81413d9f15ba54f9bbe7e993f083261a50023553594fcb9bb1753fceeb9855029b1db8541945bf9150afe8772542d0c7425511a6c68a5466089e4d51cd22799547237df61527d8b99954bc3e2a2153332842654f9ffbe815468d5d85554439a56d5c16cd541572b24080d5ca2e7ac0573e3afda15cfe61bf357447fc7b95d3ef924d5770b501a15e0370cd357ab63b5995f1032b1557b77db0d15f6db5c5757ee90076560755fcd4583e0b784d619f1b32f5882ebd2ad629dfb28a58d62601b96579206ae599880e861672044fe259dfe3b2a968729d1955a6b9eaedd6aef5ddcc5eb5f28021815df9dec64e43fb231941195eee6534e8d391954d79f1f65a57f9131982dc6334668e51a73598c0d232e65c247ddd59577c36396501c6eead92cc269556477f73e919165dca346465c3c66d92c5bc1e9 (i-2048) else
  entry 38 0x68a82b2d11a80db08cc6b797094d9b423467716eb76176f5c22b8ac0972840c0875c4f6d3f3c6868fcecf9aebcc3d9a6de4e15599c4dbe460074bdcc9fb1d5b7a9eda799a79f051eba401d2a7bcbee8175f38fd000f7c979f1141f36a115d57db6df9f71f81dfec647ed242f8f9fc95e8db87fcb50858e024f82aa57f9a65bd3e01df13ad680cb70f8f606195144b823961e44a095a20cdc83200c0b360be4d422b831ebbda6e0f803e79b847820ca4e142f2fb62851dd22522148cedf5a85ca8e59e9a695cc4416fdbd548b1dbdd93d427a96935b3df15544aca7e0f66d7c9fd2e4d8c480ea3b7a8de5a900fc27a22629c6ded66fb3237c78267841f45bc1b657e6a23ea39fd12bd834806b07a3520762e731e833c400a5212d6c6041862fe65922255f4fe1489bda7302626fa0a8d789be1a075e27064db128ae580cee00000000007bcbce43c5f21d0e354809f0f10460722a27cd80ad7e41e601bed5ec183516ea96a7cef1567ea2ae7e3a9e9a8b3cee9a692e25666454402eb99584524bb65fe20031d9abd242d8c000000000799616a181fd067292b7d12aa27ddfc0bec9caa0976b4f6e8c62ff9909f55484cf67ea0249bc8f9c76c9ea4ffab6b33968f527020000000000799616a181fd067292b7d12aa27ddfc0be7ed6a0976b4f6e8d1a5c75b9f55484cf67ea0249bc8f9c76c9ea4fed1d70f968f5270200000000007853a18cb1e46b0a43a7cca6508060111d77cb7ededd5482494297d479307f507fa4a9b44269908fed990626fa76ab389c14325d2362cedbdb8fd98858f649eaf63c10000000001d53acaf5a76f55a4ea9e5571099a7e31753d5626f2996718f7fea465a406e66f828f822a62923b2909d4a8f3e44fe9226fac57778a0ea30eda30ff949bb8eab940348000000000749479b449dcbf802ca783f9e43d9ec0f2bfd48619a9f36a26fc3ebff89bf2571ba26ff9f26c859897ce32222555be489bf7529a226fb1512a89be0cc48a27015a8f78b089f007c0000000005e45c856edb25124bc474831cc161d6f187a1f856e101cb61891a23c9860dda0fb2227299eaf89bd1d2df226f71887a837ca0b65a19ff8ad3189be7e554e26f5bfd9989bdfaa64e26fa25774000000000163cd095256da0e7f779d20c6bbd375bc61e87e15b84072d8624688f261a23c24a489bd1d2df226f71887a89be46928614916056286b9a5765e26f9f955389bd6ff66626f7ea99389be895dd0000000000000000000000000000000000000000000000000000000001832f7d3f663215b3a5da94512e0f6a4b0327f5a91b550e86a44bf02a1a912f9fd46a46d54151a9345e7466c863bc141b1fc68f6d6c7adc269db1f3ea4876c816c7a8db2377ff3f7050ebf3a5c15ec6cf970606560f9c1af02e6f70777d8315c21d892517099f45c2dc2c3f25a970cd1e6989c3aed1e8b73f88fc8a1cf4370e4273aaceb971ce142c4387363979ae9cd00c034f731f428669cc07ebc1074292f1389cfcdf888073bfa27f9dce31186b37358e9d211ccb66e11b7338503f19cc4cbcc8f72f482da2dcb6d2134c72cdfc5975cfa449bc573b6f8719dce38e8c7b7374661bd1ce32deeb071e804f975cc9b17d067572cc4b9ddb0de0a1f78b7acf14deaecbd7ce74f4c3bf21d8ae3d9317dbfa6add1eca4fc1b67c7aa11696073e3a8d1887dd0ec4627017582a8e07bfbad4000000000000000000000000000000000000015c1436e5258a5d9bf4969984e27d5c49184e099a7d0e8ea68a4461401ab36d33ba6d1f6b631dbe77d977f70c214f81dc4d361119755f132c01d6450f15b75ae7185a5d777106bd76141a0cfdd9a64284a79586914dde52ab7e8079523488f1e5b49a3657974135d71e607dae2a7998fd3bf1e6e5fbf3579c0e0170de7bc56a9e8012d57ab9ff63b43617fa4b05af5fde84a0e67f2ef993c9fc5baded47ee3e12919fa484bcae7fae3bf151fdf9253387f0ab789cdfa9dbc3917e1d10b81df6f293bd77cabed2a25f147243157bf796923dee971986c7b5d72fe45f68aae2517d190aa305e4b186d1e7cff4314edf2537f96f7d4d9cf801f91c412558095c150da0642e788f838d63f712136b7451b7cd6c3c501f55dc3a018022245ce203e4b298a815de4119e11f18effe863f71e1d220afb6efb89bdc930de26fec282b0000000000000000000000000000000000000050becfaff145aa24ce0527e86ff894e906e39654d9fe56e158a4041d35f0b263edd847da4ea76353a9efd996bfa1a7368372b9be9abbab28eb6de0b39a25ce408963c73c76137a1cfb67a172743975780dd1ea7646074ab0c6bc5da4fb90cc76b5e3a811dac2d145b76dec85b59db9fd8bfa76f87115a1dc47f2ddc7737bba891dd34d066e779ebfade1fa0cb46ed7e7127c87df83fb374c7de2780139f6fdafdbc7da6d25815f50dc3a3c7d19575129f7e1375d97da017988df5637fee07cf87a15edf2b1c8b187c2ee30731f0f8d9f597bdfc588f9ee0d2bdf37b2c1097f9eb6925a287bf0bda05dedd2fa0897afec9bd3db9e8c516a782d5d7f11ece8ea47b7c2e24d359fc129a35f7fd8aadaaa059c1ca1f82ca335201eff5cabcd7ca64fd15dface1dc927f3ed5056e0755d8ddc8227aefec215d125765874c7e0e86257a8328589bd639ee00000000000000000000000000000000000000142fb3ebfc516a89338149fa1bfe253a41b8e595367f95b8562901074d6917c47c45af75681616ec0ca0ae5c77e9fe197520171755e26b8ce617c60d482b618f5b04d190e5fd689671c030b09a8f94be7e6d14efed2db61dbbfd07693ee4331dad78ea0476b0b46311db7b2210e76e7f64ad9dbe1c4568771443007ddcdeeea24774d34b825de7afeb787f80de2825fcdb5a3367eefbcb421fb3909bc67e68aa0a15f82d801177dbd88352df66198b827df84dd765f6805cd487d58dffb81f3e1e857b7cad04cc81f0bb8c1cc7c3e367d65ef7f1623e7b834af7cdecb0425fe7ada4968a1efc2f68177b74be8225ec04788726e7a3145a9e57ed1bad7b6da07881f1ab931067f37ac1cf2004bec08881f12c0e8e0cb9be7727bfd72af35f2993f4577eb386f945fcfb5415b81d5763772089ebbfb08574495d961d31f83a1896125742626f58e7b800000000000000000000000000001414930379522705d30d4d24deead540b38432d54ac4adbd5605e5af915eaa9c53259d67c3c796b18e82295b75fc2cb575acc07265d5e068fad75a71d45c5db17534dd74f1eef315d713676d576a8b828a5debd377a578183218b5e40e5d10179e7b9d5d5e761f3b017a164fc9c5ebcbf5abd7b361041d5eee127fa57c8fc94525f332ae5c57dcfb1f0d5f4c0917fd7e5bbc57f5fa7c4446d7ee36587f5ffda7ccd980060a14160511a894d819d12bc560b878dad984b7b1cd16127fe079184d5aee8b617f4b37018a1f4f6d56283e4a5598a2da1f8e62d3cacd418b66d28cc63eb4c0bb58f846584d63e695e1399283364756030977b7197108521666f8b897098b65faf8064269c8001937e75bd9664e85da49b655f137768bd9856eda974184c36e06eeeeb5cc32e58e07d09bb6c5e056d13bb9000000000000000000000000000000000000005160ca82c53b82344bb4fd1043e994234d28495196c0ae35498eed18f53886038b9529e44b93560138d77562aa9580a5c8112e2056f6748dba5e9f5787d5832d126ab697503f535a6e0e51356a5ac754edaaab030756a1cebe025a95f6919f6b20682c91adbd312f46c00a4f955b230d84c06bfd359fb5b0485bc226c8a96e7e5b23c859e46d17506bf5a0f4468fe6821b94265a0b3c9d586808c8275d9f8364ce567d1caebd99ffe633e268231fa101a018d4d82682b4fdc69a1c635a1a68370c4049a0899834a6859cd81a5a21d84d1368d39f83f9a307e82d168f60feec9a51554ebc699396b62da72db98526a1865de65aac9ea413652da3eee99c2f9c597689ec04c71a789f49ac67b8443bbda2f3dee2d699af303d9aaee0f8546b753ab9f1b419873d76e678f0639be2e04ad87111214005cc4639c5076b506f60de379b347c7bee852815fef85e8c2000000000000000000000000000000000000005160ca82c53ae3d0d0e4f7777cd5941aa3a52f51372f7fe5490cd73b9536b278d55522cfe57c55772150d561c2a1f4e5c59ebdca96e9631d335e7a7d8a2582b8daa5663a1bbc1659c1d28b7f69260be219a82fec3e968e4feb565a6e5d44f56a5e1f4a05ad0c6b31e6c3326b29db4e64fbd96c12bb089db1d20fdc56d2d2d8c05b55fa30e36e15405ca9b99c396d46ec3bad671bdbdae8b36fdc4e7dbdbfebb256c70bf38c335c444a0c1371bf09bf3dca52c97f172f7f11f91cee4ae49f72672123b1cbe19f86573794bb649cffb503677476634ff5d4611206c75544e256dd78605a5c7649f37f659a10bf9df7246101c55d344808b07627e37ffddec4deaaa79437b0391ec2caaf68730b3c2465cf81d19a074be6b7cd9d83ec097677150f58e9e1531c1867978119b05ea2e062db7c1e154775fcb49d96e80bea356ee0909265e3842ad6f366191fa3d3e0000000000000000000000000000000000000055a021ab994a85a2a3c53cad7490d52bf5066955ef51077d5bc0890015a5f08ca717c9e13c25626118cbe1927141d4468183c5111a79747ebd6ab8231e7dadc831c9769bc9ce229aa87e17056ba024eda5b0628a29f6d281d0595b8e3fac036ce0ea1e7db466ca80f6d604bf965b88d76c706e7157dbb1bb4cf52326f9a2a9095bf66b550170ab5ce2adc31f22d10711a6487cdc77f80f46726b0accedcc49c60f5733e4f3fb9cffe2cfcb72d1ac6da1cd8f34d8173e2a8a389d227de77a7527e90b31d5133d0a375efede06dd9776e9be5c22696ac9a9e81727574d3b29239d41e9d5a27693826571e05cbb37479403082f5ebe6074077ccaea0b6df9e62f6f974be2e3785d87acc3c7781d3c96a9e5ac7747a7accb421f9efdcd979a7d57820be5fb372d18980c3b2328a0f277987885697927d61dfa5d7550000000000000000000000000000000000000055a021ab994bc3e3057541628853553edea061563a6aa0b15cf003a3d5acdb724757c9e13c25626118cbe1927141d4468183c5111a79747ebd6ab8231e7dadc831c9769e8ed7d41ab06539166bb9f409adb17adcff16d40ae82f1ba0f13c1e6c7819800db4b5a8b3a6d718c88e5b8cfa78826e80de0275bb86157216f933e5521bf9cc035970ba716c91c3806b1b6714c07ed71c79e00377729a89395dcd1423f0473d6a5e579d02ebceba730335f105ce7ae7c877411bbbe1dd26b90fb774ae535141d5318430175832ea0fdd84824e6a5d0ed2a139ac19d143074f4ed2c51d3517809176fc01428de1f61826579b19ab229ed9e34c0372e95145d9cf0a3637374fba64d19d972d3d0a781d3c96a9e5ac7747a7accb421f9efdcd979a7d57820be5fb40b579580bb1b8b320f277987885697927d61dfa5d75500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292ca7efd1a6a5b14ba69f2c284a1a2455685ee3fc858ab498d9ff947c0000000006f9d9cfd65caf0123e375709a27f1d732c8865a2933e6ff69737e5269a28c99a51e26f94926b8c3a36daa23b4b96da10000000001bb15e5bd572052a72f5d24069d8374c5847aca847a8838ca4f3cc2faa82a3f188e89bee3d0aa2d80a83a78de03589a80000000006a01d29561bb8dad81089be94bbd6346d350a889d791fc5226fdfbf2f8f5c93c36e50504718b0000000001b1f6db1ad704229af1e2a0ccc26e8f49d1247632cf10c3189beb7771e26f73a17289bf7586ce27043d8500000000001aadd166516c243d1aee14a84544389c0dbe5a62e7123aa689bf34ead226f21438089bf5632562703dd011000000000000000000000000000000000000007e0643a3be0bb87c5c589bfe05c3e26fa037bb89c091ae9e33347c05300000000019ce5ce9116a2330a995f1d67c2f184d9a3f97e167e04f258943a30ba6124efad62885f96ab8a26fcbd5b900000000016005f9f995bdd62628198a1e69bf68168eb855f622d270a7f573dc89e0a30e74c7856baa85d621aa6707c83c81e63761e15458fe89b4f735940000000000000000000000000000696ae4da01a38eee4b668e5f56379a8314663b77a8658e3de7a271534846a00795a26f6dfc2089bedeaf0c00000000000000000014f8cb98f2641aa13dc9b8cb47d706e348b7235d854794e77c5079232dfea182ddb7a61a2c8a5fbdfc2762826d9d75aa11d0b79c20000000000000000000641bf17ce98d27099b56fa6e73e41b9aa81ba16cf7bf6559f0def0f4a7f92557b59e8beb31227e63f095fa074280d6683ca6d3e3400000000000000000012d13dd73354d8be50818c5ac575b63227508298c709dead6329f51a898ca7da9cd63304450ad8cf87a2fc66dd9f5c1d9b92e5db166d05789419b82b4bf866d67225799b4417fc066f382a9f99b6a4a44c681bbac5b9a0856ef4b68312c1d01a01c8c6b46809311a219fdaecc4d682d2183a9a070b7379682f2f76f9a099d434d680200fa41a00602e536807ad4785a04fea14d68274e8b09a07c6f69f697fe0f571a643f207b69861b5ffda59502fa4694e713f05a5068953c693e04b1ada43869bcc69457d9599a528e2530694148ac95a5297a50b694bad8211a59a861a369c9a02d71a775ac53f69dc09a8f1a79aafb7a6afabc625daa99913a1 (i-3072) else
  entry 38 0x89bff1a09626f8c8ee88c40837ac6403cbb03997fc76e8bab22314089b24de57a4400000000086c30a8d0626f80b0de89be02559226f80b7a289c01f06a637a7c70ba00000000023853f31429108e390da542647b5a97e37d22ee6945d6b32a22ebd55ce9384814f5000000000217928acbd884650edb226f2b1d8b89ae8696f626f60e0438f99cef79e4fe94f48f8de2fafa6646f21857e9474f109da5b5498a399970b4ed9a70ee387b3000000000217928acbd884651541626f2b1d8b89bda62dbe26f60e0438f99cef79e4fe94f48f8de2fafa6646f21857e9474f109da5b549fa8c9970b4ed9a70dfe05f70000000000000000000000000000000000000081c704a83e1fa9a2ad084bc1b874a2645b8f9689beacb90e38a230c3092e40de606617010fc2000000000214158080985da26adf226f80b4f689be02752626f80b90489be79215a2c0c80aa189bdf51dc62704bbec089c079aafa2a37417fe8c5fa3c14a395f8b286907b3b9cd64aeb3bbd9954e9ea10e60b328338000000000215e5543cf837d2e33a615129f68789bda5af0223c9505e889bc9b092223e2a69af89bf49a1de30b12b76889bde215a226fb7c65c8b5197e9ea35b6dcb948fb5f2105648933301a94e61f5dd8000000000000000000000000000000000000000000000006debb8a091dcb87cbed8350aef71dd8111e7127947d23a01fcd648f34842c30ca9a1ca92318e89bd1e744626fe69e1689bf17aa563b48dd1f10000000001f9cd55a3184ba122d9a0b57f250f82ff3d49821c985aa1689be20cd3626f698f5b824e21f8d626fd08be1848828ab2a1c29c128989bce002ee26f5302c689bead175a26f9328dc89c0a1d006282d2bfbd8c45f2c2a63aeb5cad7917196633000000000068103a6f5de7a7015d582b26ff2ce03152660d849955aad619204cbf787d4ca974205e54dbff873b69696e030c1df0584a53c70e21ddd263bc89125218ae26f3cb3a489bd3f9dde26fed31a689be4dc13226ff56d188c0719f8263a9494eb00000000001a040e9bd779e9c057560ac9ba08c80c7b1ab66126556ab58648132fde1f532a5d08179536ffe1cedab96181133e38121294f1c388779c78c6a24494862b89bcf2ce9226f4fe77789bfb4c69a26f93704c89bfd5b462301c67e098ea525d2fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001898b3160e639a0786b996ea0de47670cbb9885a106036f769b50f11a5affa4a8346cfb4c7afdb287b52b26c2c7ae4fdb05d5b0676b9b270dedaf9a7bee56b867ab9e5af35908576bdc10bd21b07b7ee0c6c23787161afc7a418f6bfc5c43d1b145367af6c3eadd881b12bc8d016c923457f9b27f326b36ca44a60d9b24340a286c9cf06051b3c02256a6cfaad7319b514a2c046d977c1749b6001a4e46d869b3559b76e851f66dcd17a9e9bb9213fec6ea754427dba4133a406e976fcbf1bb9a895116fe8b82081c23450f44626ac70fed8e69d9230645d1465ada4634ac326820d6bb159cf01437768399526a9a56e67b73697589d8adabc25ddfa6b94eb20cdb494c948a6e700a720dbeb6e5ecd7168c01d1dd52c5cfad7748be5c25e8589aa257d8a64a0da0758a221e0000000001807d4811b61eb72196d8b46cd5f0639525ed51920a4913b658bf538699aac6ae3865fe339dbd9ba12ce2f67901419f9a1f97ed2f68e58ca875ac0d404f96e5c5a84fdc2f5effda7a46e949e9ebb3e0fbe7b36accdc9eafd5566a7ae25137c9eda5632b07b8c7af535eebc8d6847c3983a4fdf120474a97cd91e3f69f397631fa7d8307a0b5f4f866c657ddb5aad9df7e89a8317e59b266cdfc4e8d44c7f1cbc2d25f79f0dca579e9b76401e51f81bc678e8974069e242bfc97785f24c2d9e1819363978597cce45e1057e3a17874973341e110c168c787ebeb88de285fc777796b1b2449e650246366d7479a6adba75f3536721c10e709c4600eed17017c0c34dbb4c828af6fceda67a1c0a99dcd470aef6a505c6e268d8f728542eba1ce16392d774d17eec1dd90accff1776c2e7e31e14dbbd9179cdf135c9ecfbf04e57d201412a9fcb9d1c8881b6d646e61145620e48807d66ef80000000005fd5e79af5867cc915262868f25958d2d720836438f4bded950cda12e6665c85cc596ec8914c66636cdff59d41a583c680407b579a0f2ad6536a6381fe51b74fd5bbe704336b7b5d2e0d3c9678d47ae0d9eb884d7f179cd9614c5e8622dc637aeb9b675decd0fc8da7b69e54ef5f0e7e07057c7579cbe9f4da8cc3e7d5809933df85e6f3bf7e5e3916f5fa77ed57e7f76461d01febf6da7880b0266e2a0696fbb0681d8647a3e0a9db02ab81704b8b5a065a7877f827dac49060caeb2b7c8348c824160f30887d183ab50e7ce118ca50b4850ea0a7d6163955b7c69037f8cca16dcbafc18607066eede5761361c7ba21ba271efa830b507a8395df6de446a31ab78e32f4401e993e62c87b136f0f55eef7eb21e7d54ebe9e9f9da0cb017f8f415936017778831820f31b6b60db14d7fc84ec94715a1a24c0fe58846a89f1e26fba22ba89bdc9379226faeecbe89bf847d5627062eb7100000000000000000000000000000000000000000000000000000000066c51cc0359d884f55068a82b2d11a80db08cc6b797094d9b423467716eb76176f5c22b8ac0972840c0875a0080d2bf6b4d968021b612b3af1711af81c71cb6fe291d75800735d1e682c51237beb8885ddf459211397e48bbad49f006376607c47e06561f491b70ee7d6de53cadf9220d3d37e8688441dfd081ebec7f8e2108f1fb9fb78637fc8adefd6002740cda80e75a66fa0464f2faf81bff51f3e0a008f9a7822dae1d3e09d2c897e8332d36e160f3ba7d52846dd6c342121dee487844e3714721410596c2858ccb08ed922a29e7b6b565d003e15e182ae6726a5826d9e6151a8e07b44563971f3add03707ea995335e0437d37a9826406f105e6c8455957ab26f64bdf01d19e1a7ca62316c1f7e6c8ec37f89f46206029850529816b5a05de0b3eecf75844a6971ba176a5e4258957d450fe26f69cc0989be82a35e26f8681d789c1936c4a2b960179400000000000000000000000000000000000000000000000000000000066c51cc0359d884f550 (i-4096)
def cap1_6 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (SparseRibbonCues1.atIndex 1024 0 0 629242036 0 31 10 0xffffffffff7fffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffe7fffffffffffffffffffdfc003f8007f000fe001fc001fc001fc001fc001fc000ff8001ff0003fe0007fc000ff8001ff0003fffffffffffc0001fffffffffffe0000ffffffffffff00007fffffffffff8000 0xaca738cdf46d5774dd1c410ed350be23c600c000 0x21b8968f4272ea1c82b1a31100e4e6c9f94a63c3d47d6f47845c26cec4fc431cf4b77238a485fa6f23ea90d8dbd511a5e00fb337aa54a63a5874cfde8f919f59dc4f3da198ce792d54b8f03c4341d886b043afc20aa747dcab8e55ce6f1c560ff9379c73726d939230d4dc2551a03cd2e331b069863ff4360c24f61517cb75c62d52c2525676d770aa6ce9d944f5bca210fd956344c4a305646504bda75bc77750afcaf0030d69ce522bc374af2a6691541fcc36c9ecd834b1013013330c5f8ff204bdb2e62d78952ba2eb6f1c35cacd08eb7b50f096c2e3eead1c2dcf594b97a2b0c20e495db44682b2e770d555b0890a86ac7914bfdfe3a8e0e53d506540809fc833153d0fccda7536e7c4deefdf29a9155dd325bc0925e1cfd34b111e5294cd82e9260a7d8246c39bb4800a9ca8e4c647518cf05ca2a12ff6445304108694941d091d58a20948e8a40077e667dbb1fe0f41f1c29df557de3ad49f2c72f2eb7ce1522231b8264ce359e46006866cd50caf865e18979efb2f9d55de5be56160b0aeeb81536cdf828c20c904ddc822095954f811e51da323312cf8439cd97482cc5ce8fbe162b1e4d7df63a96d66870a144f0d6fdb4219aa09b43125d3fc5d3769d0b14519314f2af1227c6eaa03fbae268678f3570af963fd2822ef7e411294f48c22c168d6d74ff1199db121005b84bf5819ef9ea7e0113a8fd87e6feca48cdcbc9269b2dbb213575653a692752e4cf53d559972ccef31d43216611b1b8cab854169733bd812d97fa22597bd55caf10d0992ce5093290c92de5059f10c9c6565092fd32e0bbe465e971cc885ad521a0458fcaf4eb02f1a7d5c4fc84ab101511551b8ceca81f470d4bded59a8ee200e50cc3d809f340cdd39fa5f8a69de3754be2abc89514e29a0fc6581c1c27aac8308c9e705145ec607e148941a7e09682e8b0c504d27ed207a56763db5d9fa7afc58c0f50a97f5e7b2bf4bd3741cf7a0b630af30b151909b6fe921931c5942d40044e187c881bf2d9f537ce89396e2c9c50748490b0e2a41691ae0cde53368c42aba73116d69e215b1572c049279ade0047eb7ad01a6ec98823c793902476a440000000240ff7084755e2dc8c8b651d0ed4f51e086c4363ed1aafc7989ed30e93ee6f5cfc088f396930a271bd2548e1438421bd4ae11b7000cca6caae4fcd664aa45a71fd89b44fd08d67804bb6ccc3207594bae7f31f451a2633f99d0c3d5bc8d82465132f7c78bc5d86412ab78388a9687a650ac20453d56621c02aac5473d5174042a9a206e552495782a24370613ff7258276ee5924da6770898d3688d2c5e4aaa4df0ad34834deea8de539a515f71e621f57040425d2d748130d4d8fb59e8a9e7654693b171d2c72624264dcda9c59c885ba7482f20be8d965cc914c0c56a296101343b5dbe883f126b8ff7b6a2205f83cc40a402287dbbb148f85915e9e366ef53b3337c272a83100dfeb5859ab10a34334f5b4661f16d08b9d617495de569128c9ac1c4b1148501a6ec98823c793902476a44000000024398d924750e47a8d32025710351ac60af3fcf3b627d427a29bafaea6dc3add214c3839b5de5572482fb0e24b3c69bf934563745b2466d38f778d78556e5a8cc3beb48e36ed6809b660cdc990fd9693d71b22efb1d63aec576c4b573d183f187bafbecf0f5deb2776b7ab5dd56860397ac247bca56367b12aacb1e215103ea8299fde27523ea38ca1f68b753f0d5f62745b8f64d5f063098453ac12bc21c2a4b28ec747e98cf88d2330d11475e7321c0394e41e2376a80473b18f9324899e60cbcb3aff790e723a2c04dbddcca1a6f0ab6329b002c60553e00b66240b154c895b27cbd19249fbc0608977e1c0fa0f4861c2c1384330ed1146100e260b389e4914c7878e26683864465d1d38869bc410f6a67f41b7e2bdc322ed3405770ada09c309dc11f4eab01eea94f83546c5305966fc0000000024d662efc7b547fd908a472d18b1cb6a1eb464341518a8e76c4fa84f42364e5d47c16b3a292350734d9570e458a2c9c408bafb7e6c9176e6c3372da240a89ae50202350cc52c690259a4cfd771f99b2c27c32c3b1b664449946c72b8aad8907b19b071e4765f55c62cbb8746356f56bbaad0c072f5848f794ac6cf6255587b3f2a207d50533fbc4ea47d471943ed16ea7e1abec4e8b71ec9abe0c61308a758257843d849651d8e8fd319f11a4661a228ebce6437d3d2683c46ed5008e7631f2649133ca33f5c75aecd10e405c6f9b6b396634c0816064fbf454c02dd0b16bd0efc2a9912b64f97a32493f780c112efd241f41e90c38582708661da228c1f04dd16713caa298f0f1c4cc830188cba398117d19c61e98d3ec36fc57b8644e6b90aee15b4138613b823e9d5603e1de6806a15a160badfa8412ade0cd77f5bccaa609e294acf7a827f5e2904ccf8e0e8fdc279d0980a5e2bbfade655304f14a567bd413faf1482667c70747ee13ce84c052f15ca3c606a68448fd24354a39fd78a41333e383a3f709e742602978ae51e2bb5342225a920499d4f65a55c988e172f1cc87a560ce28db57b94604aab0be3f4b3b0dca7f849f64cc933b98ef18649081520fabdca30255585f1fa59d86e53fc24fb266499dcc778c324840a907d5ee51812aac2f8fd2cec3729fe127d93324cee63bc61924205483eaf728c0955617c7e96761b94ff093ec999267731de30c92102a41f57b94604aab0be3f4b3b0dca7f849f64cc933b98ef18649081520fad642e7b58fb3376adf40bf752e4374a92735324fa6328f9978f60b1de30c92102a41f5ac85cf6b1f666ed5be817eea5c86e9524e6a649f4c651f32f1ec163bc61924205483eb590b9ed63eccddab7d02fdd4b90dd2a49cd4c93e98ca3e65e3d82c778c324840a907d6b2173dac7d99bb56fa05fba9721ba54939a9927d31947ccbc7b058ef18649081520fad642e7b58fb3376adf40bf752e4374a92735324fa6328f9978f60b1de30c92102a41f5ac85cf6b1f666ed5be817eea5c86e9524e6a649f4c651f32f1ec163bc61924205483edb147c79ae7bc7bf4bf49c867250685c920321d870a7956dec949d590c7572dc1fb1b5b339e0a35a96c8b692bd7a2d4dcb625a84f2dc34d7d30ee74b677ad168824ba1bdf2ff4132dee67d4b779cab1260d9b0a081333a24d1e618e23bcb71f6ed91b276671f08eb86566f282c9ec6269855554cf0838c77e2ac3490c4fa061788fe486b0ffb7bbe1b46cf2be8531fd841dd7530620bed60737426c040ffc57f2869def2569e85dfec7fabb5addf37523f1dee73fe895c92a1d0d99b510fab50c62b450f55ce647b69cc740214d83138a82d5635fed7d11d05a98b9bbd45b2e1d26e14331cccbae5497c488e92bc9ce424f53c10c909331a90a0fe491e5b16ee361bc59c5e4ed3f8aa66d7711aab7fe1c018f14288c5868302b2e901820d1df9c525e3df42e0b794a9522ef5cfe0dd945c813a74abf2735788aae3cf08fdc0e93eb374e774b6cc62950d624d655a51d5d63396df786546ae8cc647916d842b90eaf5fccbc5c7dd9bab3dc5f515d734492a446310da81c587ad2349cb48fb728e6b8c761c82b59c584c7a3fad8c69d8d837655baa581a7f472aca1670ee620cd231e6f9879b3252d00ec62521c05cc965d6db915467651fa5189a38a11da4632bb2f8b407b15131a4e1e1e7deb942ce72838385324f0283380dfb929333e246ffc798f75baf05e0d0ddaae3253a9a3f4073cad996e46cae45c27fef337719c886d19a024d69270dda5d551533b9a5e2656b5f2ec6a7dc1984d770aaf7b3f6e5c8250b6b3f41f455d93481aa4b385eda612b91ace50d874857eef66a963cec8012969848c49fed82bd01d825080caa2c72cf46e58ff2703d978cd12eeba9859a6652cc1666e518a94dc957abfc913308bb1f6b8ba2381f7f14622c85b8b20c31d12d1a6fa1dedec442bf051a835d367d020f42d5faf9461be1982d4798af242efdb720dda3d098ba800041739e1168e40f13c5c1db9e2b766819d6cf5bcb0d6533e55a548b8833a846f26545084ac6640d05844cb65af6a250b5c607168b3a77b595cf2b1c2a377c4b) (i-0) else
  entry 32 0x2cab50e329bbb0e32a223acd2a72fe982a96ef4d2a59d5ed28a1eb4d2746f9810000000048d034b344c2bba6436a887b423e7fce40ccf09e3f3805c33ce05d4e3ab792333944010437a59cda36193947324e825a304e22cc2e9cc7422f51aafe2c60cb8529185e4d26a9c8c2000000004a9c644046f281ae44167fb842941f2c413b60983f93e0833d44037d3b5855da39d7ac7137b1b3a236195b10322817362e94415d2f06aff42be20f292a009b0528883cad000000004a9c644046a6eb834422e00a42941f2c413b60983f93e0833d5566033b4e01fc39a103ba37b1b3a236195b103226fca42e9bb9842f06aff42be20f2929f301be28891cde000000004a55e5a549050b75476d69d24587ed6d44367c15420052353f59092b3dc214993be446a439e7a1af36c4ca4733c18e3d3391374330617dbd2f67e60b2c353f8d29e844a428a63d31000000004aaf567a496d5115485438eb463fe9064494248342a80a7d3fe6643a3e0047513bf952db3a6a05f337f6672f337d8f973140a1202f0438ed2d2ecaad30094e592d246d612b89a13a2a0b3e372979d8b8000000004aaf567a496d511548385de64632c875449424834294a06d3fffb6593e0047513bf952db3a50bbeb37f6672f337d8fa53140a1202f0331632d2ecaad30094e592d2389332b7a97272a0c279a2978f2d3000000004f8f03a84e00004d4c360af84a2087cf4818c1ac4a0d26ef49b54d5f49647cce492ee5d948ce7fc1487e82ec48341aba47c95d324760a742471a5410468f7bf145fa926b459b1e8444ff9c09447bf358444ff5134400ee4e43a8530b4329367642c8bfc742c9837b424eb27641c9c11d415ecf5440c712ab4092954040154ba73f8616213eedbe813eaef6593e70bcce4abe5642471263c043f9b8cf40b0d3a23e4bc0843c2213033a3d791039bb800b393fabba38b43c033839afe537ba2976371e90ba36aaa45935fee4ff3569508f3acb58dd3a49f88239ae7e9039538a3738b9c367381ee0c83779f97436d5ea2b365d8c9b35b25b15352c8af534a6cff633f8282332bc780c3268c5fc35dd00a935b5a24a3547e50934ef570c346f488d33e23bc6334a263a32b4520e3206963e312ca1992e9aeb8f2c20c54e2aa5c49700000000500bfdb34e7bef1a4cbc6b7e4b04bb2049076e104acc525c4a7f575e4a3adbc349ebee9b499fc15849483ea848f05095487905094827998147ae455647502d9946bc9b784658e63345bd5b064537c87b44d0dc014470f5b5440666f743ac02df4338f4cd435a54cc42d31b254260252c41e0b5d441534ba04123b415409f10b64008c6483f58ef9a3f0ccb063eb5a5c9513449d54b43f35e46701ac8433853d94050ed0b3dd383863b36154b3996a3ae39189ef4386ae09a37edf3053779316d36ffc792364916c135d59a2a352cb1623a2a75ca3a0b03ec397718253912e5453865986537b6989e37088bd2365af6cb35bdf75135340f3f3471927b33e024ae332cef0932997e2b31fec35c31571eaa31128fa9309bc981301193532f78868b2f1558ae2e79999a2e0fa5b02d8d5b152d044c772b8eedf42a9788232a19fca700000000500bfdb34e7bef1a4cbc6b7e4af5c28b48fc47a04ad088584a8297354a31a69649d22d1749986f644942889c48dd4d7f4877214b4817b67647aea6784742bb4746add11d463a067f45bf489545279c7044d0dc014470f5b54404dfde43ac02df4338f4cd435d6b3642f03e2e42677d6441eae097415f1946411e716f4092c78e4002cb113f41d4063efda1953eb6f27451b7a40b4ab6213846d1430542fcf16d4027b9703dd383863b36154b3996a3ae39189ef4386ae09a37edf3053779316d36ffc792364916c135d46940352cb1723a2a75ca3a0b03ec3975d12d3913ae89386457f237b698ac37088bd23659c2b635bcc6fb35340f7934706a0933deffae332bce423287b05631fec35c31571ea331128fa9309ab84e301085992f777c412f1558b52e79999a2e0fa5b02d8c5c152d044c772b8eedf42a9788232a19f18f000000000000000057a6d08e55eacb8353ed7a0351d3778e4f4a46644cddff854cc106e94c376a644be913e34b6f01534ad17adc4aa30bde4a0610aa497bf7ba48d9847c48bc852f486242be47e0f062476c62ef46f0c4f946df63c9464c858e45d163ce59156e6753f565e54ffa03524bc174c047bf276643e11aa4429c0a1d40bff9083f5adbcc3edcbeec3e5361783dcce8913d5801b93d02bab83c7b19453be6ed0e3b61b6183adcc1eb3a436bd739a4a1bf39125ec438603c1c37d31ce5370e4d533d39ae5e3cbbdf663c2bb7cb3b77c7ee3ac46ecf3a0eda843971286a38b8d7e838030d0a372aade93670751d3533a5bb3a49d1333a48224039d7dc33397dc994390e21e838b5c0ae3825e3e9379c38a436f72057365f697035a92cef34e8e0fc34060ff03229b6202fc09cea2e5a77452cc65352000000000000000058a4cd3e56e8eae554e9f7a552cbfa845023efb54d8983394d4d9ce04cc6a32e4c6506c34bce0d3d4b4d57264b41d3024ab1f33a4a2333404989e4ce491b1c1f48affb78483afdc847c5fd484753411f47922149470df8bd4690cb49460abf20456bf4c9548d994d4f82a1db4aeafd75468620f64414bf0d421b5d324066f6293ec200d63e45cdab3dbe2a8f3d18b8593d4e76ed3cd917c53c3a5ada3badbe703afcdd373a86055439e38c0e392b06b03887689137c6304e37269fd63d0f84633c6db9393bc971503b0a35433a4df06539765be638bbd2a838040b71373ef57f365b2d0935922b7034c12ac233b9b6a233184b3632566f9231903f973129adb830819f2e2ff766362f4c58412ee92a292e48602b2db817872d476e742cbe895c2c553c8f2b6ff8e62b013a7a2a9707192a2b3e23000000000000000057e6261c562f2301545896385256583c4ff624f44d909ff24d4bdd6b4cc6a32e4c6506c34bce0d3d4b4d573c4b5db7364acdfd6c4a31c95f498c25d7491b1c1f48affb78483afdc847c5fd484753411f477a3c85470506d0467797d945f39dab456429595456c1ca4f615cd84ad43c5a46d6e9ac4414bf0d421b5d324066f6293ec200d63e4469823dbcc9a63d18b8593d4c8ca93cb0687f3c1d50113b910c4c3af989e33a53c6df39c5f5493909659d387deb8937af7b1537259e3e3d0f84533c6db94b3bc81c3f3b0a35433a4de09739765ba738bbd2a837f8de1b373dbc08365b30b13591b82d34c0006c33b8928b33184b3632566f92318f289f3129adb830819f2e2ff658fe2f4c58412ee92a1e2e48602b2db817872d476e672cbe895c2c553c8f2b6ff8e62b013a872a9706f72a2b3e370000000000000000604995be5e747dc25c80b0bb5a6089d25807c4f555c902876125efb360333c615f37c53b5e67d80c5d4f454863c5fa91608f76ea5e763d985a31dc645725306453c02192505e0aef4d38a5d937b94a34478afd1333212394315c97f42f70bac32d550158000000005fab162b5d9615a95b69d1b958fe8d0b5635905a5443951652633f9f50a02289628f209a555137fd4a2d7a1843ea9b7c40402e113c798ea240c9b0df3a1db6413e413b693c3ab7483b062468396920d438bc8c7636f50f8d35e284ce34b2d923336f444d320ceabb30874b8b2edadf92000000006068d9e15e526a805c21affe59a5e1a656a2d6515475bde75291f3a6513538ca4ec8bfed57de15f64c1fcffa440ea86a407d86263c8e97334034bf6f394c67e33394d8c43059ebf92ea156d62d49346e2cbd74e02be1f4d92b6df2c12ad4fd022a6f06182a3bf90929df8a4029dcd6bb00000000000000005f6ad45b5db6cbc45ba6a864594892de56bfd3575475bde75291f3a65103a689659ab78e577c8ac54bc0269c441bd85f405716aa3c726cbd4034bfb4394c67e3337808b5303fb0452ea1561c2d49346e2c9fb2742be1f4d92b6df2c12ad40ee32a6f06182a3be72429df8a3b29c07cf5000000002d7a0d2f2805e05422c1d826000000002d83fe4e280bd25c22c7311e000000002f31915f2921be95242fcce9000000002e708e172923e7f02432908d000000002f7f51522a31f97b25add90c0000000034f0dba72f7f9b402a2efa2225adc3250000000036e9aa5131bc7b0c2b25203d269ce14700000000364765473055f0862b30ba86273b63e800000000353372b63047a45e2b21dadf273262ff000000003e8fc996396a937f3578727a30a5a5e72bfe3819280b1f2d00000000000000003ea54f69397dcaf8356ceaad309156192beb718b28b538d100000000000000003ca1479339ae84573574b0d1318667682d05ab5b29653f7f00000000000000003ca3ec6339a8252f3553625c316286282d59080a2a29082e000000000000000049aa004c4807a8e948914aa24276a01743493fc3405b2be53bfdcb5e381ba52c3317d1152e3cb52c2a8df3d000000000000000004956f2ef47a3729548201c9f41ef77f3429c39133f6981a43a8dc0b83733aad93317d1152e3cb52c2a8df3d00000000000000000499330be47cab843484f849b420be0f442b1e6683f7c48043a675da53703f77732b57cb12e89cdaf2b6dc830000000000000000050d38b294f22f16c4958e23746a461c541a0bef53b2dac7b365e6f15325e03522df990d32b5695f4000000000000000050798cca4eae84bc48b465a445e547f33ff1e0d83996e354365e6f15325e03522df990d32b5695f40000000000000000509349924ec541ee4cf6dae94609b8ed45f8abb63fe94a08394ea7063542c84c31f9607b2e6bf2fe2c51e34600000000581ccfbe540ed14c4d1702674a0689d24273f37f3c0010423619777231e36e4c2e0929eb2b71d26d0000000057bb13f2538fb50c4c264e4548a009af40c6e9363c0010423619777231e36e4c2e0929eb2b71d26d0000000057f9ab5253c373984c29da9b489850b740adf278393d8d93347c7196314459f62e62d53b2c7f0d8400000000648ed94262e7a5ac6102ce3a61936fb15d6179735af7358856f551df65ea1c0f669c82316682b9726668728e6647cc0f6628d0d06605d6d565e0c73865c03ea8659158e4656027c3652d546464f63e4d658ac34f655dd59b652fa4e664fadc4164c1a02d4ecb83f34e7170224e38a3e44dd995894d8e56da4d4ccd7f4cecd3d14c9545464c4e8b7b4beebcef4b8ec19d4b30d7624ad205604a7e2e364a0a722849a00350492b0ec748bb59344848f9c647c74b2e4749cae646cf7bf345f8ebfb457e946145099eba44866c5943ff0c1f4379fb1442dd84934257ef6341bd297a410008af4745353146b696d746179089456704dd450ecf8b447730ac4452c82443d54b39434479b042d5e856422b9e3741a9c87540c068f7400d485c3f787f9a3ecbc0f43df51ed33d5684273c11665b3ae17ccd3a6ba56439456deb34f3637830fc93cc2e68a87d00000000630c457c611478286165f2715f349e415cbe49905a0060e95637caff55df068f559e2a695539b7a754e26af0548aae0f54307bcc53d3df30536e897b53070df0529d79ee5226ab2a51b57ec3513b7fff50b53ad0502b24d54fa32a5c4f0887f34e6ec2f24db2c6db4d5b8b1b4d18dc1c4ccf4faf4c758d8a4c2974d54bcbc16a4b67a4284b09e36d4abda8754a58b87349f2bde549732cd6490f5aa748a3468d482c624747b64cb1 (i-1024) else
  if i < 3072 then entry 32 0x2a3fa9a22790820d2761d60527238db926762421263a9ae22598bd3425539e1f274cdf6b2759930327498c91270a6fd025e3b31825f7f67825c6e2032453f0782337c5b7229a67460000000000000000000000003f111ecb3decfa8d2f6000de2ce7056c2ce4161e2ceed8d72ce7062a2ceb36ee2ced28eb2ceb27582ca291b02cad3d632ca677612cad3d6f2ca09fcc2ca1999d2c9fa6b82c99d4412c11268b2c1cbe002c14f9ce2c1873a42c1772342c1f2c302c07c82d2bffa20a2c0560a22bf8f8b72beadbe42bf84b222bf483d62bedbeaa2be432c52be61b012b4fc7592b575b3f2b6afcb42b6b12542b67c67a2b6e26b92b700a2f2b6d1e072b5b9bc02b59348a2b5cffa42b5842b32b56e7aa2b49b2c82ad060832ad49b822ad6e9d22ac63b9e2a4af2112a5be8902a767ef9294204942794184327507c382686064d26499cae2596976225592e2927782dc7278584e327727966272ce979260aa89d2620067d25e98848247f3ab8236f308322db8dcc0000000000000000000000003f02cf223ddab0f22f6000de2cc08d562ccd51202cc857512cd03c602cc64b182cd1422d2cd17e972c92d4f22c9e8b2a2c98c23c2c90054c2c941f2c2c95d6122c95812d2c90c1882bec3fc22bf7c6602bffa55c2bf429302c01b5162bfb0d1e2bd9a9e02bd2f14a2bd9acc82bcfd9d02bdf67e22bd3dd612bc1ccf72bcd193d2bd4f1e82bca1e9b2b3e15ba2b4466ec2b49f6a62b3bba802b470e6b2b5c0f102b4f5faf2b4c360c2b2b48532b4782be2b41dbdc2b33ba392b365dd42b2edbb12ad060832ad49b822ad5fba62ac63b9e2a4af2112a5be8902a767ef9294204942794191427507c382686064d26499ca52596976225592e2927782dc72784aad827719fcf272ce979260aa89d2620067d25e9886524800277236f308322dc4b990000000000000000454f69ae000000003dfd0e2f37ee11443788498c3625d3c9349bf80334544e7c33e5ce93339f058d334d9e79330ee0a932bf6ba132747add323668eb31db4e3b3191c118320ece0c31938fbb315fcbd630eba33c307e0e473042c84c3027777f2fe3c0ba2fad765b2f79242e2f4cae152f1797b82ee550352e904d222e67d7522ea2b6952e6887632e2dc27c2e05b05d2daa75522d666b472d4e9bd12d10547a2cd56ea02ca095af2c453aaa2c365e5b2be95e852bad7d532b700a382a38ff5429c8128c2946284828f845e228802af127cd54c0277d2d2f26e9c354268c1a4f260e663f299e5a762949d7af28e12cdc286c1baa281003e927a1ac1c2719530525afd3f02490dbe5228e650c00000000000000004655a3f244f38a5f41e1db853ae988b43ac22db33a02764b391057bb37616882350a193834bcc339343b2c9034070d9f33a26458335ed06333112a2032a054993262a2513318375932bd6c633254986831eae73431a45c61311a6916316b5ae33127602d30ef342d30ab9f893090aeea3060047a30050e202fde1f352fa263a52f6c594c2f2e5ba92ee09dbe2eb6cd352e6523f62e2f3fae2de458b32d3552d72cf66cf82cd4d9432c7874612c9495bd2c42a40b2c08f72c2bcffc262d08243c299af021292561932910f92b285cb81127e0799f276b2e6926be094e2676c36725dcc35229a3bcca294dc83528e3d51f286f953d280f2c8527a2eadd271f3e3b25c02b1c24b07048241fc7be00000000000000004648ea4a44df36e741b022b73ae988b43ac463443a01e81338d1466b366eb29234e9c990347c341a3443503b33fe0f9933aaf967335d3cfa3319ac8e32bbd6d3326d392f32e7aaaf328553a032492f4331d42bb431618cd53110a04c30e9daad30a33ddc307997c930332c4b3012c98c2fca65722f8436d82f3b7dc42f1e99462f45b4a72f2491dc2ed7a92a2eb9ef2c2e5bc27d2e05a8932ddb9c8f2d3552d72cf571ce2cd4da002c78746e2c83c5942c3f6a942c1290b62bc0302f2d08243c299af021292561932910f92b285cb81127e0799f276b2e6926bd34072676c36725dcc35229a3bf88294dc83528e3d51f286f9543280f2c8527a2eadd271f3e3b25c02b1c24b07048241fc7be000000000000000000000000000000003fe6e90a3c33c4113aba58323c3d05673bb90bfa3b2810a53a84b32339bc9971389f01ac3894491f388eecbe386e60f638398dbc37e94a7137aef78d376f8a6b37250602369b87c8365eb10435d760b735a7e838357d6b143546add637d5ce6b37d2003b37d5afdf37c365d637c294ef37bb6b5937afd79c37b43e6637a660da37a8d8be379c2b64379aa3753788ede63767ab093744af5f3742203837189c9b370ff5f336f2a03d36e42dd136e3feca368f221b368a4e33366760c4364e114a3637574b361cde3935f4589235e06c1535b7ce3a355ff30b352f9b6c35213ced34ed704a3c8e5486364d131e35b8f8bc350dcaeb345a59e633c6c5e03535ff8a34d9769a345ed6b433d2cc7633ab2b8132c86886326235b731e28367312c0bdc30ac5e232fee48da2f38c6922d6645a22afad71e29610c3f000000000000000000000000000000003fe6e90a3c33c4113aba58323c513a303bca87753b2d56163a944dcc39e1443938681df038695e72385a55f4383785493800e67637ac7f7e37713ca73740385736e1477236afe49d3676d4ec361a3e8535d79db5358ba3ca3520b44634c29b4134a1123d3485b4cc344414a7341a257733ebdf08339c6da8337ca81a334849cf3301351932c91fad328221df324d8203320be05931d0d00a31a6fce3314c1009311b7d5030cddbb1308795f33031a6dc300162ed2fe091c32f7c0a9c2f40087f2eff25c72eb1876d2e66f2002dfbf8932da7f6303601eb813177a0e02d12895d2c31fa392b9443882b0d009a2a6d7e1e29e38c6c2960152a28cd48a42d2aef772cc5a7222c4b59b52be666102b6ade2f2b160e212a8ecb7e2a30953829c03a19294d720128bdb09f2845000e274726de251ace84241605a600000000000000000000000048a5368842cf60583fc18edb3ed4d3943e4a69663cbe2ef03b54b30839a7b9b23849166e393a18a93866a0643825607a37f8e439379d8e4a37624bee372f02a136cece4e36864a33365d6ff235f97d0f35a7b3193542e9cf34e18617349966713416a5043489a8da346141ce341d1bd733e0882c33b28a7633802f94332703ea3312d3ec32d9a22c3288ce6d325c55063224e3fb31d21e3c31adc8ff315a1b13311bcaee30d653d7309f885e30395f472ffadfb42fb7316a2f6fcb492f35ec3c2ed5acf22e8146972ea768232e47bc002dfdfe552da0896f36a3553a30c6266c2c984dd72c1820e02b7c40182b0420742a7230152df7ad242d690abe2d11146e2ca9e97b2c55393c2beb3def2b7342a82b05fc692aa4f0492a273c0029c0af94294e115f28dbf9db287886d22800904927037dbd2639515f2568db0f00000000000000004cb193c1461960b93e78973e3e88ecb03d3636eb3c7d9c013bf4b7e93a9420b538e095073842f0d437d449253790e98037561ca73713c24c36c70519367e06cd3638c0a335ce7b83358817ea35f9a1ac359535e5352f2f4534ce28bb34829a8d340edaa533b2f4943365a4ce3345fd1f3311511332bdbe1b32946b4332502a7032119b9431cc2052318833c7314200d631492e26311a6fc930bcffc53087d2fa3023d0582fe5c4932ff0c2b72f8d9c592f23f79c2ee617a22ea05d932e7bc0652e4b61372e025b202da76a3135a73e25302102f32c77c2652be3af5d2b5617052ae46aa12a54db1a2df7ad242d680d022d11152d2ca8f0402c5441fc2beb3def2b7250c32b05fc692aa4f0492a273c0029bfc801294e115f28dbf9db287886d22800903e27037dbd26286f4d2568db050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020347eac1faadb63000000002acf3d032328d933211931c91fab2989000000002afcbb39233b88402135e0981faaedff000000002c1ada652b34736f249b1b1420e496691faa9440000000002ef3fd0f2bb4c43e2b418c6224fd5e8c2219efc5209dd38a000000002f25b2802dd912ed2be8032e1faa7f15251a1bec22331e2c20ba124500000000000000000000000025220874239d3a24216a0f8f205620240000000031dc08d82f981271223514f324cf8f14246976d72310a02c22485c8800000000328c3f16311e07332d7c07642015295326d53ff3247323cc232512ff225c96b40000000000000000346a346a2aff9ab4286a4ff92943308826f4548624ba710022d6f68921b573c000000000000000003363fbcb29ae19232780a902294dcfc227a64f1e2613312124c1e25723fbf04a00000000000000002d3025b629a180752811baf7295c846027b0d82e261c534724cc86a42407ae300000000000000000380f5dc9348c1df5333a9f302ede3f262ae780a02943e147254eca252311d85f00000000000000000000000037672b10348f5c83320b27e531ab09af30a384062b595a86288ea4f52969c4fd2724aeaf236052af000000000000000039a05b32377733db34f3c1af32006f5c31ad7844307b953e2b365c8e286e0a41295944f3271d363725b2f88700000000000000003f3cd5203bddf62d37ea2b3937dc8dcd37e8d71137c9e15437c776d437c1e19a37bb1ba837a44f6837a8033d378ccfc7378e0a2f376d2de0375a882c374472ba37481e8b371d7a10370c772e36e7a0fc3649fa00363b7ebe362be963361c8b7d3618f3f6361542703610a44d3609793a3602446d35ea380b35e0975435d378b835c627c735b6b2a835b27d11359fc9d63589c73a3563fffd35664b7d354a068f3538a8ee35162e9034fea81134f1ebd734c50d2934d71a8934ace61b349ac786348429ff3469773b3447d228342f72fd340fc28e33f76c6b33bb810733ac773e335f3511333a501b32efc7a52d49030f2d415c862d3091132d28acda2d15fda22d0604282d02178c2ce357c22cbdde302c904a722c543e3c2c88c7d42cb9cf1b2ce794872d109c662d34d1ff2d4c6a642d5828172d4db2ff2d2549722ccd691e29ea653d2a4c6c552a98bc912ab855392a7844b526e982642475b24e00000000000000003fb67f4b3ded3c1d3b1a94e23af4c7563aea472d3add161a3acea87b3aadadde3a9a263e3a8263103a67029e3a4768233a34bc213a0bf9a539ee115e39bc395c36d3870236cc78ae36c2fd8836b8920736ab769636aab6943698d7ed3682ed893679b4e2367a7291365b186336472212363bb5b0361c96c436067eb235e9c57b34bd3d5d34a4bfc334a653c034984b3e3497676c34943551348ce305347775f7346cfc4a345179ad344192553449aad83432870c34263c4a3408463733f3671a33d8dac133c7a38133b0821c33931c04333e01803319ea3832fc90e632ede97c32c8ab3932988fb232680535301bb8d52f3866652ce4da102cd52b6d2cbd93d72caecee32c8728b32c56496d2c1819292c44c1c32c79527a2ca9b0fe2cd6724b2cfcef182d19f64d2d2900692d22ee982cfdb845 (i-2048) else
  entry 32 0x2b1ed8dd2a831ffd29dfc230293619b92884800127c99c6127064bd82783b3922b3b9c8829c8a42028daa82f278651992631d7be25f1c7dd247c7340240cb81623c23fa92367cb0123804ba4236ad0e22324af0d230b424b22cbde6e22b2142a227f114422420cbc228e0f8f224a8e962231466621f9425621c42c2121bb952221809a5e218bea892180fc5221490c6b211d7dc620f38f2d20ee771a20ecf00120bdeac72aace033280ee1e425654ce9242807e92395ac3e2308c5f422a6508b222800f2248cc0bf244ec5b423e796bd238a6e5523577da322ec52cc22a870b5224e6b1321e0c29b21786760210bf73a20a1a8621fc6164b1fab1d991faae3861faaff391faa29201f668a4e0000000023c24a2923858fa4223eab8c21e58744223a4f73224cffe0217241721b536eba1abc77ff1a170bbc1a19964d1dfdac4e1d225b2d1ca7dac41c2254d600000000247dee6d22a9638a2358dae922bcc1001b1733bd1aaaba551b4efa411b4090c81e5a5fb71d7062d51cedccb200000000247dee6d22a9638a2358dae922bcc1911b1733bd1aa31a181b4efa411b4090c81e5a5fb71d7112db1cedccb20000000024ebed6d24a7bc12236ffbe4225a1f9922c7f4821dc863e81da2a1501db698081e2667231faadc6c1faa3bec1ecdc1e01e4d45dd1dbfaff70000000025fd1518256605212493b16a22fe13d21fab616b1e6083491e3f26311e6007481e87cd4e1e6eaa941faad7561f98339c1f17bae61e8e7a36000000002640fb8425516dcc24f2d4442403df4d20a7d7f01faabf7c1faaba7c1faa8d0020cbe8ee1ffd42051faaa7bb1faad2121fab02d71faa731f1f5e7af000000000305a1e1629671b0326475af925d57a3220d7da7820a4da8a20ab22411ff8120f1fab421a1fab154a2165bd32208b77eb1faae4b31fab2c2e1fab07861faae215000000003380d34728f6c02b26475b9925d57a3220d7da7820a4da8a2088f6881fab421a1fab154a1faaf37f20ec9fa4207b82291faae4b31fab2c2e1fab07861faae2150000000000000000000000000000000000000000000000002efa65c32dc4f6372a60c1872a6382ea2a655a372a6645852a6645b02a655a372a62984f296d0acb29700ed52971da332970f484296f13482969d02c27e0749227ddc82727da58f127d5de7327d13ec127cafcf127c3afd727baa4c627af9e0f27a3a75b267a7a4d268936b626975fdc26a576a926b1f91826bf3e7e26cb9d4a26d6a35126687bbe267c5b8a268f9ea726a2c35c26b5f91126c6386b26c2332a26d0287026dbb70c26e53d5226ea43f3268039002692d85326a208a126abaf3126a298e82741e85226c8ca1225f0042d2577a22b24c98f09241be1f1261dc4fd25ad9f702321e8d523f7875d2389a1ee21e37b1020005ad71faa71b81eb24ef60000000000000000000000000000000034bda9fa33b18c07329bed7e317c7b082c10173c2b209de92a2a386e292ca4e32827910c27b3f0b52787255325f7268425e5034c25da7ecd25c97ade25b602252597856e2492cbd1249773cc2494e691248bc54d24896d722484baea247cf3972471fd42246f813d245ff7ad2269397d227ae70f228ae70d2297fe5822af24d922b694cd22c665f522dfda292287f9d62296b28122ba5bcf22d9317523047aa12322dbf52379c41f2396d07523b40afa23ceb27523e65f9f232b131a2356d1ce24a1bdc5235f0e1b23812dce234610cf22f74d7122417b9421f629592160e43421016a2b236c04be2342f0aa22648fc2222382b4220553cc211c46a4209d565520166cd11fab148e1faa9a1100000000000000000000000000000000392b7c0b38a9f75537de3318370b2f4e36329b70354f47e12fecb5092ece3ece2dab90d92c8226ba2b5262d32a1bda6028dc612126a15266268cbcf0267e890e26627938264a7a392638b4f2258878bf257c6ff7257e4606256dfb74256abdf12564ee3e255bef6f254eab722547237d252aa1b422e4802722ea213823089bee2316eba02321fb782329c2a123494da32356b95823100a70232be3f223427bf22361398a2379998823a21a71239d24ad23bbc9d323d9f8d223f699f2241195a323b644ac23debc6624058611289d69ed24f921f323f1f0f323a2582822bc3cbb227afb7f2202990e2199a49623b22385237b923822d56d6222aa3f0521e1ba8821c964f920d61a9a20532a9f1fc448021fab2f8000000000000000000000000000000000392b7c0b38a9f75537de3318370b2f4e36329b70354f47e132af796232443c2131d632db31613cb830e96e13306b7f9f2fe587a02e938a1e2d38cd4d2bd5753a2a691a192931073629015045258878bf257c6ff7257e4611256dfb4c256abde82564ee3e255b2280254eab7225472387252aa1b42295e74f22acb6e322c2b80822cd1cd822ecc8db230a0a182322944d232e537e23100a70232be41823427bf22361398a23796a4223a21a71239d24ad23bbc9d323d9f8d223f699f2241195a323b644ac23debc662404c13e289d69ed249052fc23e11178238eb4fd22ac74e422692e1921d983a6217c6b3023b22385237b923822d56d8622aa3f0521e1ba8821c964f920d61a9a20532a9f1fc39cf41fab2f80000000000000000000000000397e703e381e3a4b374be50e36c26e9a35faf3d23566c7d23451f37632f3b13e3261c2d431f8a9d730d563d030dce24b30d6310930ad84d230f004ea30d1f66a30b1a33e308c93d3307dd484305cd946303d0962303f281830368f283017f521300eaefc2ffcb6ed2fdf15ad2fd6bcad2fb356a02fc91eeb2fa046fe2f9721e42f8ddd4f2f68a9922f6695cb2f3bd2772f2ff6702f04b17c2ec69acb2ec9b9c62ec2a9452e9bee242e1315a92e1519892e1140992dec4fdf2de94db72d5f9efc2d64b3672d61f7792d05e14f2f4d41732c786f4d2be5fd322de969302d4227fb2ce71d9b2c3655cf28fb7c122b151f7f2a5b958028cca1ef26d296fd235bb59022061ca00000000000000000000000000000000038b1424b3a9fc1bb39e2699c39514c123888f5b337f1bfe3371edece36556e193569ea8f33ae84ce315bebb331bda8e23028404a2efab7842ac281a72aa482f82a5c92522a397d1f2a77d8732a5ddbd32a063f2029e4215a29a5c786296a844d29a73efe299e56cb296b33b52969484f293008aa2b4faf7b2b5c379f2b57122c2b67ab862b7a0d1b2b80feda2b6be46c2b5b932a2b68da7a2b57d1dc2b37b4362b52716b2b5be86c2b428b5d2b2dc2242b0b245e2b13230f2afb91e92ad7e0482ab4d7af2a9bf7812a79d85f2a361c4c2cc11b632bdcffa92b2320632a91b9762b8cc9522b15687d2ab18ed32a32295829e192c629371f4228a50584282ef3ac27950ca026d0c54f257cbe1924bc4e4223b6fda022831daf0000000000000000000000000000000038b1424b3abf5da03a286739396bd11d38d078db38098bba3733ab2a36690ec035c71e2833d337d93172ad3c31dc7d71303cb9e02f0a24c52d845a542bdf28d32ae5f0552a7f566b2b03481d2aa3f6782a5b19cb29f7378c299043ca2921b780299e1117297489782926e4c02915127f28c6bedc28a53a06287f7c2c283a3488280eb1902802847d27b50fb7279509e72751ab8c26fff8af26da6be82692069b27114c0c26da3f4426a9da85267827c1264c07d62610d7a425fb0d1b25c8232425a2c7952c1ce3ed271de701262ac6a125aeef4b252432262499e5362401708726d326a226836bca26319da425b7964f255adab924eb885924881387242bb5b723a78c8422afb4d1223522ce21c18bf8213394fe209afc9a0000000000000000000000000000000035ab529c37c4d28b36efc602364fb6e73575ef6e34cb625632a034e32fdd20132e26f1352d0815972b6092652a903f0a2a33a35029e2f1a42aa28ee62a3d54ef29cf1a76299b8cd42929026628b8136c2946d600292f09632911948e28c0f2c928a1067828793133282915c1280fbdb527bcd9aa27b1b4f42791707d27450961270fce9c26d06fc926bff2d32677e3ce26e8df0226b1e52726829a4e2644d6bb260b28132600aabd25c2f698259bb01b319311be2a4ed7612629d6362616e36b25889eef2500cd22249b035924074426236fd14922e782352631b3f625b237eb24feb516248c75d02416145723b42a4d2342eb5722cd41e522339c33214f702620d924d820457b3e0000000000000000000000000000000035ab529c378b404836bac11d361b92a13543a73d3499befa325d40622fdd20132e26f1352d0815972b6092652a903f0a2a33a35029e2f1a42a8edded2a2f830d29c405f3297dc4eb291ec0c8289981e82973050f2926cb7b290a677328ba28f2289ab0b228736791282bda98280a5d1827b6ef6327a83029277e237627421b8e26fdc14326bd6cbc26871016267364d426d62c6f269be0d7267127cd263ea0e3263781a425fdec5a25ea186b25b6bf50310a271f2a11833a261db5d7262997b12563ace824dd82832474a60923e30f5326dff060268e88a1261b4289259c18fd24feb516248c75d02416145723b42a4d2342eb5722cc847c2236337f214f702620d924d820457b3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a6722161a1695fb19e81dc71ace1d8a1e4804821c7cd722000000002827b4cf26f1107425f0cf5c25cf9c941ac1086f1a392b621ac225a01faaf05c1f1902a31e85ecda00000000287ec7012736b9862642961e262f050d1b000cfd1a5c81961b142f9b1faac9ec1f4a74e71ebb011a000000002a83d5862872a2d41faadec41ee698401fa506e41faaa5951e68202a1d6c0f7b000000002970a4e727e649a01f7d2f7f1e6c2c1b1efdb4ad1faad5b11fab13411faaa7cc1faa482f000000002a34041929969bcc20eb01f81faa540a1f3cc3581faab6ef1fab6a2d1faaaf241faa4db700000000000000000000000000000000230ba5c7218f267d1faa8ecc1faae42b1faa65511ef808c8000000002bc7b3742a75137b238b3f142101c2d920c9f8c51fcb745821159f4520087d5d1faab82100000000341a18af31bb90222c4870302b61577f23334c7122a2b7cb21abcc8020d886fa20058645214ff10d2043a56c1fad695d0000000000000000000000002ac7092d2b03da4c2b02d8de2a7f2ff1252744d224622466212185901fab19491faacb5d000000000000000036de99322d4818f028ba9b9528b9e6a025b5a4ea23973ce02289c5a02439a5cc22c02d2721b4ca77211e9e1400000000000000002d4771e72db08ed52823fe4428a3c497293d4110239f3d2d22908988244a539022ee430821e329b9214f473300000000000000003da2bb78363378172dca5b8b2dc467892dc797de2dc09cc92dc09bfa2dbd6c842db66dda2bf2b6482bef60332bf8f51c2bf146f82bf6163d2bf8a2f42be86eef2bf425852b5ef7e02b5c62792b55223d2b686d0d2b677b412b6ff8af2b56fc832b5ec2d02b560b7d2b5a0bc52b6ac93e2b6b04472b682dae2b6286ab2b59a82a2b5d6ad12abda5b92ab6011d2abadd482ac98fc42ad3c9b42ad9896b2adb291a2af0b9152ad7ce482ad5aebd2ad9b1e72ad59da92ad5073d2ac8f1ea2a9cc4d62a93f99d2a9496a72a8fde222a169b152a3b658c (i-3072) else
  entry 32 0x1faa8abe1faaf8ed1f1797241e41ccc51ca717fc192e6b101859c4d6000000002078eacf1fab05711fab05701fab05701faa80151eb8dc4a000000001eaf667c1e0cd6131d3ac42f1cabe3491c364fd21ad1eb631a5f8c490000000020b6a10c200f4d4d1fab5fc51faf1cc51fab26f81e5af19c1d7144271eba64be1de72c781d5888751ce02ca31c605e2e1bdc3ef10000000020b6a10c200f4d3d1fab5fc51fab1dd51fab26f81e5af19c1d7144271eba64be1de72c781d5888751ce02c611c605e2e1bdce5850000000000000000000000000000000021e603d320282841210a24c01fb6cf8d1faad8981eab1bdd1da9ff261c94cf530000000020f55fec20b98ec91fab05711fab05701fab05701faae6251f5fbd581fab09151faa40af1faa6b0e1f7abc001f1095631ea0bd8b1e2acb3d1db27a1b1d2d042f1c9dd6080000000020d4af892165945420e382361fab1dd61fe120531fab646d1fdf6f3e1faab1eb1f1c262c1fab0e0a1faacb121f4dc8471ed44ad91e54e6d41dd17a4f1d41d83e000000000000000000000000000000000000000028d7d60125520b872172790725bbabef24986c3d22ad1b2a213331b6205c88cc1fab41c81faa9f2b1faabdbf1e8612cc0000000022e97302210ab8c0219632c4218a284b205daf221faafd5a1fab1dd621be0e5c1faab3cd2118ebef206545711fab52321fab35901faad86c1faaf1c01faa61a91f98fab91f165dcf1e8b27c31df6d756000000002b643f802461c22e21a098c622332160211407d6209af0be202e05b921fd232f2057d7792233cfd12110a4d42047791c1fd8964d1fab4d161fab38e11faa98ea1faaf1811faa91571f248bf21e8fe0b7000000002b643f802461c22e21a0995322326793211407d6209af0be202e05b921fd232f2057d6f5221bae382110a4d42046caf31fd8964d1fab4d161fab38e11faa98ea1faaf1811faa91571f248bf21e8fe0a7000000000000000000000000000000000000000000000000000000000000000000000000000000002e2611bc2d8836762c7d0da62bdc9c112b4da7bc2aa5ebc329a6a9eb293bc4092961591b29931a27299c1a5129d13f9129b0e51c29da244329bbb13b29b569132998e4b42996ef8f29ac11eb29a79bae29837521298b5d66298627e22967fbf529623f08296059c72968925e296373fd29407d4b293c06cf291ce2ab28faa7c2290463982901a82828de78d428e478fe287230bd288b06862894665428917e49287155522809c10d27c8bf662e21f9122d87febe2d2737962aebe46f2b5c9fa92bc680a32b5148392acde31d2ac245b62a1b04ee29d3edca292a3a9728a18e77282144cf2773008425fe63d52548b3e42452de232332c3ba21e1859c000000002f56894f2e63a2c22ded60662d8aa87c2d14bd762c93767b2c0a808e2c5c9d432bedb2ed2b9f65472b31dc342b0307f02a12e0ac28a999d027b5bdf22442901c240b683823f31c4d241a8221240eedb123e278b923d6f70723cba3bc239ea9d02399f483236b437c23672fce23351931234b010223192a0b230f75bb22f177a922b798ca22b4c85c231540482461c5462498674b24b8d58a24d6ed1824e7f61d24e787e824e9e91324f2396424e094b724f140b224dd16d124d1289c248c768f247e9fd129093019288f0789272df3ff27925dab27f713c928793d0828140d7927efb00127bb7007275426172705d57e26a545b9262aa40125a55d65253c4ac124ebff13246b1b4723f060bb235492db22af4de521ead2942128905420202f61000000002f7e21162e8b461c2e13bbe82dafc02d2d3911eb2cb6a3462c2b4b4d2c7cc1512c2c697f2bbcfe262b69dab02b4fde6b2a58bb3e28e1a33927e5df0d2633e37924bfb433240f020c246b3a07245210e5240bdb7c23f3e8c423e24a94239e8430238b4b02234d61b52342c0192306318422f00cee22dc23772299296822877a3e223981fe21efe76821e0dbf321a3d2d021ffd4da21f4683121b0126e217d38a42174c3d0214ec91f21583f4e2123794e20f2c23420cec9b82af5817420c356ab20ad0910249110d023cfe4f123b871e9242e57df24aad4e624baadd8243888d923feb6c323c6cc0d2343bdc722e874d522917ba7225268f821d0a12f216a757820fc64e62088e4ef200f35951faac8b01fab14991faad4a61faaa4621faa2b140000000000000000000000000000000000000000000000002bfe3e4b2bb4c4042b1ed8dd2a831ffd29dfc230293619b92884800127c99c6127064bd82b6ac83d29f2af08290275892791371e26e4fac125eb3c2f247a5a1623b7f6272357b36122f6c76d23b0ce30239a044423532fc4233bce0022f6d92022e373fc22a942792291d42322c52425227fdfd4226bf9702228deba2219e1c221e81c8721af58c421c79fd321b2b5be217b2454214dfbf221206d3021191d292129755d20f5bd4520cf38a12d10d1e929eee47120d4f44e271012b624839c4723ee9e6d2365646022d8861f221d447621b79c4424747e24241ec8be23aef2ae237ba092230f9a4c22931c61223c8c8a22014ec021980693212a8ba020b96f5d1fc6165c1fab1d991faae3861faaff391faa29201f668a5c0000000000000000000000000000000000000000000000002bfe3e4b2bb4c404 (i-4096)
def cap1_7 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (PackedSmallRibbonCues1.atIndex 1024 16 13 4 11 8 0 0x66d1b2006554bad0000013a400b5689a000d6acb9b0158d4b96033ef918e00000158400007d17c00007d37300007556900006cd630000015590154ecd5300f66c94f013868b4a0005353410000015370174d4d3100f65492d013834b2804fee5120096001516029484f0f00f5fcb0a0117bcb0502dc24efe00076d4f40000016e90000012e00272150d80000010d00080c30c801416b0c00000012b70000012ae0000010a600c13b09e01416b09600000128d0190f0e8601821307e00000127501d188e6e01e30f06600e0ab05e025288e57000000e5000007504800006c446000000a41000000e3a01b4bcc3400d61c83000000122700000002701b4a0c2100d5f481d00f78c8190000000190294a4e1200d5ec80e011784a090000012000 0x323a4248545a626e7a8498a6b2c8d4006c0ea5a8e6388a218820a8d369347a2cd65f250023d3ab161b5de317a785432101012145a5a128394a40886018c6b4a0c51882210c03214e0e07040100050e173459886f563d240bf27c9f27c9f27c9f27c9f27c9f240021491284b1a6bacc02020202020200000000000000000000000000000000bf6332da8d76d379c4741d8789ec7da048421c8a800000000000000000082000000000028a2800000010c4310c430641910c4310feffbfeffbc002249b10a5a09b0aa279c510308280dcba5450569ad872a45cf524c50244331d51753da119e12080381a0b0481c0c050180800525475153f4f5374d5314bd2ffbfeffbfef000892ce55e96cd6e95e6d434a140dcb8721212347470be1ec498aa080e41992ab19a8366513e2b1c0d000104071e53b00104f268e54c17b71a11972a7bcb3de23d3e900017e386acd9b160bd7a53c58788008c22e6b12818860090a8a59ce820c410900020c684e16203450404040010410697426ba0aa3a8ea3a8ea3800a3a8ea3a8ea3a8ea3a8e8d31a40008b1362b4608d51f6454000000000000000000000000000001169b56b05aafb8a80000009885725f4c3926130074716e757689900000000000000000000000008797a7b9c3e3ff0004080c1014181c2024282cb75b7591afdbf9000a141e28323c46505a0000000874ba9d72cd77c0c00000000000000000000000000000874ba9d72cd77c0c000000000000000000000000008797a7b9cde3fd00060c12181e242a30363c4248d55b7591afdbf9000a141e28323c46505a0000000003a9fd169954aed9aef818000000f1b305490f18243030069cf9f4ed8ba9d7f7000c1824303c4854606c788400000ea7f45a6552bb66bbe0600000000000e18aa4670a8e0e019f1e1c38f3ebd1f4000f1e2d3c4b5a69788796a5b4c336475a6f869fb8e1fc00070e151c232ad96a4364848063b7568cf9f3efe100000000000000000000000035f766728092b6c602020200000000000000aaaaaaa0def7bdef7bdef7bdec00000000000000000000000000006b1c61c625c76296e95e5d21c0a6420022246a6440c7e47379bd1eb75bb9e0f179bd9effafde0010108100359771f99f68f381cc86484444666800bab83430563634d8076274880e1a4074e1a344c684008884204000024642a5a1282106118c220008f58000000000000000000000000000000000) (i-0) else
  entry 11 0x5e2bc578af15e2bc578af10002a45a8c91be3dc8a93b2c662cdb9eb486a4580b4f3ee66cbc80014e2dc648dd1ee44c9a96130e6bcf1a395e2d3da7b4f69e000538b71923747b91326a584c19af3c68e578b4f69ed3da780014e2dc648e11f246c9f95f3026a4fda3d66af24e598b2de584000a716a32c6f8f722e4f4ac97d34a7ed1aa7d5ced75e4bc9792f25e480014e2d4648df1ee45c9e9592fa694fda354fab9daebc9792f25e4bc9000284598c51b2374708e31ca3ac768f11ee3e47e90520e4348a91923e48c9492f2664e49e94128e53caa95d2ca5bcbc97d30670ce19c338a714e59cd3ae77cf59f53fe82d0ca2546a8c520a4f4c69dd46aa7582b7580b256a2e05ddbf54a28b5089f73be72cdd9af33a63cb795929a000508b118a3646e8df1c2394748ed1e23d47b8fd20241c8591322e474909252564c49a93927e514a59532b2584b59732f25f4e19c138270ce29c7396744ec9e13d67e502a0f43e8ad13a3548a96535a7f532acd67aef62acfdb6ba17bf09e2cc598b31662cc598b31662cc598b3164000a11623146c8dd1c238c728e71da3c4798f71f64048290b2224648e92124a4ac989352724fca294b2a6564b196b2e25e4bf9c737e704e19c538e72ce89d93c27acfca0541e87d15a2746a9152ca6b4fea6559acf5dec559fb6d73af7e13c598b31662cc598b31662cc598b31662c80000022c4d8ab17e34c768f11e63ec7f9012124348991923a48c9392b2624d49c93f2fa5fcc298931e654ca99b33a694d49b3376704e39d13b278cf79f940683d0ea2944e8d523a574d6a054cab359ebbd87b4149286d029eb3b672cd99af33a63cc197f2e6584a794727a0000008b1362ac5f8d51d63c4798f91f63fc8290b2224648d91f2464a49793126a4f4a194930a61cc699132665ccc99f34a6acd89b7382724e89d93ce7bcfca0341e87510a2b47692d2fa71512a8d5eadd5fac8da8b8b78702e2cc598b31662cc598b31662cc598b31662cc590000004889f15e3046b8ed1e23cc7c8fb1fe41c8691122e46c8f9232524bc9893727a50ca598530e634c899332e664cf9a53566c4dd9bf392744ee9e33de7e503a1144688515a3b49697d38a89542af56eafd646d45c5bc38171662cc598b31662cc598b31662cc598b31662c80000022c4c8a917a3447282704a08c118210520941182103e0740d81b0860642184308610c0008311e284598c51ae39c7e93b29e59cc39b13c683d4d9d533660cb99692b654ca594327a4d49780010623c508b118a35c738fb21e53cb398135a76502a8d6cb1662cc598b31662cc598b31662cc59000000428931462cc628d71ce3e49d94f2ca614d59d940aa35b2c598b31662cc598b31662cc598b3164001a93526a4001a93526a4001c538a714001c538a714001e53ca794001773ca794f28003ba82504a090006ed04a0941200104a09412824001093328d51aa3546a000001073328d51aa3546a0000013b4129a534a694d20000013940a9a534a694d2000000c91c23e49b96937ea9d53aa754ea9c000001823547692329e6452faa754ea9d538000003046a8ef246534c8a5554ea9d53aa7000000668e72825e50eaf15e2bc578af1000000638db256574ebaf15e2bc578af1000000638db1e64a4ad9d75e2bc578af15e2000638f526269535b4f69ed3da7b4f0003047491d2f682da7b4f69ed3da78001823a48d979406d3da7b4f69ed3c0008b1362a45d8e51fe4b410821042084108210420840f81f03e07c0f81f03e07c0f81f33a674d39a735a6dcdc9bf39673cea9dd3ce7ccfca0341685d11a2f47692d2da6b4faa3d51ab959abb583b1d08610c2184308610c2184308610c2184308610c2184308610c2184308610c218430860004789f16230c6c8f322e4649091f24649c9593126a4e49f94329253ca99592c259cb79712e25e4bf98131262cc699333a684d39a735e6dcde9c5 (i-1024) else
  if i < 3072 then (PackedSmallRibbonCues1.atIndex 1024 16 13 4 11 6 3 0x5ca0c280000055ec01ec192ee0117d497300fdca6b6800000558c0169912be00f67895b052c924ab852adc3544000002a8e00f5b0943009be459f0346d834e0000002a5c00f520b29007b6a492809eac347c00172823e000001515007b24488829e4d2434027729e0c0000014fc005a6847c02108f33c800c408dde0021d0aea0000008710025251b7c016bd0db8015804ad70e85a0668800000531c00e8b918600b5bc6c0009bd255d8086e53ad000000295400d48caa5006af645082860a22743a167192e00000148d0000000468000004a100000024f6000001471000000a3380000051740000028a6000001449000000a1f80000050d4012a28c6400960c62f007bd44158086e53890000e3a436000001212005aa43078035b3202c1533b140c000accc000 0xb96e500000000e53ccfb3f50141d0b445174751fb874321010125410a66420000222468c2481c824e4da870ffcb5e3c0b96e5b96e5b96e5b96e5b96e5b96e5b94000000007a78787ab676567a989a9cdc985630135acdbceb98a73202051895a5919409101001109b96e5b96e5b96e5b96e500000334003c5034250bcbaba76545410347a45c9414c310401214cb50a14300414b5b2ff3a1e54db96e5b96e5b96e5b96e5b96e5b96e580400000cb03757a458951cc3204011014787634543476dad91d50f28710100110bf33b96e50000032cdf3cd0742d0f44d1546521495296545410347a76545659c899a875443100a510dcbb6a8c87ed96a43648480b96e5b96e5b96e5b940000000000d73a4ed3c4f5edc9654321012125a7f0001cb49a6dd9249e59a420a30a2bcb3e10401d771372dcd514c377716d6d6965635d5700000000d5e9ebdb6c90000494053d63441041b41cc418c2100421190e400f5f10a5e97122c7188355b96e5b96e5b96e5b96e5b95db6cc000000031cd7101210121032367828a7beb1a21aac9aa4986418820298ec1420408b10183c99828406080800b96e5b96e5b96e5b96e5b96e5b96e5b9400000bb12b56a41cc528c41080066222246866422200299ceffeedb8853480f5b18c66b79434920a3d7b96e5b96e5b96e5b96e5b96e5b940000000000000000000000000000000000000000065f2e00f2f97cbe500797cbe5f28032f97cbe5f2e006a6098260982609001a97be098260982609000000019765d9765c005ade78d6358d6358d4005059b8d6358d6358d635000006459765d9765d9765d97000005d6179a6699a6699a669000005ee0f9a6699a6699a669000004a59565d9765d9765d9700000000fd50d736ae49a9ea7a9ea775400000e13e53f5bda9906a7a9ea7a9ea700000334fd3fd0141d07490410022934892490000490a7632303012347af183020400a152c64e214c78b0e0c954aa552a954aa552a954aa552a954aa5400d280000cd71b95cae976bc5e6f77dbfe0709df58d14418e768aa664444220044631ad739ab418e51027101adbefbefbefbefbefbefbe) (i-2048) else
  (PackedSmallRibbonCues1.atIndex 1024 16 13 4 11 6 2 0x94b477f00f66097b0006a4b760006f417600000156c00000156200000155800000154e00000154400000153a000001530000001526000000f1f0001ac11f0001ac11f0001ac11f00000131600f6749120138b4b0d0008b410d0000015030995848ff01172cafa0c48a8af50008b40f50000014eb00d5fc8e701789cae20008b40e20000014d80040e48d40020a06d100206c6ce00400aac90000012c0000474eb908026c8b50001eccaf0000010a70094dc6a400f6b48a00118b4c9a0008b409a00000149000f60c88c01788ca870008b408700000147d00d554a78013760a730c689ca6e00000146400000105c00000145200000144800000143e00000143400000142a00000142000000141600000140c00d57c80800f7408040b1b588000 0xda2480000004aba763412101036702a94a5294a5294a52946f5bd6f4006d6078b62d8b62d8b62d8b62d8b62d8b62d8b40073e2d8b62d8b62d8b62d8b62d8b40073e2d8b62d8b62d8b62d8b62d8b40059dc18b62d8b62d8b62d8b62d8b62d8b62d0017d7762d8b62d8b62d8b62d8b62d8b62d8b400545a379e2d8b62d8b62d8b62d8b62d8b62d8b4005356164dd78b62d8b62d8b62d8b62d8b62d8b62d0012f5859375e2d8b62d8b62d8b62d8b62d8b62d8b400000000000001af5ebd7af5ebd7af5ebd7af5eb358000000004462b198ec66371d90c8e532f54567898743210104a0e6398ea8cafcdc9208b62d8b62d8b62d8b62d000000000043511455197dacdfeebdcc97609418a418840314c631903212b85aaf51861000238b400000000010d445154651d4852148d274ad2feca64204caa8888869a2e598a4180642a1668b62d8b62d8b62d8b62d8b62d000000005716457024668aa882442024410514534e320a29a72cbbe5ad6d7c6319d6b5adc0200001e2f57cbf5ff0384c3623158bc763f230c309183489532791a550ad73100714277889bca976071851240aba671659030618077736d6965635f5d00000000eff5f9fd926d24890516125852121012147830c49659e9aee30a206102008b62d00000000003f50341d0d43d154651b47521965610145a5432126a8e408020088665c2aa8b62d8b62d8b62d8b62d00000000003f50341d0bb524e52082110022114ca45cb41cc310c032154d11574e55ea30c20004668b62d8b62d8b62d8b62d8b62d8b62d8b62d00000000000000000000000cfcfcfcfcfcf0081e358d6358d6358d6358d635002018d6358d6358d6358d6358d40033ccf33ccf33ccf33ccf001c79a6699a6699a6699a669001c381e699a6699a6699a669000000000033ccf33ccf33ccf0017b816a7a9ea7a9ea7a9ea70013b56d796d62da66a7a9ea7a9ea7a9c000000033ccf33ccf33ccf33ccf33c00001315ee19b96e5b96e5b96e5b96e5000004857770e73b96e5b96e5b96e5b9400000f340cff40d0988886442220244488b87434321014347aa9b8653203124df) (i-3072) else
  (PackedSmallRibbonCues1.atIndex 480 16 12 4 10 5 0 0x4de800009b40000135600002688019f2ce80000994000013160000260800004bc80000970005e4ed2000025800c2a2ad8004e457000848a60000212c13371a40021a8400420cc74082f90d8329041702eb242a07ef4a4a00de8094000048e0000091306dcc81e0bde982401bd004800009000 0x178bc5e2f178bc5e00c8ef77bbddeef401bddeef77bbddeef40193deef77bbddeef77bbddeef77bbd0064f7bbddeef77bbddeef77bbddeef40000000005e2f178bc5e2f178bc016707bdef7bdef7bdef7bde00546ffbddeef77bbddeef77bbddeef77bbdde8000000000005e2f178bc5e2f178bc5e2f178bc011794d3f07bddeef77bbddeef77bbddeef77bbddeef77a0089c9e9779dcef77bbddeef77bbddeef77bbddeef77bbd0044e4f4b0102244891224489122448912244de800000000000000000000006d359a4d267746db82c85004033150bcca88666644222006444228864442200211f1f1d1d1b1b1b191900edf1f5f9fdda4912002d2634383c42464c52585e646c747c860400b2449640e288186000cae69e864220020002222687776700e1d9d1c9bfb9b1a79f978d8598765632101010126b1ac6b9f28d2fcab8e0deef77bbddeef77bbddeef77bbd00000000000001e6f57bbedfaff81c1e130f89c5e371fa868a644222200222ce45665c8e88de6543ca140deef77bbddeef77bbd00000000000001e6f5) (i-4096)
def cap1_8 (i : ℕ) : ℕ :=
  if i < 4096 then if i < 2048 then if i < 1024 then (PackedSmallRibbonCues1.atIndex 1024 16 12 3 4 0 0 0xd1021a204023e8687d0d0fa1a1f4343e804790d0f21a1e4343c86879008ea1a1d4343a868750d0ea011c43438868710d0e21a1c40236804690d0d21a1a4343486d64008c001170022c00454008a00113002240044400880010f0021c0043400860010b00214004240084001070020c004140d0281a05002080040c0d0181a0300204000080d0101a020340400008008081a0103402004000 0xdddddddd0dddddddddddddddddd0ddddddddddddddddd0dddddddddddddddd0dddddddddddddddd00ddddddddddddddd00000000120000000000dd0ddddddd000000000000ddddddd000000000000ddddddd000000000000ddddddd000000000000ddddddd0000000000000ddddddd0000000000000ddddddd0000000000000ddddddd0000000000000ddddddd00000000000000ddddddddd00000000000000ddddddddd00000000000000ddddddddd00000000000000ddddddddd00000000000000ddddddddd00000000000000ddddddddd00000000000000dddddddddddddddd00000000000000000dddddddddddddddd00dddddddddddddddd000000000000000) (i-0) else
  (PackedSmallRibbonCues1.atIndex 1024 16 11 3 4 0 0 0x9e00274009c0026c0d1b002680099002600d18034600d180346000970345c0d170345c0d17002580d16034580d16034580095002500d14034500d140024c0d130344c0d130344c0092034480d12034480d12002440d11002400d100023c0d0f00238008d00230008b002280089002200087002180085002100083002080081034040d01034040d01002000d00034000 0xdddddddd0dddddddddddddddddd0ddddddddddddddddd0ddddddddddddddddd0dd0dddddddddddddddddddd0dddddddddddddddddddd0dddddddddddddddd0dddddddddddddddd0dddddddddddddddd00dddddddddddddddddddddddddddd00ddddddddddddd00ddddddddddddd00ddddddddd0dddddddddddd0dddddddddddd00dddddddddddddddddddddddddddd0ddd0ddd0ddd0ddd0ddd0dddd0dddd0dddd0dddd0dddddd00dddddd00dddddd00dddddd00ddddddddddd00ddddddddddd00ddddddddddd00dddddddddd00dddddddddd00ddddddddddd0dddddddddd0dddddddddd0dddddddddd0dddddddddddddddddd0dddddddddd) (i-1024) else
  if i < 3072 then (PackedSmallRibbonCues1.atIndex 1024 16 11 3 4 0 0 0xd140024c0d130344c0d13002480d12034480d12034480091034440d11034440090034400d10034400d100023c0d0f0343c0d0f002380d0e034380d0e03438008d034340d0d034340d0d002300d0c034300d0c03430008b0342c0d0b0342c0d0b00228000a0022400880021c00860021400840020c0082002040d01034040d01034040d01002000d00034000d00034000 0xdd000dddddddddddddddddddddddd000dddddddd00d0ddddddddddddddddd00ddd00ddddddddddddddddddd0000dddddddddddddd0000dddddddddddddd000ddddddddddddddd00dddddddddddd000000000000000000dd0dddd0dddd0ddddd0dddddd0ddddddd000dddd0ddddddd0dddddddd00dddddddd00dddddddd00dddddddd00dddddddd000dddddddddd00ddddddddddd00ddddddd00ddddddddddddd) (i-2048) else
  (PackedSmallRibbonCues1.atIndex 1024 16 11 3 4 0 0 0xd1c034700d1c03470009b0026800990026000970025800950025000930344c0d130344c0092034480d12034480091034440d11034440d11002400d10034400d100023c0d0f0343c0d0f00238008d034340d0d03434008c034300d0c034300d0c0022c0d0b0342c0d0b002280d0a034280d0a0022400880021c00860021400840020c0082002040080034000d00034000 0xddd0ddddddddddddddd0ddddddddddd0ddddddddddd0dddddddddddddd0dddddddddddddd0ddddddddddddddd0dddddddddddddddd0dddddddddddddddd000000dddddddddddddddd0000ddddddddddddddddddd0000ddddd0000ddddddddddddddddddddd000ddddddddddddddddd0000dddddddddddddddddddddd0000dddddd0000dddddddddddddddddd0000dddddddddddddddddd00000000000dddddd0dddddddddd0dddddddddd0dddddddd0ddddddddd0ddddddddd0000dddddd0ddddddddd0dddddddddddd000ddddddddd00ddddddddddd00ddddddddddd00ddddd) (i-3072) else
  (PackedSmallRibbonCues1.atIndex 480 16 10 3 4 0 0 0x27001340098004b034580128009200480023801180d0c0045034281a140d0a0044034201a100d080684002181a0c0d0606830021001040d0206810340801000 0xddddddd0dddddd0ddddddd0ddddddddddddd0ddddddddddddd0000dddddddd0d0dddddddddddddddd00000dddddddddddd0dddddddddddddddddddd0dddddddddddddddddddd0dddd0000000000ddddddddddddddd0dddddddd0dddddddddddddddddddddddd000000dddddddddddddddddddddd000000dd) (i-4096)
def cap1_9 (k : ℕ) : ℕ :=
  let i := prevIndex1 k
  if i < 4096 then if i < 2048 then if i < 1024 then entry 1 0xffffffffff7fffffffffffffffffffeffffffffffffffffffffbfffffffffffffffffffdfffffffffffffffffffe7fffffffffffffffffffdfc003f8007f000fe001fc001fc001fc001fc001fc000ff8001ff0003fe0007fc000ff8001ff0003fffffffffffc0001fffffffffffe0000ffffffffffff00007fffffffffff8000 (i-0) else
  entry 1 0xff000fe001f8007e003fc007fe003ff0000000007ffffffffff8000000003ffffffffffc000000001ffffffffffe000000fffffffffffff8000000fffffffffffff0000001ffffffffffffe000fffc01ffffe007ffff003ffffddddddef7bdf9f9f9f9ffcffe7ff3ff3ff3ffbff7feffdffffffffffffffffffffbffffffffff (i-1024) else
  if i < 3072 then entry 1 0x7fffc00000000000000ffff800000000000001ffff0000000000007ffff8000000000003ffffc000000000001ffffe000000000000000fffff800000000000003fffffe00000000000000ffffff80000000000003fffffe000000006738e1c3c78f87c3f0fc3f07c03e01f0000000000000007ffffff8000000000000003ffff (i-2048) else
  entry 1 0x7fffffe01fe0fe0fe07fc0ff81ff80ffc07fe00000000000003fff80000000000007ffff00000000000001ffff80000000000000ffffc0000000000000fffc00000000000003ffff00000000000007ffffc000000000003fffff000000000000fffffc007e0fc1f8fc7f0fc3f0fc07e03e07f01f80000000000000 (i-3072) else
  entry 1 0xfe05fc0ff03fc3fc0fff01ff83ffc03ffe01fff00fff80000000000003ffffc000000000000fffffe0000000000027fffff0000000000006ffffff00 (i-4096)
abbrev rowMode1 : Sea.Mode := ⟨1117,48,45746,by decide,by decide,by decide⟩
private def prior1 (k : ℕ) : Sea.Cue :=
  let j := prevIndex1 k
  ⟨cap1_0 j,cap1_1 j,cap1_2 j,cap1_3 j,cap1_4 j,cap1_5 j,cap1_6 j,cap1_7 j,cap1_8 j,false⟩
def tilt1 (j : ℕ) : Bool :=
  xor (decide (cap1_9 j = 1)) (decide ((0x400080000000004000020000000000000000800000000000000000000000000000000009000000000000000001b000000000000000001e00000000000000000000000000002000000000000000000000000000000000000180000000000000000060000000000000000030000000000000000020000000000000000080000000000000000180000000000000000e0000000000000000380000000000000000000000800000000000000000000000000000100000000000000000020000000000000000004000000000000000100000000000000000800000000000000004000000000000000000030000000000000000000e000000000000000000038000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000800010000400020000400002000000000007f8000000000000000003fc000000000000000001fe0000000000000003fc000000000000000007f800000000000000000ff00000000000000800000c000000600000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> j) % 2 = 1))
def rawNote1 (j : ℕ) : Sea.Cue :=
  if j < 1885 then
    (if j < 1648 then
    (if j < 1493 then
    (if j < 1408 then
    (if j < 1377 then
    (if j < 1348 then
    (if j = 1347 then ⟨53231545,4641,530062,672122382,5896604253,66542917894,1270883996,357,13,false⟩ else prior1 j) else
    (if j < 1349 then
    (if j = 1348 then ⟨53231545,4355,484162,781618039,5595540985,58014706093,1467779781,335,13,false⟩ else prior1 j) else
    (if j = 1349 then ⟨53231545,4095,446170,960758540,4985466585,47955284325,1789870268,117,36,false⟩ else prior1 j))) else
    (if j < 1406 then
    (if j < 1378 then
    (if j = 1377 then ⟨13280800,4667,528355,675608578,5886844161,66233000386,1277153274,359,13,false⟩ else prior1 j) else
    (if j = 1378 then ⟨13280800,4355,482927,785173245,5585689140,57774238171,1474172406,335,13,false⟩ else prior1 j)) else
    (if j < 1407 then
    (if j = 1406 then ⟨84947,4667,537529,657447906,5937000031,67879836539,1244494360,359,13,false⟩ else prior1 j) else
    (if j = 1407 then ⟨84947,4355,491511,761378224,5651039361,59422667996,1431386109,335,13,false⟩ else prior1 j)))) else
    (if j < 1489 then
    (if j < 1431 then
    (if j = 1408 then ⟨84947,4095,453103,930920219,5059988016,49381697754,1736224520,117,36,false⟩ else prior1 j) else
    (if j < 1488 then
    (if j = 1431 then ⟨533,6339,450486,896266048,5277679648,51148546450,1673919121,41,13,false⟩ else prior1 j) else
    (if j = 1488 then ⟨53231545,5473,681164,546342774,5572608689,80051886140,1044670850,421,13,false⟩ else prior1 j))) else
    (if j < 1491 then
    (if j < 1490 then
    (if j = 1489 then ⟨53231545,5395,670022,550918764,5621416020,79465262407,1052901590,415,13,false⟩ else prior1 j) else
    (if j = 1490 then ⟨53231545,5317,657757,566256948,5581397072,77559985286,1080489513,409,13,false⟩ else prior1 j)) else
    (if j < 1492 then
    (if j = 1491 then ⟨53231545,5291,647861,582158337,5521855521,75678613417,1109089586,407,13,false⟩ else prior1 j) else
    (if j = 1492 then ⟨53231545,5239,637219,600573737,5452718512,73610452324,1142210317,403,13,false⟩ else prior1 j))))) else
    (if j < 1570 then
    (if j < 1496 then
    (if j < 1494 then
    (if j = 1493 then ⟨53231545,5213,623630,626306362,5356416912,70902461957,1188489644,401,13,false⟩ else prior1 j) else
    (if j < 1495 then
    (if j = 1494 then ⟨53231545,5161,606461,663524994,5216742214,67319730544,1255423066,397,13,false⟩ else prior1 j) else
    (if j = 1495 then ⟨53231545,5083,589943,705986290,5057645068,63649652644,1331780824,391,13,false⟩ else prior1 j))) else
    (if j < 1568 then
    (if j < 1567 then
    (if j = 1496 then ⟨53231545,5057,575244,830942826,4442934647,54847330804,1556469035,145,35,false⟩ else prior1 j) else
    (if j = 1567 then ⟨13280800,5473,681164,546393465,5572127070,80045337594,1044762027,421,13,false⟩ else prior1 j)) else
    (if j < 1569 then
    (if j = 1568 then ⟨13280800,5395,670022,550918764,5621416020,79465262407,1052901590,415,13,false⟩ else prior1 j) else
    (if j = 1569 then ⟨13280800,5317,657757,566256948,5581397072,77559985286,1080489513,409,13,false⟩ else prior1 j)))) else
    (if j < 1574 then
    (if j < 1572 then
    (if j < 1571 then
    (if j = 1570 then ⟨13280800,5291,647861,582158337,5521855521,75678613417,1109089586,407,13,false⟩ else prior1 j) else
    (if j = 1571 then ⟨13280800,5239,637219,600573737,5452718512,73610452324,1142210317,403,13,false⟩ else prior1 j)) else
    (if j < 1573 then
    (if j = 1572 then ⟨13280800,5213,625102,623362549,5367511545,71202143464,1183195382,401,13,false⟩ else prior1 j) else
    (if j = 1573 then ⟨13280800,5161,606107,664354219,5213645643,67244020246,1256914293,397,13,false⟩ else prior1 j))) else
    (if j < 1646 then
    (if j < 1575 then
    (if j = 1574 then ⟨13280800,5083,589517,707198781,5053089297,63550713948,1333961179,391,13,false⟩ else prior1 j) else
    (if j = 1575 then ⟨13280800,5057,574667,833141639,4436199922,54714158309,1560422562,145,35,false⟩ else prior1 j)) else
    (if j < 1647 then
    (if j = 1646 then ⟨60735,5473,677572,551893150,5549629214,79341455020,1054654188,421,13,false⟩ else prior1 j) else
    (if j = 1647 then ⟨60735,5369,665546,556488200,5606393314,78762739278,1062919116,413,13,false⟩ else prior1 j)))))) else
    (if j < 1724 then
    (if j < 1655 then
    (if j < 1651 then
    (if j < 1649 then
    (if j = 1648 then ⟨60735,5343,655683,569500250,5569264693,77168725524,1086322952,411,13,false⟩ else prior1 j) else
    (if j < 1650 then
    (if j = 1649 then ⟨60735,5265,645073,586847029,5504250080,75141128086,1117522461,405,13,false⟩ else prior1 j) else
    (if j = 1650 then ⟨60735,5265,638262,598691942,5459843296,73816604697,1138825892,405,13,false⟩ else prior1 j))) else
    (if j < 1653 then
    (if j < 1652 then
    (if j = 1651 then ⟨60735,5187,619478,634769424,5324704469,70054770810,1203709798,399,13,false⟩ else prior1 j) else
    (if j = 1652 then ⟨60735,5109,602829,672169949,5184483730,66538667603,1270969536,393,13,false⟩ else prior1 j)) else
    (if j < 1654 then
    (if j = 1653 then ⟨60735,5057,588006,711549559,5036755268,63198194087,1341784914,389,13,false⟩ else prior1 j) else
    (if j = 1654 then ⟨60735,4979,576257,827039353,4455084402,55085349058,1549450466,143,35,false⟩ else prior1 j)))) else
    (if j < 1720 then
    (if j < 1718 then
    (if j < 1717 then
    (if j = 1655 then ⟨60735,4953,563970,879644513,4291850299,52041608655,1644034417,141,36,false⟩ else prior1 j) else
    (if j = 1717 then ⟨53231545,6045,783112,502703527,5236826314,86112639069,966173614,465,13,false⟩ else prior1 j)) else
    (if j < 1719 then
    (if j = 1718 then ⟨53231545,5967,766491,517839160,5205243848,83909625113,993400139,459,13,false⟩ else prior1 j) else
    (if j = 1719 then ⟨53231545,5915,751108,542229290,5089377848,80586630555,1037271942,455,13,false⟩ else prior1 j))) else
    (if j < 1722 then
    (if j < 1721 then
    (if j = 1720 then ⟨53231545,5889,739061,563952786,4986335177,77840367853,1076345200,453,13,false⟩ else prior1 j) else
    (if j = 1721 then ⟨53231545,5863,726387,590378039,4860713840,74741348126,1123873133,451,13,false⟩ else prior1 j)) else
    (if j < 1723 then
    (if j = 1722 then ⟨53231545,5837,712296,626100437,4691104118,70923341562,1188119301,449,13,false⟩ else prior1 j) else
    (if j = 1723 then ⟨53231545,5811,701265,662427857,4518535552,67420166599,1253450040,447,13,false⟩ else prior1 j))))) else
    (if j < 1804 then
    (if j < 1800 then
    (if j < 1798 then
    (if j = 1724 then ⟨53231545,5915,688907,651551569,4671910678,68432245876,1233890621,169,36,false⟩ else prior1 j) else
    (if j < 1799 then
    (if j = 1798 then ⟨13280800,6045,783112,502703527,5236826314,86112639069,966173614,465,13,false⟩ else prior1 j) else
    (if j = 1799 then ⟨13280800,5967,766491,517839160,5205243848,83909625113,993400139,459,13,false⟩ else prior1 j))) else
    (if j < 1802 then
    (if j < 1801 then
    (if j = 1800 then ⟨13280800,5915,751108,542229290,5089377848,80586630555,1037271942,455,13,false⟩ else prior1 j) else
    (if j = 1801 then ⟨13280800,5889,738297,565454039,4979121328,77657463712,1079045387,453,13,false⟩ else prior1 j)) else
    (if j < 1803 then
    (if j = 1802 then ⟨13280800,5863,725427,592541924,4850500213,74498439931,1127764953,451,13,false⟩ else prior1 j) else
    (if j = 1803 then ⟨13280800,5837,713547,622559980,4707896455,71284287072,1181752008,449,13,false⟩ else prior1 j)))) else
    (if j < 1881 then
    (if j < 1879 then
    (if j < 1805 then
    (if j = 1804 then ⟨13280800,5837,699939,667596178,4494038882,66949637678,1262744414,449,13,false⟩ else prior1 j) else
    (if j = 1805 then ⟨13280800,5863,689506,685122525,4451804891,65401699204,1294262206,167,36,false⟩ else prior1 j)) else
    (if j < 1880 then
    (if j = 1879 then ⟨60735,6123,790387,504046433,5175819866,85912523315,968589323,471,13,false⟩ else prior1 j) else
    (if j = 1880 then ⟨60735,5993,774046,508781612,5239494028,85214256110,977107216,461,13,false⟩ else prior1 j))) else
    (if j < 1883 then
    (if j < 1882 then
    (if j = 1881 then ⟨60735,5967,760830,526437139,5164391873,82707486316,1008866051,459,13,false⟩ else prior1 j) else
    (if j = 1882 then ⟨60735,5889,748556,546610206,5068599147,80017361916,1045151876,453,13,false⟩ else prior1 j)) else
    (if j < 1884 then
    (if j = 1883 then ⟨60735,5889,736521,568948371,4962493737,77235021597,1085330338,453,13,false⟩ else prior1 j) else
    (if j = 1884 then ⟨60735,5863,722412,599588993,4817090705,73718188187,1140439247,451,13,false⟩ else prior1 j))))))) else
    (if j < 3289 then
    (if j < 2477 then
    (if j < 2027 then
    (if j < 1954 then
    (if j < 1886 then
    (if j = 1885 then ⟨60735,5863,711468,628473739,4679893640,70683428808,1192387520,451,13,false⟩ else prior1 j) else
    (if j < 1933 then
    (if j = 1886 then ⟨60735,5863,701189,662726947,4517102489,67392758204,1253987906,451,13,false⟩ else prior1 j) else
    (if j = 1933 then ⟨53231545,6591,874957,487539613,4821814373,88438431425,938895151,507,13,false⟩ else prior1 j))) else
    (if j < 1990 then
    (if j < 1973 then
    (if j = 1954 then ⟨13280800,6591,874957,487539613,4821814373,88438431425,938895151,507,13,false⟩ else prior1 j) else
    (if j = 1973 then ⟨60735,6591,882108,476406227,4885818008,90227287055,918866503,507,13,false⟩ else prior1 j)) else
    (if j < 2008 then
    (if j = 1990 then ⟨53231545,7397,1017875,433357147,4619133598,97879080211,841415844,569,13,false⟩ else prior1 j) else
    (if j = 2008 then ⟨13280800,7397,1017875,433397351,4618741375,97871337616,841488182,569,13,false⟩ else prior1 j)))) else
    (if j < 2398 then
    (if j < 2065 then
    (if j = 2027 then ⟨60735,7527,1026870,434796707,4564791665,97602398843,844005978,579,13,false⟩ else prior1 j) else
    (if j < 2397 then
    (if j = 2065 then ⟨13280800,8177,1130247,414298515,4334374305,101694873608,807123157,629,13,false⟩ else prior1 j) else
    (if j = 2397 then ⟨35478066,8411,1542078,380358005,3433291012,109276455981,746046053,647,13,false⟩ else prior1 j))) else
    (if j < 2475 then
    (if j < 2399 then
    (if j = 2398 then ⟨35478066,8359,1481556,414491166,3305198934,101654820388,807469811,643,13,false⟩ else prior1 j) else
    (if j = 2399 then ⟨35478066,8437,1425170,466004153,3086228947,91964994454,900152869,649,13,false⟩ else prior1 j)) else
    (if j < 2476 then
    (if j = 2475 then ⟨8844236,8385,1533630,381543134,3442499041,108992854335,748178903,645,13,false⟩ else prior1 j) else
    (if j = 2476 then ⟨8844236,8385,1473614,420505778,3279617389,100420022410,818292332,645,13,false⟩ else prior1 j))))) else
    (if j < 2787 then
    (if j < 2559 then
    (if j < 2557 then
    (if j = 2477 then ⟨8844236,8489,1417696,475187413,3047207082,90427507309,916673850,653,13,false⟩ else prior1 j) else
    (if j < 2558 then
    (if j = 2557 then ⟨854087,8411,1524807,385994346,3426244470,107940620317,756189533,647,13,false⟩ else prior1 j) else
    (if j = 2558 then ⟨854087,8437,1465491,426969988,3252151982,99125749904,829923552,649,13,false⟩ else prior1 j))) else
    (if j < 2637 then
    (if j < 2636 then
    (if j = 2559 then ⟨854087,8463,1422389,469307355,3072211246,91406002924,906095489,651,13,false⟩ else prior1 j) else
    (if j = 2636 then ⟨2015,10214,1423005,472045128,3054465123,90947805337,911020830,155,13,false⟩ else prior1 j)) else
    (if j < 2718 then
    (if j = 2637 then ⟨1989,10400,1387314,530381338,2812672119,82167434179,1015960710,153,13,false⟩ else prior1 j) else
    (if j = 2718 then ⟨35478066,9425,1741670,385615797,3002295238,108029329312,755508284,725,13,false⟩ else prior1 j)))) else
    (if j < 3072 then
    (if j < 2922 then
    (if j < 2856 then
    (if j = 2787 then ⟨8844236,9425,1741670,385615797,3002295238,108029329312,755508284,725,13,false⟩ else prior1 j) else
    (if j = 2856 then ⟨30859,9295,1778196,359429090,3133387782,114537541215,708378452,715,13,false⟩ else prior1 j)) else
    (if j < 2997 then
    (if j = 2922 then ⟨35478066,10633,2038221,350436579,2796601121,116955610728,692192404,741,13,false⟩ else prior1 j) else
    (if j = 2997 then ⟨8844236,10634,2038221,350436579,2796601121,116955610728,692192404,741,13,false⟩ else prior1 j))) else
    (if j < 3287 then
    (if j < 3195 then
    (if j = 3072 then ⟨30859,10701,2098060,334653802,2831276398,121453561571,663781901,741,13,false⟩ else prior1 j) else
    (if j = 3195 then ⟨2691,12223,2711477,292545694,2468131460,135317743855,587965895,207,13,false⟩ else prior1 j)) else
    (if j < 3288 then
    (if j = 3287 then ⟨26601326,9579,2406423,321155631,2560721444,125581347604,639481303,557,13,false⟩ else prior1 j) else
    (if j = 3288 then ⟨26601326,9556,2296344,357991418,2435132646,114917446704,705790778,557,13,false⟩ else prior1 j)))))) else
    (if j < 4053 then
    (if j < 3569 then
    (if j < 3359 then
    (if j < 3357 then
    (if j = 3289 then ⟨26601326,9815,2193593,422982591,2191399996,99920160846,822748959,557,13,false⟩ else prior1 j) else
    (if j < 3358 then
    (if j = 3357 then ⟨6625954,9570,2401282,321597048,2563071424,125441975438,640276022,557,13,false⟩ else prior1 j) else
    (if j = 3358 then ⟨6625954,9572,2291437,360224452,2426733194,114328433269,709810017,557,13,false⟩ else prior1 j))) else
    (if j < 3428 then
    (if j < 3427 then
    (if j = 3359 then ⟨6625954,9856,2188899,427969471,2172700495,98928581298,831721918,557,13,false⟩ else prior1 j) else
    (if j = 3427 then ⟨633342,9607,2366642,330481656,2538227425,122700433173,656271105,557,13,false⟩ else prior1 j)) else
    (if j < 3499 then
    (if j = 3428 then ⟨633342,9697,2257731,377049013,2363613891,110076099039,740090861,557,13,false⟩ else prior1 j) else
    (if j = 3499 then ⟨2197,10870,2247098,383029000,2341232238,108639353786,750852963,169,13,false⟩ else prior1 j)))) else
    (if j < 3714 then
    (if j < 3641 then
    (if j < 3640 then
    (if j = 3569 then ⟨507,12203,2226611,406778902,2237190662,103283023580,793592179,39,13,false⟩ else prior1 j) else
    (if j = 3640 then ⟨26601326,11006,2814445,306691220,2280822263,130324175789,613438204,557,13,false⟩ else prior1 j)) else
    (if j < 3713 then
    (if j = 3641 then ⟨26601326,11127,2754654,344443642,2101511623,118624113002,681404909,557,13,false⟩ else prior1 j) else
    (if j = 3713 then ⟨6625954,11049,2806102,310505952,2262708597,129039294404,620306931,557,13,false⟩ else prior1 j))) else
    (if j < 3788 then
    (if j < 3787 then
    (if j = 3714 then ⟨6625954,11128,2754654,344443642,2101511623,118624113002,681404909,557,13,false⟩ else prior1 j) else
    (if j = 3787 then ⟨28027,10775,2898664,295581067,2287865712,134214632763,593432091,557,13,false⟩ else prior1 j)) else
    (if j < 3937 then
    (if j = 3788 then ⟨28027,10447,2813011,307325145,2277820340,130108910878,614579653,557,13,false⟩ else prior1 j) else
    (if j = 3937 then ⟨6625954,11040,3345877,270403701,2142824202,143939503084,548086337,557,13,false⟩ else prior1 j))))) else
    (if j < 4132 then
    (if j < 4056 then
    (if j < 4054 then
    (if j = 4053 then ⟨21275283,8611,2743294,302895372,2365879710,131628062415,606603241,445,13,false⟩ else prior1 j) else
    (if j < 4055 then
    (if j = 4054 then ⟨21275283,8451,2678064,314443092,2344555161,127739182402,627395817,445,13,false⟩ else prior1 j) else
    (if j = 4055 then ⟨21275283,8368,2563986,339254530,2288676757,120107389484,672063972,445,13,false⟩ else prior1 j))) else
    (if j < 4129 then
    (if j < 4128 then
    (if j = 4056 then ⟨21275283,8292,2468250,363648390,2233786454,113436836929,715972659,445,13,false⟩ else prior1 j) else
    (if j = 4128 then ⟨5294984,8610,2720235,306228486,2362967676,130481760480,612604999,445,13,false⟩ else prior1 j)) else
    (if j < 4131 then
    (if j = 4129 then ⟨5294984,8513,2604536,329978219,2309527970,122852608438,655364790,445,13,false⟩ else prior1 j) else
    (if j = 4131 then ⟨5294984,8264,2493883,356730877,2249370712,115252609039,703521905,445,13,false⟩ else prior1 j)))) else
    (if j < 4413 then
    (if j < 4207 then
    (if j < 4204 then
    (if j = 4132 then ⟨5294984,8217,2392817,385931834,2183672306,107955265147,756077033,445,13,false⟩ else prior1 j) else
    (if j = 4204 then ⟨500895,8613,2717583,306718208,2361933082,130315007516,613486800,445,13,false⟩ else prior1 j)) else
    (if j < 4347 then
    (if j = 4207 then ⟨500895,8304,2458683,366293003,2227883585,112757564210,720732532,445,13,false⟩ else prior1 j) else
    (if j = 4347 then ⟨533,9706,2372107,395879312,2152474008,105674556411,773978386,41,13,false⟩ else prior1 j))) else
    (if j < 4475 then
    (if j < 4434 then
    (if j = 4413 then ⟨21275283,10176,3323387,282701945,2075114453,139021573119,570237743,445,13,false⟩ else prior1 j) else
    (if j = 4434 then ⟨5294984,10176,3323387,282701945,2075114453,139021573119,570237743,445,13,false⟩ else prior1 j)) else
    (if j < 4490 then
    (if j = 4475 then ⟨609,9891,3052994,346570661,1885718948,118026545188,685233665,47,13,false⟩ else prior1 j) else
    (if j = 4490 then ⟨5294984,11781,3980487,262993035,1845244445,147071855023,534736702,445,13,false⟩ else prior1 j)))))))
def note1 (i : ℕ) : Sea.Cue := (rawNote1 i).reprice 10 413192
def inspect1 (j : ℕ) : Bool :=
  @Sea.verify rowMode1 false (desk1.book.row j) (note1 j) (tilt1 j) 1208
private theorem extend1 (p n : ℕ)
    (u : allN p inspect1 = true) (v : allN n (fun j => inspect1 (p+j)) = true) :
    allN (p+n) inspect1 = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem ng6O : allN 224 (fun i => inspect1 (0+i)) = true := by decide +kernel
private theorem nC3o : allN 224 inspect1 = true :=
  extend1 0 224 (by rfl) ng6O
private theorem ng6U : allN 224 (fun i => inspect1 (224+i)) = true := by decide +kernel
private theorem nC3z : allN 448 inspect1 = true :=
  extend1 224 224 nC3o ng6U
private theorem ng65 : allN 224 (fun i => inspect1 (448+i)) = true := by decide +kernel
private theorem nC3C : allN 672 inspect1 = true :=
  extend1 448 224 nC3z ng65
private theorem ng67 : allN 224 (fun i => inspect1 (672+i)) = true := by decide +kernel
private theorem nC3D : allN 896 inspect1 = true :=
  extend1 672 224 nC3C ng67
private theorem ng68 : allN 224 (fun i => inspect1 (896+i)) = true := by decide +kernel
private theorem nC3j : allN 1120 inspect1 = true :=
  extend1 896 224 nC3D ng68
private theorem ng6P : allN 224 (fun i => inspect1 (1120+i)) = true := by decide +kernel
private theorem nC3k : allN 1344 inspect1 = true :=
  extend1 1120 224 nC3j ng6P
private theorem ng6Q : allN 224 (fun i => inspect1 (1344+i)) = true := by decide +kernel
private theorem nC3l : allN 1568 inspect1 = true :=
  extend1 1344 224 nC3k ng6Q
private theorem ng6R : allN 224 (fun i => inspect1 (1568+i)) = true := by decide +kernel
private theorem nC3m : allN 1792 inspect1 = true :=
  extend1 1568 224 nC3l ng6R
private theorem ng6S : allN 224 (fun i => inspect1 (1792+i)) = true := by decide +kernel
private theorem nC3n : allN 2016 inspect1 = true :=
  extend1 1792 224 nC3m ng6S
private theorem ng6T : allN 224 (fun i => inspect1 (2016+i)) = true := by decide +kernel
private theorem nC3p : allN 2240 inspect1 = true :=
  extend1 2016 224 nC3n ng6T
private theorem ng6V : allN 224 (fun i => inspect1 (2240+i)) = true := by decide +kernel
private theorem nC3q : allN 2464 inspect1 = true :=
  extend1 2240 224 nC3p ng6V
private theorem ng6W : allN 224 (fun i => inspect1 (2464+i)) = true := by decide +kernel
private theorem nC3r : allN 2688 inspect1 = true :=
  extend1 2464 224 nC3q ng6W
private theorem ng6X : allN 224 (fun i => inspect1 (2688+i)) = true := by decide +kernel
private theorem nC3s : allN 2912 inspect1 = true :=
  extend1 2688 224 nC3r ng6X
private theorem ng6Y : allN 224 (fun i => inspect1 (2912+i)) = true := by decide +kernel
private theorem nC3t : allN 3136 inspect1 = true :=
  extend1 2912 224 nC3s ng6Y
private theorem ng6Z : allN 224 (fun i => inspect1 (3136+i)) = true := by decide +kernel
private theorem nC3u : allN 3360 inspect1 = true :=
  extend1 3136 224 nC3t ng6Z
private theorem ng60 : allN 224 (fun i => inspect1 (3360+i)) = true := by decide +kernel
private theorem nC3v : allN 3584 inspect1 = true :=
  extend1 3360 224 nC3u ng60
private theorem ng61 : allN 224 (fun i => inspect1 (3584+i)) = true := by decide +kernel
private theorem nC3w : allN 3808 inspect1 = true :=
  extend1 3584 224 nC3v ng61
private theorem ng62 : allN 224 (fun i => inspect1 (3808+i)) = true := by decide +kernel
private theorem nC3x : allN 4032 inspect1 = true :=
  extend1 3808 224 nC3w ng62
private theorem ng63 : allN 224 (fun i => inspect1 (4032+i)) = true := by decide +kernel
private theorem nC3y : allN 4256 inspect1 = true :=
  extend1 4032 224 nC3x ng63
private theorem ng64 : allN 224 (fun i => inspect1 (4256+i)) = true := by decide +kernel
private theorem nC3A : allN 4480 inspect1 = true :=
  extend1 4256 224 nC3y ng64
private theorem ng66 : allN 102 (fun i => inspect1 (4480+i)) = true := by decide +kernel
private theorem nC3B : allN 4582 inspect1 = true :=
  extend1 4480 102 nC3A ng66
theorem paid1 : allN desk1.book.size inspect1 = true := nC3B
end Iris71.Certificate.Corridor.Auction.Port
end
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisSteps:Mode:=⟨1075,0,47226,by decide,by decide,by decide⟩
open Atlas71 Atlas71.Multi Gauss Koala73.Geometry MvPolynomial Module Finset
open scoped Classical Pointwise
variable{P:Ideal R}{F J N D:R}{G:Root F}
variable{i j k n:ℕ}{U:System}{W:Form}
/-- Residual dimensions after the first i horizontal factors. -/
def axisTray(x y a b:ℕ→ℕ)(i:ℕ):Tray:=
 ⟨∑s∈range i,x s, ∑s∈range i,y s,1,1,
  (3120000 - ∑s∈range i,a s)+1,(276800 - ∑s∈range i,b s)+1⟩
abbrev axisMass(q:ℕ→Tray):Form:=fun i j=>mass (q i) 1 j
theorem axis_next(l:PlaneLaw P F 1){x y a b:ℕ→ℕ}
  (hx:x i=planeX F)(hy:y i=planeY F)
  (ha:a i=planeA F)(hb:b i=planeB F)(Q:R)(j:ℕ):
  F*Q∈bin (axisTray x y a b i) 1 j↔
   Q∈bin (axisTray x y a b (i+1)) 1 j:=by
 by_cases h:Q=0
 · simp[h]
 rw[mem_bin_weight (mul_ne_zero l.prime.ne_zero h),mem_bin_weight h,wt,wt,
  sup_weight_mul_field _ (jetF_add slots) l.prime.ne_zero h,
  sup_weight_mul_field _ (idxF_add slots) l.prime.ne_zero h,
  degreeOf_mul_eq l.prime.ne_zero h,degreeOf_mul_eq l.prime.ne_zero h]
 have hi:=l.index
 unfold wt at hi
 simp only[axisTray,sum_range_succ,hx,hy,ha,hb,planeX,planeA,planeB,wt,mul_one,one_mul]
 omega
variable{q:ℕ→Tray}
def Next(F:R)(q:ℕ→Tray)(i:ℕ):Prop:=
 ∀Q:R, ∀j:ℕ,F*Q∈bin (q i) 1 j↔Q∈bin (q (i+1)) 1 j
theorem Law.step_rank(p:Law F J N D G)
  (hu:U≤bin (q i) 1 0)(hstep:Next F q i)
  (hj:∀Q∈U, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω U+finrank Ω (bin (q (i+1)) 1 j) ≤
   finrank Ω (successive U F 1)+finrank Ω (bin (q i) 1 j):=by
 let V:=times (MvPolynomial.X 2^j) (bin (q (i+1)) 1 j)
 let T:=fringe (q i) 1 j⊔times F V
 let L:=bin (q i) 1 0
 have hu₀:=Submodule.finiteDimensional_of_le hu
 have hs:successive U F 1≤bin (q (i+1)) 1 0:=by
  intro Q hQ
  change F^1*Q∈U at hQ
  rw[pow_one] at hQ
  exact(hstep Q 0).mp (hu hQ)
 have hu₁:=Submodule.finiteDimensional_of_le hs
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin (q i) 1 j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(hstep Q j).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔U≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (split_jet (q i) 1 j)) hu
 have h₂:=Submodule.finrank_mono h₁
 have hsub:T⊓U≤times F (successive U F 1):=by
  rintro Q ⟨h,hq⟩
  suffices F∣Q by
   obtain⟨Q,rfl⟩:=this
   refine⟨Q,?_,rfl⟩
   change F^1*Q∈U
   rwa[pow_one]
  by_contra hn
  obtain⟨L,hl,_,⟨Q',_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
  change L+F*Q'=Q at he
  have hd:¬ F∣L:=fun h=>hn (he ▸ dvd_add h (dvd_mul_right ..))
  have hv:vertical F F=0:=by
   have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
   rw[vertical_free F p.free,hr,map_zero]
  have ht:=hj Q hq hn
  rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact(low_degree (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (unpack_degree 2 L)))
 have h₃:=Submodule.finrank_mono hsub
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T U
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (fringe (q i) 1 j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe (q i) 1 j)
  (times (MvPolynomial.X 2^j) (bin (q i) 1 j))
 have h₇:=le_antisymm ((inf_le_inf_left (fringe (q i) 1 j) h₀).trans_eq
  (cut_disjoint _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 rw[rank_times p.prime.ne_zero] at h₃
 dsimp only[T,V,L] at *
 rw[rank_times hw] at h₅
 omega
variable{m:Form}
def MassGrid(m:Form):Prop:=
 (∀i j,0≤cellMass m i j)∧(∀i j,14447≤j→first m i j=0)
def Units(q:ℕ→Tray):Prop:= ∀i,(q i).a=1∧(q i).b=1
theorem axis_six(hs:Units q)(i j:ℕ):
  6*(finrank Ω (bin (q i) 1 j):ℚ)=axisMass q i j:=by
 rw[mass_six,(hs i).1,(hs i).2,Nat.cast_one,mul_one,mul_one]
theorem axis_grid(hs:Units q)(hh:∀i, ∃F≠(0:R),Next F q i):
  MassGrid (axisMass q):=by
 constructor
 · intro i j
   obtain⟨F,hf,he⟩:=hh i
   have z:=(Nat.cast_le (α:=ℚ)).mpr (strip_rank hf
    (bin_anti (q i) (i:=1) le_rfl (Nat.le_succ j))
    (fun u=>he u j) (fun u=>he u (j+1)))
   rw[Nat.cast_add,Nat.cast_add] at z
   rw[cellMass,first,first,←axis_six hs, ←axis_six hs, ←axis_six hs, ←axis_six hs]
   linarith only[z]
 intro i j hj
 have hh (v:ℕ):axisMass q v j=0:=
  grid_zero_at _ (Or.inr (Or.inl (by omega)))
 rw[first,hh,hh,sub_zero]
theorem axis_paid_le(hg:MassGrid m)(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first m i k≤paid m W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then cellMass m i j else 0:=
  ite_nonneg (hg.1 ..) le_rfl
 by_cases hl:14447≤k
 · rw[hg.2 i _ hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold paid
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),cellMass m i (k+j)
 · unfold cellMass
   rw[sum_backward,←he,hg.2 i _ le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem axis_payments{t:ℕ}(hg:MassGrid m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,paid m W n i)≤ mean m W k:=by
 unfold paid mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>steps_le (hg.1 ..) (hw _ (mem_range.mp hi) _)
theorem Law.axis_step(p:Law F J N D G)(hs:Units q)(he:Next F q i)
  (hu:U≤bin (q i) 1 0)
  (hg:MassGrid (axisMass q))(hw:Monotone (W i))
  (ho:∀Q∈U, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω U:ℚ)-finrank Ω (successive U F 1)) ≤
   paid (axisMass q) W n i:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈U, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 have hh:6*((finrank Ω U:ℚ)-finrank Ω (successive U F 1))≤first (axisMass q) i k:=by
  have h:=(Nat.cast_le (α:=ℚ)).mpr (Law.step_rank p hu he hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  rw[first,←axis_six hs,←axis_six hs]
  linarith only[h]
 exact hh.trans (axis_paid_le hg hw hk)
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisMean:Mode:=⟨1075,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem axis_parts(a g:ℕ→ℚ)(n:ℕ):
  ∑i∈range n,a i*(g i-g (i+1)) =
   a 0*g 0-a n*g n +
   ∑i∈range n,(a (i+1)-a i)*g (i+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,sum_range_succ]
  ring
theorem axis_mean(m:Form)(n:ℕ)(v:ℕ→ℕ)(L t W:ℚ)
  (h:∀j,m n j=0)(h':∀i,m i 14447=0):
  mean m (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n =
  L*(t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W) +
   (∑j∈range 14447,m 0 (j+1))/88024):=by
 let a (i:ℕ):ℚ:=t+(∑k∈range i,(v k:ℚ))/(88024*W)
 have row (i:ℕ):(∑j∈range 14447,
   L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))*cellMass m i j) =
   L*(a i*first m i 0+(∑j∈range 14447,first m i (j+1))/88024):=by
  let b (j:ℕ):ℚ:=L*(a i+(j:ℚ)/88024)
  have hb (j:ℕ):b (j+1)-b j=L/88024:=by
   simp only[b,Nat.cast_add,Nat.cast_one]
   ring
  have he:first m i 14447=0:=by rw[first,h',h',sub_zero]
  simp only[←add_assoc]
  change (∑j∈range 14447,b j*(first m i j-first m i (j+1)))=_
  rw[axis_parts b (first m i),he]
  simp only[hb, ←Finset.mul_sum,show b 0=L*a i by simp[b]]
  ring
 have ha (i:ℕ):a (i+1)-a i=(v i:ℚ)/(88024*W):=by
  simp only[a,sum_range_succ]
  ring
 have hh:(∑i∈range n,a i*first m i 0) =
   t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W):=by
  unfold first
  rw[axis_parts a (fun i=>m i 0),h]
  simp only[ha,show a 0=t by simp[a],mul_zero,sub_zero,div_mul_eq_mul_div,←sum_div]
 have hv (j:ℕ): ∑i∈range n,first m i (j+1)=m 0 (j+1):=by
  simpa[first,h] using sum_backward (fun i=>m i (j+1)) 0 n
 unfold mean
 simp only[row, ←Finset.mul_sum,sum_add_distrib, ←sum_div]
 rw[hh,sum_comm (s:=range n) (t:=range 14447)]
 simp only[hv]
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisMoment : Mode := ⟨1075,0,47226,by decide,by decide,by decide⟩
open Finset Iris71.Certificate
/-- Summing the coordinate flags gives the two marginal first moments. -/
theorem mean_first {k : ℕ} (q : Tray) {L t : ℚ} (ht : mass q k 0 = 0) (hg : Grid (mass q)) :
    mean (mass q) (fun i j => L*(t+((i:ℚ)+j)/88024)) k =
    L*(t * mass q 0 0 + ((∑ i ∈ range k, mass q (i+1) 0) +
      (∑ j ∈ range 14447, mass q 0 (j+1)))/88024) := by
  have place : Placed (mass q) k :=
    ⟨hg,fun i j hi => le_antisymm ((hg.anti hi (Nat.zero_le j)).trans_eq ht) (hg.nonneg ..),
      fun _ _ hj => grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
  let W : Form := fun i j => L * (t * flag 0 0 i j + (1/88024) *
    ((∑ u ∈ range k, flag (u+1) 0 i j) + ∑ u ∈ range 14447, flag 0 (u+1) i j))
  have eq : mean (mass q) (fun i j => L*(t+((i:ℚ)+j)/88024)) k = mean (mass q) W k := by
    unfold mean
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hx : ∑ u ∈ range k, flag (u+1) 0 i j = (i:ℚ) := by
      simpa [flag] using tally i k (mem_range.mp hi).le
    have hy : ∑ u ∈ range 14447, flag 0 (u+1) i j = (j:ℚ) := by
      simpa [flag] using tally j 14447 (mem_range.mp hj).le
    unfold W
    rw [hx,hy,show flag 0 0 i j = 1 by simp [flag]]
    ring
  rw [eq]
  unfold W
  simp only [mean_mul,mean_add,flags_mean place,place.flag_sum]
  ring
structure AxisNode where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
  p : ℕ
  n : ℕ
namespace AxisNode
def ink (o : AxisNode) (i : ℕ) : ℕ :=
  jets6 (88022-o.x*i) (28893-o.y*i) * (3120000+o.A-1-o.a*i) * (276800+o.B-1-o.b*i)
def flat2 (o : AxisNode) : ℕ :=
  sumN o.n fun i => (o.p-1)*o.ink (o.p*i) + (o.p+1)*o.ink (o.p*i+o.p)
def vertical (o : AxisNode) : ℕ := column (3120000+o.A-1) (276800+o.B-1) 0
def valid (o : AxisNode) (M R : ℕ) : Bool :=
  decide (0 < o.x ∧ 0 < o.y ∧ 0 < o.a ∧ 0 < o.b ∧ 0 < o.A ∧ 0 < o.B ∧
    0 < o.p ∧ 0 < o.n ∧ o.ink (o.p*o.n) = 0 ∧
    2*R*88024*o.ink 0 + (o.flat2 + 2*o.vertical)*100000000 ≤
      2*M*88024*92151602049024*3120000*276800)
private theorem tri_mono {d e w v : ℕ} (hd : d ≤ e) (hw : w ≤ v) :
    triRow d w ≤ triRow e v := by
  unfold triRow
  exact (sum_le_sum (s:=range (min d w)) (fun i _ => Nat.sub_le_sub_right hd i)).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_min hd hw)) fun _ _ _ => Nat.zero_le _)
private theorem jets_mono {d e w v : ℕ} (hd : d ≤ e) (hw : w ≤ v) :
    jets6 d w ≤ jets6 e v := by
  rw [jets6_formula,jets6_formula]
  apply Nat.mul_le_mul_left
  unfold jets
  exact (sum_le_sum (s:=range d) (fun i _ =>
    tri_mono (Nat.sub_le_sub_right hd i) (Nat.sub_le_sub_right hw (2*i)))).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hd) fun _ _ _ => Nat.zero_le _)
private theorem block {u v x m B i : ℕ} (hx : x ≤ u) (hB : u ≤ B)
    (hu : u*v < m+u) : (v-i)*u ≤ m+B-1-x*i := by
  rw [Nat.sub_mul,mul_comm v u,mul_comm i u]
  have := Nat.mul_le_mul_right i hx
  omega
variable {o : AxisNode} {q : Tray} {M R k : ℕ} {t L : ℚ}
theorem ink_bound (hx : o.x ≤ q.x) (hy : o.y ≤ q.y)
    (ha : o.a ≤ q.a) (hb : o.b ≤ q.b) (hA : q.a ≤ o.A) (hB : q.b ≤ o.B)
    (hau : q.a*q.A < 3120000+q.a) (hbu : q.b*q.B < 276800+q.b) (i : ℕ) :
    mass q i 0 * q.a * q.b ≤ o.ink i := by
  have h : rawMass q.x q.y q.A q.B i 0 * q.a * q.b ≤ o.ink i := by
    simp only [rawMass,Nat.sub_zero,Nat.mul_zero,ink]
    rw [show ∀ a b c d e : ℕ, a*b*c*d*e = a*(b*d)*(c*e) by intros;ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (jets_mono
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hx) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hy) _))
      (block ha hA hau)) (block hb hB hbu)
  unfold mass
  exact_mod_cast h
private theorem segment_bound (hp : 0 < o.p) (hg : Grid (mass q))
    (cost : ∀ i, mass q i 0 * q.a * q.b ≤ o.ink i) (l : ℕ) :
    2 * segment (fun i => mass q i 0) l o.p * q.a * q.b ≤
      (((o.p-1)*o.ink l + (o.p+1)*o.ink (l+o.p):ℕ):ℚ) := by
  have h : 2 * segment (fun i => mass q i 0) l o.p ≤
      ((o.p:ℚ)-1)*mass q l 0 + (o.p+1)*mass q (l+o.p) 0 := by
    linarith only [flat_segment hg hp l]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q.a))
    (Nat.cast_nonneg q.b)).trans ?_
  rw [add_mul,add_mul]
  push_cast [Nat.cast_sub hp]
  have hp' : 1 ≤ (o.p:ℚ) := by exact_mod_cast hp
  rw [mul_assoc ((o.p:ℚ)-1),mul_assoc ((o.p:ℚ)-1),mul_assoc ((o.p:ℚ)+1),mul_assoc ((o.p:ℚ)+1)]
  exact add_le_add (mul_le_mul_of_nonneg_left (cost l) (by linarith))
    (mul_le_mul_of_nonneg_left (cost (l+o.p)) (by positivity))
theorem horizontal (hp : 0 < o.p) (hpa : 0 < q.a) (hpb : 0 < q.b)
    (he : o.ink (o.p*o.n) = 0) (hg : Grid (mass q))
    (cost : ∀ i, mass q i 0 * q.a * q.b ≤ o.ink i) (k : ℕ) :
    2*(∑ i ∈ range k, mass q (i+1) 0) * q.a * q.b ≤ (o.flat2:ℚ) := by
  have hz : mass q (o.p*o.n) 0 ≤ 0 := by
    have z := cost (o.p*o.n)
    rw [he,Nat.cast_zero] at z
    have pa : (0:ℚ) < q.a := by exact_mod_cast hpa
    have pb : (0:ℚ) < q.b := by exact_mod_cast hpb
    exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left z pb) pa
  have h : (∑ i ∈ range k, mass q (i+1) 0) ≤
      series (o.p*o.n) (fun i => mass q i 0) := by
    unfold series
    rcases le_total k (o.p*o.n) with hk|hk
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => hg.nonneg ..)
    rw [← Nat.add_sub_of_le hk,sum_range_add]
    apply add_le_of_nonpos_right
    exact sum_nonpos fun i _ => (hg.anti (by omega : o.p*o.n ≤ o.p*o.n+i+1) le_rfl).trans hz
  have s := sum_le_sum (s:=range o.n) fun i _ => segment_bound hp hg cost (o.p*i)
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,total_segments] at s
  unfold flat2
  rw [sumN_eq,Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)).trans s
theorem vertical_bound (hA : q.a ≤ o.A) (hB : q.b ≤ o.B)
    (hau : q.a*q.A < 3120000+q.a) (hbu : q.b*q.B < 276800+q.b) :
    (∑ j ∈ range 14447, mass q 0 (j+1))*q.a*q.b ≤ (o.vertical:ℚ) := by
  change series 14447 (mass q 0) * q.a * q.b ≤ _
  rw [first_full]
  have ha : q.A*q.a ≤ 3120000+o.A-1 := by rw [mul_comm];omega
  have hb : q.B*q.b ≤ 276800+o.B-1 := by rw [mul_comm];omega
  have h : column q.A q.B 0 * q.a * q.b ≤ o.vertical := by
    unfold vertical column
    rw [show ∀ a b c d e f : ℕ, a*b*c*d*e*f = (a*e)*(b*f)*c*d by intros;ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb))
  exact_mod_cast h
theorem sound
    (h : o.valid M R = true) (hx : o.x ≤ q.x) (hy : o.y ≤ q.y)
    (ha : o.a ≤ q.a) (hb : o.b ≤ q.b) (hA : q.a ≤ o.A) (hB : q.b ≤ o.B)
    (hau : q.a*q.A < 3120000+q.a) (hbu : q.b*q.B < 276800+q.b)
    (hg : Grid (mass q)) (h0 : mass q k 0 = 0) (hL : 0 < L) (ht : 0 ≤ t)
    (hm : ((M:ℚ)/100000000)*L * (92151602049024*3120000*276800) ≤
      mean (mass q) (fun i j => L*(t+((i:ℚ)+j)/88024)) k * q.a * q.b) :
    (R:ℚ)/100000000 ≤ t := by
  unfold valid at h
  obtain ⟨_,_,hpa,hpb,_,_,hp,_,he,hr⟩ := of_decide_eq_true h
  have cost := ink_bound hx hy ha hb hA hB hau hbu
  have hh := horizontal hp (hpa.trans_le ha) (hpb.trans_le hb) he hg cost k
  have hv := vertical_bound hA hB hau hbu
  have hfirst := mul_le_mul_of_nonneg_left (cost 0) ht
  have hprice : 2*(R:ℚ)*88024*o.ink 0 + (o.flat2 + 2*(o.vertical:ℚ))*100000000 ≤
      2*(M:ℚ)*88024*92151602049024*3120000*276800 := by exact_mod_cast hr
  have hwall : 0 < o.ink 0 := by
    simp only [ink,Nat.mul_zero,Nat.sub_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  rw [mean_first q h0 hg] at hm
  have hv' :
      (M:ℚ)/100000000*(92151602049024*3120000*276800) ≤
        (t*mass q 0 0 + ((∑ i ∈ range k, mass q (i+1) 0) +
          (∑ j ∈ range 14447, mass q 0 (j+1)))/88024)*q.a*q.b := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hm]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < o.ink 0 by exact_mod_cast hwall)
  linarith only [hh,hv,hfirst,hprice,hv']
end AxisNode
/-- The horizontal jet count after removing a factor of degrees at least 5 and 2. -/
private def axisTerm (j : ℕ) := 3*j^2*(31576+8*j)
theorem axis_jets (i : ℕ) :
    jets6 (88022-5*i) (28893-2*i) = 3*(14447-i)^2*(31576+8*(14447-i)) := by
  by_cases h : i ≤ 14446
  · rw [jets6,ite_eq_right (by omega),
        show (28893-2*i+1)/2 = 14447-i by omega,
        show (28893-2*i+2)/2 = 14447-i by omega,
        show 2*(88022-5*i)+1-(28893-2*i) = 31576+8*(14447-i) by omega,
        show 28893-2*i-(88022-5*i)-1=0 by omega]
    unfold three
    ring
  rw [show 28893-2*i=0 by omega,show 14447-i=0 by omega]
  cases 88022-5*i <;> simp [jets6,three]
private theorem axisTerm_sum (n : ℕ) :
    ∑ i ∈ range n, axisTerm (n-i) = 15788*n*(n+1)*(2*n+1)+6*n^2*(n+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    unfold axisTerm
    ring
theorem axis_jets_sum (N : ℕ) :
    ∑ i ∈ range N, jets6 (88022-5*(i+1)) (28893-2*(i+1)) ≤ 356539324448305872 := by
  have he : ∀ i, jets6 (88022-5*(i+1)) (28893-2*(i+1)) = axisTerm (14446-i) := by
    intro i
    rw [axis_jets,show 14447-(i+1) = 14446-i by omega]
    rfl
  simp only [he]
  have ht : ∑ i ∈ range 14446, axisTerm (14446-i) = 356539324448305872 := by
    rw [axisTerm_sum]
    decide
  rcases le_total N 14446 with h|h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans_eq ht
  rw [← Nat.add_sub_of_le h,sum_range_add,ht]
  have hz : ∑ i ∈ range (N-14446), axisTerm (14446-(14446+i)) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [axisTerm]
  rw [hz,add_zero]
private def axisBlock (j:ℕ) := jets6 (88022-5*(j/10)) (28893-2*(j/10))
private theorem axis_block_bound (n : ℕ) :
    (∑ j ∈ range n, axisBlock j) ≤ 10*(356539324448305872+92138846177904) := by
  have unpack : ∀ a : ℕ, (∑ j ∈ range (10*a), axisBlock j) =
       10*∑ j ∈ range a, jets6 (88022-5*j) (28893-2*j) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
       rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (f:=fun j => jets6 (88022-5*j) (28893-2*j)),mul_add]
       congr 1
       have step : ∀ j < 10, axisBlock (10*a+j) = jets6 (88022-5*a) (28893-2*a) := by
         intro j hj
         unfold axisBlock
         rw [show (10*a+j)/10=a by omega]
       rw [sum_congr rfl (fun j hj => step j (mem_range.mp hj)),sum_const,card_range,smul_eq_mul]
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ 10*(n+1))) (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [unpack,sum_range_succ']
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (axis_jets_sum n) (by decide)
theorem axis_plates (N : ℕ) (w x y : ℕ → ℕ) (h : ∀ i, w i ≤ 2*x i ∧ w i ≤ 5*y i) :
    (∑ i ∈ range N, w i * jets6 (88022-∑ j ∈ range (i+1), x j) (28893-∑ j ∈ range (i+1), y j)) ≤
        10 * (356539324448305872 + 92138846177904) := by
  have part : ∀ n : ℕ, (∑ i ∈ range n,
      w i * jets6 (88022-∑ j ∈ range (i+1), x j) (28893-∑ j ∈ range (i+1), y j)) ≤
      ∑ j ∈ range (∑ i ∈ range n, w i), axisBlock j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ (f:=w),sum_range_add (f:=axisBlock)]
      apply Nat.add_le_add ih
      have hx : (∑ i ∈ range n,w i)+w n ≤ 2*(∑ i ∈ range (n+1),x i) := by
        rw [← sum_range_succ,Finset.mul_sum]
        exact sum_le_sum fun i _ => (h i).1
      have hy : (∑ i ∈ range n,w i)+w n ≤ 5*(∑ i ∈ range (n+1),y i) := by
        rw [← sum_range_succ,Finset.mul_sum]
        exact sum_le_sum fun i _ => (h i).2
      have hc : ∀ t : ℕ, w n * t = ∑ _ ∈ range (w n), t := by intro t; simp
      rw [hc]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      unfold axisBlock
      exact AxisNode.jets_mono (by omega) (by omega)
  exact (part N).trans (axis_block_bound _)
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisPayment:Mode:=⟨1075,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem axis_origin(x y a b:ℕ→ℕ)(j:ℕ):
  axisMass (axisTray x y a b) 0 j =
   mass (⟨0,0,1,1,3120000,276800⟩:Tray) 0 j:=by
 simp[axisMass,axisTray,mass,rawMass]
theorem axis_payment_any(x y a b v:ℕ→ℕ)(n M:ℕ)(t L W C:ℚ)
  (hl:0<L)(ht:0≤t)(hw:0<W)
  (h:(∑i∈range n,(v i:ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800))
  (h0:∀j,axisMass (axisTray x y a b) n j=0)
  (hm:(M:ℚ)/100000000*L*(92151602049024*3120000*276800) ≤
   mean (axisMass (axisTray x y a b))
    (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n):
  ((M:ℚ)-5469532)/100000000-C/88024/W≤t:=by
 rw[axis_mean _ _ _ _ _ _ h0 (fun _=>grid_zero_at _ (Or.inr (Or.inl (by omega))))] at hm
 simp only[axis_origin] at hm
 let q:Tray:=⟨0,0,1,1,3120000,276800⟩
 have hv: ∑j∈range 14447,mass q 0 (j+1) =
   (443663901883923216*3120000*276800:ℚ):=by
  change series 14447 (mass q 0)=_
  rw[first_full]
  norm_num[q,column,squareSum]
 have hx:mass q 0 0=(92138846177904*3120000*276800:ℚ):=by
  norm_num[q,mass,rawMass,jets6,three]
 rw[hv,hx,mul_comm _ L,mul_assoc L] at hm
 have hb:=le_of_mul_le_mul_left hm hl
 have hp:(∑i∈range n,(v i:ℚ)*axisMass (axisTray x y a b) (i+1) 0)/(88024*W) ≤
   C/88024/W*(92151602049024*3120000*276800):=
  (div_le_div_of_nonneg_right h (by positivity:(0:ℚ)≤88024*W)).trans_eq (by ring)
 linarith only[hb,hp,ht]
theorem axis_horizontal(x y a b v:ℕ→ℕ)(n:ℕ)(C:ℚ)
  (h:(∑i∈range n,(v i:ℚ)*jets6 (88022-∑j∈range (i+1),x j)
   (28893-∑j∈range (i+1),y j))≤C*92151602049024):
  (∑i∈range n,(v i:ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800):=by
 have h':=mul_le_mul_of_nonneg_right h (by norm_num:(0:ℚ)≤3120000*276800)
 rw[sum_mul] at h'
 refine le_trans ?_ (h'.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[axisMass,axisTray,mass,rawMass,Nat.mul_one,Nat.sub_zero,Nat.add_sub_cancel,
  Nat.cast_mul,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 exact mul_le_mul (by exact_mod_cast Nat.sub_le 3120000 _)
  (by exact_mod_cast Nat.sub_le 276800 _) (Nat.cast_nonneg _) (by norm_num)
end Iris71.Geo.Radial.Sea
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisRigid:Mode:=⟨1075,0,47226,by decide,by decide,by decide⟩
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open scoped Classical
variable{F Q J N D:R}{G:Root F}{P:Ideal R}
variable{net:Net Ω (Fin 5)}{g c:ℕ}
/-- Discard all vertical terms above the degree in the residue field. -/
private theorem axis_representative(p:Law F J N D G)(Q:R):
  ∃H:R,degreeOf 2 H≤(vertical F Q).natDegree∧F∣Q-H:=by
 let j:=(vertical F Q).natDegree
 let H:R:= ∑i∈Finset.range (j+1),(unpack 2 Q).coeff i*MvPolynomial.X 2^i
 refine⟨H,?_,?_⟩
 · unfold H
   refine(degreeOf_sum_le ..).trans (Finset.sup_le fun i hi=> ?_)
   refine(degreeOf_mul_le ..).trans ?_
   rw[unpack_clean,zero_add]
   apply(degreeOf_pow_le ..).trans
   simpa[degreeOf_X] using (Nat.le_of_lt_succ (Finset.mem_range.mp hi):i≤j)
 · apply vertical_dvd p.prime p.free p.balance.positive
   have hx:vertical F (MvPolynomial.X 2)=Polynomial.X:=by
    change (unpack 2 (MvPolynomial.X 2)).map (residue F)=_
    rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X]
   rw[map_sub,sub_eq_zero]
   refine((vertical F Q).as_sum_range_C_mul_X_pow).trans ?_
   unfold H
   rw[map_sum]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[vertical_coeff,map_mul,vertical_free _ (unpack_clean ..),map_pow,hx]
private theorem axis_vertical(p:Law F J N D G)(l:PlaneLaw P F 1)
  (q:Weigh net g c)(hp:Parent P true)(hu:SmallFactor Q)(hn:¬F∣Q):
  van net P Q≤c*(vertical F Q).natDegree:=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
 have hj:(vertical F Q).natDegree<p7000:=
  lt_of_le_of_lt (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) (small_var hu 2)
 by_contra! hv
 have hs:=rigid_step (j:=2) hp.prime (q.solves hp.prime hp.light) hd q.outside hQ hv
 obtain⟨H,hH,hf⟩:=axis_representative p Q
 have hf':Atlas71.Multi.Stable P 2 F (vertical F Q).natDegree:=by
  intro a ha
  cases a with
  | zero=>exact l.mem
  | succ a=>
   rw[Function.iterate_succ_apply,pderiv_eq_zero_of_notMem_vars
    (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h p.free)]
   exact Atlas71.Multi.Stable.zero P 2 a a le_rfl
 have hh:Atlas71.Multi.Stable P 2 (Q-H) (vertical F Q).natDegree:=by
  obtain⟨U,hu⟩:=hf
  rw[hu,mul_comm]
  exact hf'.mul U
 have ht:=hs.sub hh
 rw[sub_sub_cancel] at ht
 exact hn ((dvd_sub_left (l.polar.extract hH hj ht)).mp hf)
theorem Law.axis_rigid(p:Law F J N D G)(l:PlaneLaw P F 1)
  (q:Weigh net g c)(hp:Parent P true)(i:ℕ)
  (hsm:SmallFactor (F^i*Q))(hn:¬F∣Q):
  van net P (F^i*Q)≤c*(i+(vertical F Q).natDegree):=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 induction i with
 | zero=>
  rw[pow_zero,one_mul] at hsm ⊢
  rw[zero_add]
  exact axis_vertical p l q hp hsm hn
 | succ i ih=>
  rw[pow_succ',mul_assoc] at hsm ⊢
  have hu:F^i*Q≠0:=mul_ne_zero (pow_ne_zero _ p.prime.ne_zero) hQ
  have hn':=mul_ne_zero p.prime.ne_zero hu
  have hs:SmallFactor F:=factorBox (dvd_mul_right _ _) hn' hsm
  have hrec:=ih (factorBox (dvd_mul_left _ _) hn' hsm)
  obtain⟨a,ha⟩:=factor_deriv hs p.prime
  have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
  have hf:=Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light) hd q.outside
   p.prime ha l.polar p.free p.prime.not_isUnit (small_var hs 2)
  rw[p.free,max_eq_right (Nat.zero_le 1),mul_one] at hf
  rw[van_mul net P p.prime.ne_zero hu,Nat.succ_add,Nat.mul_succ]
  omega
theorem Law.axis_rigid_add(p:Law F J N D G)(l:PlaneLaw P F 1)
  (q:Weigh net g c)(hp:Parent P true){otherProduct:R}(i:ℕ)
  (hsm:SmallFactor (otherProduct*(F^i*Q)))(hn:¬F∣Q)(hv:otherProduct∉P):
  van net P (otherProduct*(F^i*Q))≤c*(i+(vertical F Q).natDegree):=by
 have hZ:otherProduct≠0:=by rintro rfl;exact hv P.zero_mem
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hU:=mul_ne_zero (pow_ne_zero i p.prime.ne_zero) hQ
 have hb:SmallFactor (F^i*Q):=factorBox (dvd_mul_left _ _) (mul_ne_zero hZ hU) hsm
 rw[van_mul net P hZ hU,Nat.eq_zero_of_not_pos (mt (van_pos net hp.prime hZ).mp hv),zero_add]
 exact Law.axis_rigid p l q hp i hb hn
section Graphs
open Flow Ruling
variable{P':Ideal R}{F' B:R}{H H':Raw}
-- The two graph equations reduce to the same prime plane equation.
private theorem axis_graph_le(v:Graph P H)(v':Graph P' H')
  (hb:Prime B)(hd:degreeOf 2 B=0)(h:B∈P)(h':B∈P'):P≤P':=by
 have h₁:B∣includeRaw H:=
  ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
   (fun ht=>v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
 have h₂:B∣includeRaw H':=
  ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
   (fun ht=>v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
 have hm:includeRaw H∈P':=P'.mem_of_dvd h₁ h'
 have hl:includeRaw (move H)∈P':=by
  have ht:=v'.tangent (f:=H) hm
  have hz:pderiv 2 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun hx=>mem_vars_iff_degreeOf_ne_zero.mp hx v.free)
  rw[Motor.turn,hz,mul_zero,sub_zero] at ht
  change includeRaw (Flow.slope H'*move H)∈P' at ht
  rw[map_mul] at ht
  exact(v'.prime.mem_or_mem ht).resolve_left v'.live
 have hd':degreeOf 2 (includeRaw (Flow.slope H))=0:=by
  rw[raw_var,Flow.slope,two_mul]
  have hz:degreeOf 2 (pderiv 1 H)≤0:=(deriv_degree _ _ H).trans v.free.le
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
 have hn':includeRaw (Flow.slope H)∉P':=
  fun hs=>v.live (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
 intro f hf
 obtain⟨n,a,b,hf'⟩:=v.eliminate hf
 have hs:f*includeRaw (Flow.slope H)^n∈P':=by
  rw[←map_pow,hf']
  exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
 exact(v'.prime.mem_or_mem hs).resolve_right fun hs'=>hn' (v'.prime.mem_of_pow_mem n hs')
theorem axis_graph_ne(l:PlaneLaw P F 1)(hp:Parent P true)(gr:InGraph P F H)
  (l':PlaneLaw P' F' 1)(hp':Parent P' true)(gr':InGraph P' F' H')
  (hne:P≠P'):F∉P':=by
 intro he
 exact hne (le_antisymm (axis_graph_le gr.graph gr'.graph l.prime l.free l.mem he)
  (axis_graph_le gr'.graph gr.graph l.prime l.free he l.mem))
end Graphs
/-- A section's filtration index is bounded by the last surviving layer
at the generic point and its weighted order of vanishing there. -/
theorem axis_van_bound{D:Ideal R}{f:R}{j:ℕ}
  (hv:net.Valid p7000)(hp:D.IsPrime)(hj:j≤net.T)
  (hf:f∈net.V j)(hn:f≠0):
  j≤net.top D+van net D f:=by
 have h:j-net.top D≤van net D f:=by
  letI:=hp
  letI:=through_char Ω (FractionRing (R ⧸ D)) p7000
  rw[van_eq net hp,orderAt_iff hn]
  have h':=net.order (geomPoint D) hv hj hf
  rwa[ker_geomPoint] at h'
 omega
open Finset in
theorem axis_split{α:Type} [DecidableEq α](f:ℕ→α)(F:α→R)(i:ℕ)
  (hp:P.IsPrime)(hne:∀j< i,f j≠f i→F (f j)∉P):
  ∃Z₀∉P,(∏j∈range i,F (f j)) =
   Z₀*(F (f i))^((range i).filter (fun j=>f j=f i)).card:=by
 letI:=hp
 refine⟨∏j∈(range i).filter (fun j=> ¬ f j=f i),F (f j),?_,?_⟩
 · intro h
   obtain⟨j,hj,hm⟩:=Ideal.IsPrime.prod_mem_iff.mp h
   obtain⟨hji,hd⟩:=mem_filter.mp hj
   exact hne j (mem_range.mp hji) hd hm
 · refine(prod_filter_not_mul_prod_filter (range i) (fun j=>f j=f i)
    (fun j=>F (f j))).symm.trans ?_
   apply congrArg (_ * ·)
   rw[←prod_const]
   exact prod_congr rfl fun j hj=>congrArg F (mem_filter.mp hj).2
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisHorizontal:Mode:=⟨1075,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem axis_rounded_body(d w:ℕ):
  4*(3*((w+1)/2)*((w+2)/2)*(2*d+1-w))≤3*(w+1)*(w+2)*(2*d+1-w):=by
 calc
  _=3*(2*((w+1)/2))*(2*((w+2)/2))*(2*d+1-w):=by ring
  _≤_:=by gcongr<;>omega
private theorem axis_jet_reduced(d w:ℕ)(h:w≤d):
  4*jets6 d w≤3*(w+2)^2*(2*(d+2)-(w+2)):=by
 rw[jets6]
 split
 · have hd:d=0:=by omega
   subst d
   simp[three]
 rw[show w-d-1=0 by omega,show three 0=0 by rfl,add_zero]
 apply(axis_rounded_body d w).trans
 rw[sq, ←mul_assoc 3]
 exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
private theorem axis_jet_overshoot(d w:ℕ)(h:d<w):
  4*jets6 d w≤3*(d+2)^2*(w+2):=by
 rw[jets6]
 split
 next htop=>
  refine le_trans ?_ (Nat.mul_le_mul_left (3*(d+2)^2) (show 2*d+2≤w+2 by omega))
  unfold three
  linarith only[Nat.zero_le (2*(d+6)*(d+1)*(d+2))]
 next htop=>
  rw[mul_add]
  apply le_trans (Nat.add_le_add_right (axis_rounded_body d w) _)
  let s:=w-d
  have hs:w=d+s:=by omega
  have hl:three (w-d-1)≤ s^3:=by
   obtain⟨u,hu⟩:=Nat.exists_eq_succ_of_ne_zero (show w-d≠0 by omega)
   unfold three s
   rw[hu,Nat.succ_sub_one]
   linarith only[Nat.zero_le u]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hl) _)
  have he:2*d+1-w+s=d+1:=by omega
  apply Nat.le_of_add_le_add_right (b:=3*(w+1)*(w+2)*s)
  rw[add_right_comm,←mul_add,he,hs]
  linarith only[Nat.zero_le ((d+s+2)*(2*d+3)),Nat.zero_le (s^2),Nat.zero_le (s^3),
   Nat.mul_le_mul_right (s^2) (show s≤d by omega)]
private theorem axis_amgm(D W J:ℚ)(h:0≤W)(hd:W≤D)
  (hj:4*J≤3*W^2*(2*D-W)):
  9*27*275^2*J≤8*(27*D+124*W)^3:=by
 have hp:=mul_nonneg (sq_nonneg (2*(27*(2*D-W))-275*W))
  (show 0≤27*(2*D-W)+4*(275*W) by linarith)
 linarith only[hp,hj]
private theorem axis_jet_bound(d w:ℕ):
  9*27*275^2*(jets6 d w:ℚ)≤8*(27*((d:ℚ)+2)+124*((w:ℚ)+2))^3:=by
 rcases le_or_gt w d with h|h
 · have hl:=Nat.cast_le (α:=ℚ) |>.mpr (axis_jet_reduced d w h)
   rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hl
   push_cast at hl
   exact axis_amgm _ _ _ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2) hl
 have hl:=Nat.cast_le (α:=ℚ) |>.mpr (axis_jet_overshoot d w h)
 push_cast at hl
 have hh:(d:ℚ)≤w:=by exact_mod_cast h.le
 apply(axis_amgm (((d:ℚ)+2+((w:ℚ)+2))/2) ((d:ℚ)+2) _ (by positivity) (by linarith)
  (by linarith only[hl])).trans
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 exact pow_le_pow_left₀ (by positivity) (by linarith) _
private theorem axis_tail(coordX coordY:ℕ):
  9*27*275^2*(jets6 (88022-coordX) (28893-coordY):ℚ) ≤
   8*((5959628-(27*coordX+124*coordY):ℕ):ℚ)^3:=by
 by_cases hx:88022≤coordX
 · rw[Nat.sub_eq_zero_of_le hx,jets6,if_pos (by omega),show three 0=0 by rfl]
   simp only[Nat.cast_zero,mul_zero]
   positivity
 by_cases hy:28893≤coordY
 · rw[Nat.sub_eq_zero_of_le hy,jets6,if_neg (by omega)]
   simp only[Nat.zero_sub,show three 0=0 by rfl,show(0+1)/2=(0:ℕ) by rfl,
    Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.cast_zero,mul_zero]
   positivity
 have he:5959628-(27*coordX+124*coordY)=27*((88022-coordX)+2)+124*((28893-coordY)+2):=by omega
 rw[he]
 push_cast
 exact axis_jet_bound _ _
private theorem axis_fourth(x v:ℕ):
  4*(v:ℚ)*((x-v:ℕ):ℚ)^3+((x-v:ℕ):ℚ)^4≤(x:ℚ)^4:=by
 rcases le_total v x with h|h
 · have he:(x:ℚ)=((x-v:ℕ):ℚ)+(v:ℚ):=by exact_mod_cast (Nat.sub_add_cancel h).symm
   conv_rhs=>rw[he]
   have hp:0≤6*((x-v:ℕ):ℚ)^2*(v:ℚ)^2+4*((x-v:ℕ):ℚ)*(v:ℚ)^3+(v:ℚ)^4:=by
    positivity
   linarith only[hp]
 rw[Nat.sub_eq_zero_of_le h]
 simp only[Nat.cast_zero,zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),
  mul_zero,add_zero]
 positivity
private theorem axis_series(x y:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i:ℕ):ℚ)*jets6 (88022-∑j∈range (i+1),x j)
   (28893-∑j∈range (i+1),y j))≤1489907*92151602049024:=by
 let R (i:ℕ):=5959628-(27*(∑j∈range i,x j)+124*(∑j∈range i,y j))
 let v (i:ℕ):=27*x i+124*y i
 let M (i:ℕ):=jets6 (88022-∑j∈range i,x j) (28893-∑j∈range i,y j)
 have hstep (i:ℕ):
   (9*27*275^2:ℚ)*((v i:ℚ)*M (i+1)) ≤
    2*((R i:ℚ)^4-(R (i+1):ℚ)^4):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:9*27*275^2*(M (i+1):ℚ)≤8*(R (i+1):ℚ)^3:=axis_tail _ _
  have hs:=axis_fourth (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^4-(R (i+1):ℚ)^4)=5959628^4-(R n:ℚ)^4:=by
  have hr:R 0=5959628:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using sum_backward (fun i=>(R i:ℚ)^4) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^4 by positivity]
theorem ng3V(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i:ℕ):ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
   1489907*(92151602049024*3120000*276800):=
 axis_horizontal x y a b (fun i=>27*x i+124*y i) n 1489907 (axis_series x y n)
private theorem axis_amgm4(x y:ℚ)(hx:0≤x)(hy:0≤y):
  256*x^3*y≤27*(x+y)^4:=by
 linarith only[mul_nonneg (sq_nonneg (x-3*y))
  (show 0≤27*x^2+14*x*y+3*y^2 by positivity)]
private theorem axis_fifth(x v:ℕ):
  5*(v:ℚ)*((x-v:ℕ):ℚ)^4+((x-v:ℕ):ℚ)^5≤(x:ℚ)^5:=by
 rcases le_total v x with h|h
 · have he:(x:ℚ)=((x-v:ℕ):ℚ)+(v:ℚ):=by exact_mod_cast (Nat.sub_add_cancel h).symm
   conv_rhs=>rw[he]
   have hp:0≤10*((x-v:ℕ):ℚ)^3*(v:ℚ)^2+10*((x-v:ℕ):ℚ)^2*(v:ℚ)^3 +
     5*((x-v:ℕ):ℚ)*(v:ℚ)^4+(v:ℚ)^5:=by positivity
   linarith only[hp]
 rw[Nat.sub_eq_zero_of_le h]
 simp only[Nat.cast_zero,zero_pow (by decide:4≠0),zero_pow (by decide:5≠0),
  mul_zero,add_zero]
 positivity
private theorem axis_seed_termB(coordX coordY K:ℕ):
  256*1^3*7*(9*27*275^2)*((jets6 (88022-coordX) (28893-coordY):ℚ)
   * ((276800-K:ℕ):ℚ))≤216*((7897228-(27*coordX+124*coordY+7*K):ℕ):ℚ)^4:=by
 by_cases hx:5959628≤27*coordX+124*coordY
 · have h:=axis_tail coordX coordY
   rw[Nat.sub_eq_zero_of_le hx,Nat.cast_zero] at h
   have hz:(jets6 (88022-coordX) (28893-coordY):ℚ)=0:=by
    linarith only[h,Nat.cast_nonneg (α:=ℚ) (jets6 (88022-coordX) (28893-coordY))]
   rw[hz,zero_mul,mul_zero]
   positivity
 by_cases hk:276800≤K
 · rw[Nat.sub_eq_zero_of_le hk,Nat.cast_zero,mul_zero,mul_zero];positivity
 let r:=5959628-(27*coordX+124*coordY)
 let u:=276800-K
 have hq:=mul_le_mul_of_nonneg_right (axis_tail coordX coordY) (Nat.cast_nonneg (α:=ℚ) u)
 have h:=axis_amgm4 (1*(r:ℚ)) (7*(u:ℚ)) (by positivity) (by positivity)
 have he:7897228-(27*coordX+124*coordY+7*K)=1*r+7*u:=by unfold r u;omega
 rw[he]
 push_cast
 unfold r u at *
 linarith only[h,hq]
private theorem axis_seed_seriesB(x y k:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i+7*k i:ℕ):ℚ) *
   ((jets6 (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((276800-∑j∈range (i+1),k j:ℕ):ℚ)))≤1579715*92151602049024*276800:=by
 let R (i:ℕ):=7897228-(27*(∑j∈range i,x j)+124*(∑j∈range i,y j)
  + 7*(∑j∈range i,k j))
 let v (i:ℕ):=27*x i+124*y i+7*k i
 let M (i:ℕ):=(jets6 (88022-∑j∈range i,x j) (28893-∑j∈range i,y j):ℚ) *
  ((276800-∑j∈range i,k j:ℕ):ℚ)
 have hstep (i:ℕ):
   (5*256*1^3*7*(9*27*275^2):ℚ)*((v i:ℚ)*M (i+1)) ≤
    216*((R i:ℚ)^5-(R (i+1):ℚ)^5):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:256*1^3*7*(9*27*275^2)*M (i+1)≤216*(R (i+1):ℚ)^4:=
   axis_seed_termB _ _ _
  have hs:=axis_fifth (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^5-(R (i+1):ℚ)^5)=7897228^5-(R n:ℚ)^5:=by
  have hr:R 0=7897228:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using sum_backward (fun i=>(R i:ℚ)^5) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^5 by positivity]
theorem axis_horizontalB(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i+7*b i:ℕ):ℚ)*axisMass (axisTray x y a b) (i+1) 0) ≤
   1579715*(92151602049024*3120000*276800):=by
 have hh:=mul_le_mul_of_nonneg_right (axis_seed_seriesB x y b n)
  (by norm_num:(0:ℚ)≤3120000)
 rw[sum_mul] at hh
 refine le_trans ?_ (hh.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[axisMass,axisTray,mass,rawMass,Nat.mul_one,Nat.mul_zero,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_mul]
 have hc:((3120000-∑j∈range (i+1),a j:ℕ):ℚ)≤3120000:=by
  exact_mod_cast Nat.sub_le 3120000 _
 have he:=mul_le_mul_of_nonneg_left hc
  (show 0≤(((27*x i+124*y i+7*b i:ℕ):ℚ) *
   ((jets6 (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((276800-∑j∈range (i+1),b j:ℕ):ℚ))) by positivity)
 convert he using 1<;>push_cast<;>ring
end Iris71.Geo.Radial.Sea
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iris71
open Finset
/-- Choose an axis with minimum current time, increasing its next time by one tick. -/
theorem axis_greedy{α:Type*} [DecidableEq α](I:Finset α)(w:α→ℕ)(t:α→ℚ)
  (hw:0 < ∑a∈I,(w a:ℚ)):
  ∃f:ℕ→α,(∀k,f k∈I)∧ ∀k,
   t (f k)+(((range k).filter (fun j=>f j=f k)).card:ℚ)/88024 ≤
    mean I (fun a=>(w a:ℚ)) t +
     (∑j∈range k,(w (f j):ℚ))/(88024 * ∑a∈I,(w a:ℚ)):=by
 have hI:I.Nonempty:=by
  by_contra h
  rw[not_nonempty_iff_eq_empty.mp h,sum_empty] at hw
  exact lt_irrefl _ hw
 let time (c:α→ℕ) (a:α):=t a+(c a:ℚ)/88024
 choose pick hp hmin using fun c=>exists_min_image I (time c) hI
 let C:ℕ→α→ℕ:=Nat.rec (motive:=fun _=>α→ℕ) (fun _=>0)
  (fun _ c a=>c a+if pick c=a then 1 else 0)
 let f:ℕ→α:=fun k=>pick (C k)
 have hc (k:ℕ) (a:α):C k a=((range k).filter (fun j=>f j=a)).card:=by
  induction k with
  | zero=>simp[C]
  | succ k ih=>
   change C k a+(if f k=a then 1 else 0)=_
   simp only[Finset.card_filter,sum_range_succ] at ih ⊢
   rw[ih]
 have hs (k:ℕ): ∑a∈I,(w a:ℚ)*(Nat.cast (R:=ℚ) (C k a)) =
   ∑j∈range k,(w (f j):ℚ):=by
  induction k with
  | zero=>simp[C]
  | succ k ih=>
   change ∑a∈I,(w a:ℚ)*(Nat.cast (R:=ℚ) (C k a+if f k=a then 1 else 0))=_
   simp only[Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,
    mul_ite,mul_one,mul_zero,sum_add_distrib,sum_range_succ]
   rw[ih,sum_ite_eq,if_pos (show f k∈I from hp _)]
 refine⟨f,fun k=>hp _,fun k=> ?_⟩
 rw[←hc]
 have hm:=le_mean (w:=fun a=>(w a:ℚ)) (I:=I) (t:=time (C k))
  (fun _ _=>Nat.cast_nonneg _) (hmin (C k)) hw
 apply hm.trans
 simp only[mean,time,mul_add, ←mul_div_assoc,sum_add_distrib, ←Finset.sum_div]
 rw[hs,add_div,div_div]
end Iris71
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
local instance modeAxisJoint:Mode:=⟨1075,0,47226,by decide,by decide,by decide⟩
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial Module Finset Flow Ruling
open scoped Classical Pointwise
variable{P:Ideal R}{F Q:R}{H:Raw}
variable{i j k n C G M:ℕ}{net:Net Ω (Fin 5)}
variable{E:ℚ}{tab:Layers (Dual.val M)}
local notation "unitC" => Atlas71.Physical.factor
local notation "axisCap" => (92151602049024*3120000*276800 : ℚ)
private theorem axis_witness(ss:WindowSurvey net G C E tab)(hi:i<tab.n)(hr:0<tab.R i):
  ∃j:ℕ,j≤net.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i*axisCap≤6*finrank Ω (net.V j):=by
 obtain⟨j,he,hj⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.layer i hi hr
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 refine⟨j,hjk.symm ▸ hk,he,?_⟩
 apply(le_div_iff₀ (show 0<axisCap by norm_num)).mp
 convert hj using 2<;>norm_num[Fin.prod_univ_two,Atlas71.Physical.Revised.limits]
private theorem axis_small(ss:WindowSurvey net G C E tab)(hf:F∈net.V j):
  SmallFactor F:=by
 obtain⟨ha,hb,hc⟩:=(box_mem slots).mp (ss.box j hf)
 exact(box_mem slots).mpr ⟨ha,hb,fun i=>(hc i).trans (by fin_cases i<;>decide)⟩
private theorem axis_level(ss:WindowSurvey net G C E tab)(hp:Parent P true)
  {q t:ℚ}(ht:age net C P≤t)(lo:ℕ)(h:t+(lo:ℚ)/88024≤q)
  (hj:j≤net.T)(he:(j:ℚ)/unitC C=tab.level n)
  (hf:F∈net.V j)(hn:F≠0)(hv:van net P F≤C*(lo+i)):
  (n+1:ℚ)≤tab.scale*(q+(i:ℚ)/88024):=by
 have hw:=axis_van_bound ss.weights.valid hp.prime hj hf hn
 have hr:(j:ℚ)≤(net.top P:ℚ)+C*((lo:ℚ)+i):=by
  exact_mod_cast hw.trans (Nat.add_le_add_left hv _)
 rw[mul_comm,←div_le_iff₀ tab.pos]
 change tab.level n≤_
 rw[←he]
 have hp':(0:ℚ)<C:=Nat.cast_pos.mpr ss.scale.pos
 unfold age at ht
 refine(div_le_div_of_nonneg_right hr ss.scale.fac.le).trans ?_
 rw[add_div,Atlas71.Physical.factor,
  show(C:ℚ)*((lo:ℚ)+i)/(C*88024)=(lo:ℚ)/88024+(i:ℚ)/88024 by field_simp]
 unfold Atlas71.Physical.factor at ht
 linarith only[ht,h]
private theorem axis_initial(ss:WindowSurvey net G C E tab)
  (x y a b:ℕ→ℕ):
  net.V j≤bin (axisTray x y a b 0) 1 0:=by
 intro f hf
 refine mem_bin.mpr ?_
 intro e he
 have hs:=ss.box j hf
 rw[boxSpace,mem_restrictSupport_iff] at hs
 obtain⟨hx,hy,hz⟩:=hs he
 change e 0+e 1+e 2≤88021 at hx
 change e 1+2*e 2≤28892 at hy
 have ha:e 3≤3119999:=hz 0
 have hb:e 4≤276799:=hz 1
 simp only[allowed,axisTray,range_zero,sum_empty]
 omega
structure AxisAt(net:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (F:R) (t:ℚ):Prop where
 hp:Parent P true
 plane:PlaneLaw P F 1
 graph:∃H,InGraph P F H
 pos:0<planeY F
 time:age net C P≤t
variable{α:Type} [DecidableEq α]
variable{I:Finset α}{A:α→Ideal R}{D:α→R}{t:α→ℚ}{w:α→ℕ}
private def used(f:ℕ→α)(i:ℕ):=
 ((range i).filter (fun j=>f j=f i)).card
private theorem one_step{U:System}{R₀:R}(h:Q∈successive U R₀ 1):R₀*Q∈U:=by
 change R₀^1*Q∈U at h
 rwa[pow_one] at h
private theorem axis_layer(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {q:ℕ→Tray}(hs:Units q)(he:∀i,Next (D (f i)) q i)
  {W:Form}(hw:∀i,Monotone (W i))
  (ho:∀i j:ℕ,tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j)
  (h0:axisMass q k 0=0)
  (hV:∀j,net.V j≤bin (q 0) 1 0)
  (hg:MassGrid (axisMass q))(n:ℕ)(hnr:n<tab.n):
  tab.R n*axisCap≤ ∑i∈range k,paid (axisMass q) W n i:=by
 by_cases hpos:0<tab.R n
 swap
 · exact(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) (by positivity)).trans
    (sum_nonneg fun _ _=>sum_nonneg fun _ _=>ite_nonneg (hg.1 ..) le_rfl)
 obtain⟨j,hj,hlev,hcost⟩:=axis_witness ss hnr hpos
 let Z₀:ℕ→R:=fun i=> ∏r∈range i,D (f r)
 let V:ℕ→ System:=fun i=>discount (net.V j) (Z₀ i)
 have hz:V 0=net.V j:=by
  ext Q
  change Z₀ 0*Q∈net.V j↔_
  simp[Z₀]
 have hv (i:ℕ):V (i+1)=successive (V i) (D (f i)) 1:=by
  ext Q
  change Z₀ (i+1)*Q∈net.V j↔Z₀ i*(D (f i)^1*Q)∈net.V j
  simp only[Z₀,prod_range_succ,pow_one,mul_assoc]
 have hinc (i:ℕ):V i≤bin (q i) 1 0:=by
  induction i with
  | zero=>rw[hz];exact hV j
  | succ i ih=>
   rw[hv i]
   intro Q hQ
   exact(he i Q 0).mp (ih (one_step (U:=V i) (R₀:=D (f i)) hQ))
 let d (i:ℕ):=(finrank Ω (V i):ℚ)
 have hk:d k=0:=by
  have h₁:=axis_six hs k 0
  rw[h0] at h₁
  have h₂:=(Nat.cast_le (α:=ℚ)).mpr (Submodule.finrank_mono (hinc k))
  exact le_antisymm (by unfold d;linarith only[h₁,h₂]) (Nat.cast_nonneg _)
 have hstep (i:ℕ):6*(d i-d (i+1))≤paid (axisMass q) W n i:=by
  have hi:=hc (f i) (hf i)
  obtain⟨H,hH⟩:=hi.graph
  obtain⟨r,hr⟩:=make_law hi.plane hH hi.pos
  unfold d
  rw[hv i]
  apply Law.axis_step hr hs (he i) (hinc i) hg (hw i)
  intro Q hQ hnd
  apply le_trans _ (ho i _)
  have hd (s:ℕ) (_:s< i) (hne:f s≠f i):D (f s)∉A (f i):=by
   have hs:=hc (f s) (hf s)
   exact axis_graph_ne hs.plane hs.hp (Classical.choose_spec hs.graph)
    hi.plane hi.hp hH (fun he=>hne (hn (hf s) (hf i) he))
  obtain⟨B₀,hB,hZ⟩:=axis_split f D i hi.hp.prime hd
  change Z₀ i*Q∈net.V j at hQ
  change Z₀ i=B₀*D (f i)^used f i at hZ
  have hvq:Z₀ i*Q≠0:=mul_ne_zero
   (Finset.prod_ne_zero_iff.mpr (fun s _=>(hc (f s) (hf s)).plane.prime.ne_zero))
   (by rintro rfl;exact hnd (dvd_zero _))
  rw[hZ,mul_assoc] at hQ hvq
  have hv':=Law.axis_rigid_add hr hi.plane ss.weights hi.hp (used f i)
   (axis_small ss hQ) hnd hB
  exact axis_level ss hi.hp hi.time (used f i) le_rfl hj hlev hQ hvq hv'
 have hs':=sum_le_sum (s:=range k) (fun i _=>hstep i)
 rw[←Finset.mul_sum] at hs'
 have ht:=sum_backward d 0 k
 simp only[zero_add,hk,sub_zero] at ht
 rw[ht,show d 0=(finrank Ω (net.V j):ℚ) by unfold d;rw[hz]] at hs'
 exact hcost.trans hs'
private theorem axis_empty(x y a b:ℕ→ℕ)(h:∀i,0<y i)
  (n:ℕ)(hn:28893≤n)(j:ℕ):
  axisMass (axisTray x y a b) n j=0:=by
 apply grid_zero_at
 right;left
 have hy:n≤ ∑r∈range n,y r:=by
  simpa using (sum_le_sum (s:=range n) (f:=fun _=>1) (g:=y) (fun r _=>h r))
 change 28893≤(∑r∈range n,y r)*1+2*j
 omega
private theorem axis_sum(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {T B:ℚ}(ht:0≤T)(hb:0<B)
  (hs:∀i,t (f i)+(used f i:ℚ)/88024 ≤
   T+(∑j∈range i,(w (f j):ℚ))/(88024*B)):
  let x:=fun k=>planeX (D (f k))
  let y:=fun k=>planeY (D (f k))
  let a:=fun k=>planeA (D (f k))
  let b:=fun k=>planeB (D (f k))
  let q:=axisTray x y a b
  let W:=fun i j:ℕ=>tab.scale*(T+((∑k∈range i,(w (f k):ℚ))/(88024*B)+(j:ℚ)/88024))
  (∀j,axisMass q 28893 j=0)∧Dual.val M*tab.scale*axisCap≤ mean (axisMass q) W 28893:=by
 intro x y a b q W
 have hu:Units q:=fun _=>⟨rfl,rfl⟩
 have he (i:ℕ):Next (D (f i)) q i:=
  axis_next (x:=x) (y:=y) (a:=a) (b:=b) (i:=i)
   (hc (f i) (hf i)).plane rfl rfl rfl rfl
 have hg:=axis_grid hu (fun i=>⟨_,(hc (f i) (hf i)).plane.prime.ne_zero,he i⟩)
 have h0:∀j,axisMass q 28893 j=0:=
  axis_empty x y a b (fun r=>(hc (f r) (hf r)).pos) 28893 le_rfl
 refine⟨h0,?_⟩
 have hw (i:ℕ):Monotone (W i):=by
  intro j k hj
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
   (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)))) tab.pos.le
 have ho (i j:ℕ):tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j:=by
  unfold W
  rw[←add_assoc T]
  exact mul_le_mul_of_nonneg_left (add_le_add (hs i) le_rfl) tab.pos.le
 have raw (i:ℕ) (hi:i∈range tab.n):=
  axis_layer ss hc hn f hf hu he hw ho (h0 0) (fun _=>axis_initial ss x y a b)
   hg i (mem_range.mp hi)
 apply(mul_le_mul_of_nonneg_right tab.total (show 0≤axisCap by norm_num)).trans
 rw[Finset.sum_mul]
 apply(sum_le_sum raw).trans
 exact axis_payments hg (fun _ _ _=>
  mul_nonneg tab.pos.le (add_nonneg ht (by positivity)))
def axisWidth(F:R):ℕ:=27*planeX F+124*planeY F
theorem axis_linear(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(axisWidth (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-1489907/88024/(∑u∈I,(axisWidth (D u):ℚ)) ≤
   Iris71.mean I (fun u=>(axisWidth (D u):ℚ)) t:=by
 let w:=fun a=>axisWidth (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=Iris71.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=axis_greedy I w t hw
 have ht:0≤T:=
  Iris71.le_mean (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age Atlas71.Physical.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=axis_sum ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>planeX (D (f k))
 let y:=fun k=>planeY (D (f k))
 let a:=fun k=>planeA (D (f k))
 let b:=fun k=>planeB (D (f k))
 exact axis_payment_any x y a b (fun i=>w (f i)) 28893 M T tab.scale B 1489907
  tab.pos ht hw (ng3V x y a b 28893) h0 hm
theorem axis_single(ss:WindowSurvey net G C E tab)
  (l:PlaneLaw P F 1)(hp:Parent P true)(gr:InGraph P F H)
  (hy:0<planeY F):
  ((M:ℚ)-5469532)/100000000-1489907/88024/((27*planeX F+124*planeY F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(axisWidth F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold axisWidth;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   AxisAt net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=axis_linear (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,Iris71.mean,sum_singleton,sum_singleton,
   mul_comm (axisWidth F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
def axisWidthB(F:R):ℕ:=27*planeX F+124*planeY F+7*planeB F
theorem axis_linearB(ss:WindowSurvey net G C E tab)
  (hc:∀a∈I,AxisAt net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(axisWidthB (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-1579715/88024/(∑u∈I,(axisWidthB (D u):ℚ)) ≤
   Iris71.mean I (fun u=>(axisWidthB (D u):ℚ)) t:=by
 let w:=fun a=>axisWidthB (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=Iris71.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=axis_greedy I w t hw
 have ht:0≤T:=
  Iris71.le_mean (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age Atlas71.Physical.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=axis_sum ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>planeX (D (f k))
 let y:=fun k=>planeY (D (f k))
 let a:=fun k=>planeA (D (f k))
 let b:=fun k=>planeB (D (f k))
 exact axis_payment_any x y a b (fun i=>w (f i)) 28893 M T tab.scale B 1579715
  tab.pos ht hw (axis_horizontalB x y a b 28893) h0 hm
theorem axis_singleB(ss:WindowSurvey net G C E tab)
  (l:PlaneLaw P F 1)(hp:Parent P true)(gr:InGraph P F H)
  (hy:0<planeY F):
  ((M:ℚ)-5469532)/100000000-1579715/88024/((27*planeX F+124*planeY F+7*planeB F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(axisWidthB F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold axisWidthB;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   AxisAt net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=axis_linearB (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,Iris71.mean,sum_singleton,sum_singleton,
   mul_comm (axisWidthB F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
end Iris71.Geo.Radial.Sea
end
end
