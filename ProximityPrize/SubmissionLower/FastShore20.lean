import ProximityPrize.SubmissionLower.UpperBid20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
section
section
/-! Near-height adaptation of the Sea ticket and order bounds in RibbonSea.lean. -/
namespace ahk.Geo.ahm.kRp
open ahk.Geo.ahm.Sea
variable[band:Mode]
def principal(l:ℕ):=780010554152270428*l-305851942665948666167
def nli:=band.start+band.shift
def dZw:=nli*15246162770275635472368
noncomputable def density(_h a b:ℕ):ℚ:=
 ((principal nli:ℚ)-(dZw:ℚ)*(1/a+1/b))/(band.start*88021*15356474362984:ℚ)
end ahk.Geo.ahm.kRp
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def boa(g:a5j)(w:K)(t:Finset K)(h:ℕ):Prop:=
 (∃(r:I→K)(B V:Polynomial K)(F:a5j)(a:ℕ),
  Chord r g t B V F a w∧(∀z∈t,178276≤(marks r (g z)).card) ∧
  B.natDegree≤a+(h+band.shift))∧1097≤h+band.shift∧h+band.shift≤1144 ∧
  band.start≤h∧2*(h+band.shift)≤3*h ∧
  baw.Lift.dQC g w t (h+band.shift) (band.tip+h) (3*h)
def aEK(g:a5j)(w:K)(t:Finset K)(h A B i:ℕ):System:=
 baw.avW.Mixed.aLv g w t A B 88021 28892 (band.tip+h) (3*h) (3*h) i
def nll(h d m:ℕ):ℚ:=(11048:ℚ)*d/((129/1000)*bb9*m:ℚ)
def nk4:Prop:=
 ∀{g:a5j} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 boa g w t h→910≤h→h≤5588→Γ⊆t →
 0< m→nll h d m<1→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈afE ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (nll h d m)*d*e+(e+(d:ℚ))*m
structure ajh(r:Tangent) (q:baG) (h:ℕ):Prop where
 a:0<q.a
 b:0<q.b
 A:0<q.A
 B:0<q.B
 first:q.a*(q.y*q.A+28892+(2*q.y-1)*14446)<bb9
 second:q.b*q.B<bb9
 nk1:0<r.L
 nkZ:(11048:ℚ)≤r.L*((129/1000)*bb9)
 ebound:(band.tip+h:ℚ)≤r.e*(3*h)
 α:0≤r.α
 β:0<r.β
 c:0≤r.c
 t:0≤r.t
 leading:1≤r.μ*r.β
 square:r.c-2*(r.μ*r.β-1)*r.t≤(r.μ*r.L-1/(bb9:ℚ))*r.β+r.α-8001/1000
 linear:(r.μ*r.β-1)*r.t^2-2*r.c*r.t≤8001/1000*r.α-4*r.L
 base:r.c*r.t^2≤4*r.L*r.α
 ddW:89≤40*(r.μ*r.β-1)*(r.α+r.L)
 pole:r.β/bb9≤r.α+r.L
def aDf(r:Tangent)(q:baG)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 let k:=(τ:ℚ)-j
 let d:=y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
 let v:=y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
 i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def nk2:Prop:=
 ∀{g:a5j} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  boa g s t h→910≤h→h≤5588→Γ⊆t →
  baC P F d→ bay P F H→ Law F (dZ8 H) (d0l H) (dZ5 H) G →
  ajh r (dRf F A B) h →
  (∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z)) →
  r.μ*bb9*bbg F<(Γ.card:ℚ) →
  Q∈bbj (aEK g s t h (bbf F*A) (bbg F*B) n) F i →
  ¬F∣Q→(n+1:ℚ)≤(3*h:ℚ)*aDf r (dRf F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def nkX:Prop:=
 ∀{g:a5j} {s:K} {t Γ:Finset K} {h d:ℕ}
  {P:Ideal R}{F:R}{G:Root F}{H:Raw}{L:ℚ},
  boa g s t h→910≤h→h≤5588→Γ⊆t →
  baC P F d→ bay P F H→ Law F (dZ8 H) (d0l H) (dZ5 H) G →
  dQI P→On g s P Γ→(∀z∈Γ, ¬Regular F (dZ8 H) (dZ5 H) (point g s z)) →
  6*bbi F*bbf F<bb9→(11048:ℚ)≤L*((129/1000)*bb9) →
  L*nk5 (bbh F) (bbi F)<1 →
  let m:ℚ:=nk5 (bbh F) (bbi F)
  let k:ℚ:=nk6 (bbi F) (bbf F) (bbg F)
  (Γ.card:ℚ)≤(cost (L*m)*m+1)*k+m
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
variable{x y v:ℚ}
theorem ajh.nlg(p:ajh r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/bb9)*x≤(89/10*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.nk1 p.α
 have hd:89/10≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[p.ddW]
 have hb:89/10*x*y≤(r.μ*r.β-1)*x^2+89/10*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<89/10*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem ajh.nlf(p:ajh r q h)
  (hp:10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/bb9)*x≤(10000001/1000000*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.nk1 p.α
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
theorem ajh.cubic(p:ajh r q h)(hy:0≤y)(hx:0<x):
  0≤(r.μ*(x+r.L*y)-y/bb9)*x^2*r.β -
   ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y):=by
 have ha:0≤((r.μ*r.β-1)*x+r.c*y)*(x-r.t*y)^2:=
  mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
   (mul_nonneg p.c hy)) (sq_nonneg _)
 have hb:=mul_le_mul_of_nonneg_right p.square (show 0≤y*x^2 by positivity)
 have hc:=mul_le_mul_of_nonneg_right p.linear (show 0≤y^2*x by positivity)
 have hd:=mul_le_mul_of_nonneg_right p.base (show 0≤y^3 by positivity)
 simp only[div_eq_mul_inv] at hb ⊢
 linarith only[ha,hb,hc,hd]
theorem ajh.af6(p:ajh r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*(x+r.L*y)-y/bb9)*x^2≤((8001/1000*x+4*r.L*y)*y+x^2)*v):
  x≤r.α*y+r.β*v:=by
 have hu:0<(8001/1000*x+4*r.L*y)*y+x^2:=by have:=p.nk1;positivity
 apply le_of_mul_le_mul_left _ hu
 linarith only[p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
theorem nlk{u:ℚ}(hp:0< m)
  (hu:(11048:ℚ)≤u*((129/1000)*bb9)):
  nll h d m≤u*d/m:=by
 have h₀:0<(129/1000:ℚ)*bb9:=by unfold bb9;norm_num
 have h₁:0<(m:ℚ):=by positivity
 rw[nll,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
 linarith only[mul_le_mul_of_nonneg_right hu
  (show 0≤(d:ℚ)*m by positivity)]
theorem nk7(v:nk4):nkX:=by
 intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
 obtain⟨f,hf,he,hd,hz⟩:=nld p ig ht l ha
 have hr:nll h (nk5 (bbh F) (bbi F)) 1 ≤
   u*nk5 (bbh F) (bbi F):=by
  simpa using nlk (d:=nk5 (bbh F) (bbi F)) (m:=1) (by decide) hu
 have hc:=v pk hl hh hs (by decide:0<1) (hr.trans_lt hm) hf he hd
  (fun z he=>hz _ (d0g g s z) (on₀ z he F p.mem) (on₀ z he (dZ8 H) ig.graph.law) (nz z he))
 simp only[Nat.cast_one,one_pow,mul_one] at hc
 dsimp only
 have hk:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (cost_mono hr hm)
   (Nat.cast_nonneg (α:=ℚ) (nk5 (bbh F) (bbi F))))
  (Nat.cast_nonneg (α:=ℚ) (nk6 (bbi F) (bbf F) (bbg F)))
 linarith only[hc,hk]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA baw.avW abk.Geometry MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def nk3:Prop:=
 ∀{g:a5j} {w:K} {t:Finset K} {h A B:ℕ},
 boa g w t h→910≤h→h≤5588→0<A→ A<bb9→0<B→B<bb9 →
 density h A B*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (baw.avW.Mixed.altitude 64468 88021 28892 (h+band.shift)),(Module.finrank Ω (aEK g w t h A B i):ℚ)
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
variable{f:MvPolynomial (Fin 2) Ω}{E b:ℕ}{v:ℚ}
theorem ajh.measure (p : ajh r q h) (v₀ : nk4)
    (pk : boa g s t h) (hl : 910 ≤ h) (hh : h ≤ 5588) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ afE ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*bb9*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ bb9*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (bb9:ℚ) := by norm_num [bb9]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  have hOld := p.nkZ
  have hr := nlk (h:=h) (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := aQI (Nat.cast_nonneg d) hb' hm hk h₂ (nlb hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.nlg (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := khi hm hx (by ring) h₃
  have h₅ := p.af6 (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
theorem ajh.nlh(u:ajh r q h):
  aEK g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 have hu:=kev _ _ _ _ _ _ _ hQ
 rw[ba8,mem_restrictSupport_iff] at hu
 apply bbc.mpr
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
structure nkY(q:baG) (i j d w A B τ:ℕ):Prop where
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
  (hj:(vertical F Q).rootMultiplicity G=j)(hq:Q∈bin (dRf F A₀ B₀) i 0):
  ∃d w A B,nkY (dRf F A₀ B₀) i j d w A B (vertical F Q).natDegree∧d4n Q d w A B:=by
 have hn':Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 let q:=dRf F A₀ B₀
 have hd:=bbc.mp hq
 obtain⟨e,he⟩:=support_nonempty.mpr hn'
 have hu:allowed q i 0 e:=hd e he
 unfold allowed at hu
 let d:=88021-q.x*i
 let w:=28892-q.y*i
 let A:=q.a*q.A-q.a*i-1
 let B:=q.b*q.B-q.b*i-1
 have hD:d4n Q d w A B:=by
  intro a ha
  have h₀:allowed q i 0 a:=hd a ha
  unfold allowed at h₀
  unfold d w A B
  omega
 have hj':j≤degreeOf 2 Q:=hj ▸ l.nlm hn
 have h₂:degreeOf 2 Q≤d:=degreeOf_le_iff.mpr fun a ha=>by
  have:=(hD a ha).1
  omega
 have h₃:degreeOf 2 Q≤w/2:=hD.bound
 refine⟨d,w,A,B,?_,hD⟩
 change nkY q i j d w A B (vertical F Q).natDegree
 have hs:j≤(vertical F Q).natDegree:=hj ▸ l.dJm hn
 have hc:(vertical F Q).natDegree≤degreeOf 2 Q:=
  Polynomial.natDegree_map_le.trans (bcg 2 Q)
 refine⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
  dsimp only[d,w,A,B]<;>omega
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
def nk8(q:baG)(i j τ:ℕ):ℚ:=
 (τ:ℚ)-j
def nla(q:baG)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*nk8 q i j τ
def nk9(q:baG)(i j τ:ℕ):ℚ:=
 let y:ℚ:=q.y
 y*q.B+28892+1-2*y*i-2*j+(2*y-1)*nk8 q i j τ
def nln(q:baG)(d w A B j τ:ℕ):Fin 3→ℕ:=
 nlo q.x q.y q.a q.b d w A B j τ
theorem nkY.k(a:nkY q i j d w A B τ):
  ((τ-j:ℕ):ℚ)≤nk8 q i j τ:=by
 rw[nk8,Nat.cast_sub a.rank_le]
theorem nkY.aBo(a:nkY q i j d w A B τ)(p:ajh r q h):
  nln q d w A B j τ 1<bb9:=by
 have hw:w≤28892:=by have:=a.index;omega
 have hs:(τ-j)≤14446:=by have:=a.degree_le;omega
 have ht:A≤q.a*q.A:=by have:=a.left;omega
 have hy:1≤q.y:=a.pos
 change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j))<bb9
 refine lt_of_le_of_lt ?_ p.first
 calc
  _≤q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446):=
   Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
  _=_:=by
   rw[show 2*q.y-1=q.y+(q.y-1) by omega]
   ring
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
theorem nkY.width(a:nkY q i j d w A B τ):
  (nln q d w A B j τ 0:ℚ)≤nla q i j τ:=by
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
 dsimp only[nla]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,congrArg (fun z:ℚ=>q.y*z) ht,congrArg (fun z:ℚ=>((q.x:ℚ)-q.y)*z) hw]
theorem nkY.height(a:nkY q i j d w A B τ)(p:ajh r q h):
  (nln q d w A B j τ 2:ℚ)+1≤q.b*nk9 q i j τ:=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hB:(B:ℚ)+q.b*i≤q.b*q.B:=by exact_mod_cast a.right.le
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 dsimp only[nk9]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem nkY.ae1(a:nkY q i j d w A B τ)(p:ajh r q h):
  ((nln q d w A B j τ 1+bb9*nln q d w A B j τ 2:ℕ):ℚ)≤bb9*q.b*nk9 q i j τ:=by
 have hp:0<(bb9:ℚ):=by norm_num[bb9]
 have ht:(nln q d w A B j τ 1:ℚ)≤bb9:=by exact_mod_cast (a.aBo p).le
 rw[Nat.cast_add,Nat.cast_mul]
 linarith only[ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
theorem nlc(h n i j:ℕ):
  ∃m:ℕ,n+1≤3*h*(i+j)+(band.tip+h)*m ∧
   (0< m→3*h*(i+j)+(band.tip+h)*(m-1)<n+1):=by
 have ex:∃m:ℕ,n+1≤3*h*(i+j)+(band.tip+h)*m:=by
  exact⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0<band.tip+h by have:=band.long;omega))
   (Nat.le_add_left ..)⟩
 refine⟨Nat.find ex,Nat.find_spec ex,?_⟩
 intro h₀
 exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex-1<Nat.find ex by omega))
theorem nkY.nlq(a:nkY q i j d w A B τ)(p:ajh r q h):
  0≤nk9 q i j τ:=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem nkY.finish(a:nkY q i j d w A B τ)(p:ajh r q h)
  (hc:n+1≤3*h*(i+j)+(band.tip+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*nln q d w A B j τ 0+r.β*nk9 q i j τ):
  (n+1:ℚ)≤(3*h:ℚ)*aDf r q i j τ:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.nlq p
 have hs:0≤r.L+r.α:=add_nonneg p.nk1.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*nla q i j τ+r.β*nk9 q i j τ:=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 change (n+1:ℚ)≤(3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*nla q i j τ+r.β*nk9 q i j τ))
 linarith only[h₀,h₂,h₃]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
theorem nlj(v:nk4):nk2:=by
 intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
 let j:=(vertical F Q).rootMultiplicity G
 obtain⟨d',w,A',B',c,hD⟩:=Law.sizes l hn (show(vertical F Q).rootMultiplicity G=j from rfl)
  (d4V p u.nlh i hq)
 obtain⟨m,hm,hstep⟩:=nlc h n i j
 apply nkY.finish c u hm
 intro hpos
 have hw:w/2<bb9:=by have:=c.index;unfold bb9;omega
 obtain⟨f,hf,hb,hV⟩:=l.nlp hD hn hw (show(vertical F Q).rootMultiplicity G=j from rfl)
  (show 3*h≤band.tip+h by have:=band.long;omega) (hstep hpos)
 have h₀:∀k,degreeOf k f≤nln (dRf F A B) d' w A' B' j (vertical F Q).natDegree k:=hb
 obtain⟨hc,he,hd⟩:=kcx hf ((h₀ 1).trans_lt (c.aBo u))
 refine u.measure v pk hl hh hs hpos hc
  (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
  (hd.trans (h₀ 0)) ?_ u.b ht (c.ae1 u)
 intro z he'
 apply kcz (d0g g s z)
 apply hV _ (hz z he')
 change F^i*Q∈aEK g s t h (bbf F*A) (bbg F*B) n at hq
 exact hq.2 _ ⟨z,hs he',rfl⟩
end ahk.Geo.ahm.kRp
end
end
section
/-! Near-height adaptation of the Sea ticket and order bounds in RibbonSea.lean. -/
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
namespace ahm
variable[band:Sea.Mode]
def atH.ngo(r:atH)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:a5j} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  kRp.boa g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  baC P F 1→ bay P F H→dQI P →
  bbh F=r.x→ bbi F=r.y →
  r.al≤bbf F→ bbf F≤r.ah→ r.bl≤bbg F→ bbg F≤r.bh →
  0≤N→N≤265→N*aae.scale≤Γ.card →
  (bbh F=4→ bbi F=1 →
    Γ.card≤392000*(2130706433*bbg F+30100)) →
  (3≤bbi F→0<ngn (bbh F) (bbi F) →
    Γ.card≤ngl lo (bbh F) (bbi F) (bbg F)) →
  N≤val r.rate
def a9d.ngo(b:a9d)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).ngo lo hi
end ahm
end ahk.Geo
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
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
def Cue.nlY(u:Cue)(d a:ℕ):Cue:=
 let m:=u.μ-d
 { u with μ:=m,α:=u.α+a,β:=(u.μ*u.β+m-1)/m }
def aka(_hi:ℕ):=11048*1000*Sea.nlZ/(129*bb9)+1
def Cue.slope(_u:Cue)(hi:ℕ):=aka hi
def nlz(lo:ℕ):=(band.tip+lo)*Sea.nlZ/(3*lo)+1
def Cue.tangent(u:Cue)(lo hi:ℕ):Tangent:=
 ⟨u.μ,rat Sea.nlZ u.α,rat Sea.nlZ u.β,rat Sea.nlZ (u.slope hi),
  rat Sea.nlZ u.c,rat Sea.nlZ u.t,rat Sea.nlZ (nlz lo)⟩
def Cue.box(u:Cue)(r:atH)(a b:ℕ):baG:=⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 decide (910≤lo∧hi≤5588∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl ∧
  0<u.A∧0<u.B∧0<u.β∧6*r.y*r.ah<bb9 ∧
  r.ah*(r.y*u.A+28892+(2*r.y-1)*14446)<bb9∧r.bh*u.B<bb9)
def Cue.cubic(u:Cue)(hi:ℕ):Bool:=
 let aGe:=u.μ*u.β-Sea.nlZ
 decide (Sea.nlZ≤u.μ*u.β ∧
  1000*(u.c*bb9*Sea.nlZ+u.β*Sea.nlZ)+8001*bb9*Sea.nlZ^2 ≤
   1000*(2*aGe*u.t*bb9+u.μ*(u.slope hi)*u.β*bb9+u.α*Sea.nlZ*bb9) ∧
  1000*(aGe*u.t^2+4*(u.slope hi)*Sea.nlZ^2)≤8001*u.α*Sea.nlZ^2+2000*u.c*u.t*Sea.nlZ ∧
  u.c*u.t^2≤4*(u.slope hi)*u.α*Sea.nlZ ∧
  89*Sea.nlZ^2≤40*aGe*(u.α+u.slope hi) ∧
  u.β≤bb9*(u.α+u.slope hi))
def Cue.ajC(u:Cue)(r:atH)(hi:ℕ):Bool:=
 let d:=nk5 r.x r.y
 let k:=nk6 r.y r.ah r.bh
 let v:=Sea.nlZ-(aka hi)*d
 decide ((aka hi)*d<Sea.nlZ ∧
  ((4*Sea.nlZ^2+5*Sea.nlZ*v)*d+v^2)*k+(d+u.μ*bb9*r.bh)*v^2
   ≤ r.rate*10000000*v^2)
def Cue.pre(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 u.basic r lo hi && u.cubic hi && u.ajC r hi
def anK(r:atH)(a b:ℕ):Prop:=r.al≤a∧a≤r.ah∧r.bl≤b∧b≤r.bh
def Coherent(u:Cue)(r:atH)(lo hi:ℕ):Prop:=
 910≤lo∧hi≤5588∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl∧0<u.A∧0<u.B ∧
 ∀a b h,anK r a b→lo≤h→h≤hi →
  ajh (u.tangent lo hi) (u.box r a b) h∧a*u.A<bb9∧6*r.y*a<bb9 ∧
  (let d:ℚ:=nk5 r.x r.y
   let k:ℚ:=nk6 r.y a b
   let t:=u.tangent lo hi
   rat Sea.nlZ (aka hi)*d<1 ∧
   t.μ*bb9*b+((cost (rat Sea.nlZ (aka hi)*d)*d+1)*k+d)≤Dual.val r.rate*aae.scale)
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
def Cue.dcw(u:Cue)(r:atH)(lo hi:ℕ):c2O:=
 let x:=r.x
 let y:=r.y
 let e:=nlz lo
 let d:=2*x*y-y^2
 let α:=u.slope hi+u.α
 let z:=e*(α*(d-x)+u.β*(2*y-1))
 let c:=2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
 let b:=2*e*(α*d+2*u.β*y)
 let v₀:=Sea.nlH-2*e*(α*(2*x-y)+2*u.β)
 let v:=max v₀ (2*z)
 ⟨c,b,v,1,0,y⟩
def nlF(lo A B cap wall:ℕ):Bool:=
 let w:=4*Sea.nlH*wall
 decide (3*cap*A*B*band.start*15356474362984+w*(A+B)*dZw <
  w*A*B*principal nli)
def Cue.test(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 let q:=u.box r r.al r.bl
 let d:=u.dcw r lo hi
 u.pre r lo hi && d.good q u.step u.num &&
  nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def nlL(lo:ℕ)(r:atH):Bool:=
 decide (265*Dual.unit≤r.rate) ||
 decide (r.x=4∧r.y=1 ∧
  392000*(2130706433*r.bh+30100)≤r.rate*10000000) ||
 decide (3≤r.y∧0<ngn r.x r.y ∧
  ngl lo r.x r.y r.bh≤r.rate*10000000)
def nlD(v:a9d)(w:ℕ→ Cue)(lo hi i:ℕ):Bool:=
 let r:=v.row i
 nlL lo r || (w i).test r lo hi
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:c2O}{q:baG}{l p k n:ℕ}
def Cue.origin(u:Cue)(r:atH)(lo hi:ℕ):=
 2*nlz lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.azV(u:Cue)(r:atH)(lo hi:ℕ):=
 2*nlz lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert(u:Cue)(r:atH)(lo hi:ℕ):=
 2*nlz lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.aau(u:Cue)(r:atH)(lo hi:ℕ):=
 nlz lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem nlx{x y:ℕ}(hy:0<y)(hxy:y≤x):y^2+x≤2*x*y:=by
 nlinarith only[Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line(u:Cue)(lo hi a b i j τ:ℕ)(hy:0<r.y)(hxy:r.y≤r.x):
  (Sea.nlH:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ =
   u.origin r lo hi+((Sea.nlH:ℚ)-u.azV r lo hi)*i +
   ((Sea.nlH:ℚ)-u.vert r lo hi)*j+2*u.aau r lo hi*((τ:ℚ)-j):=by
 have h₀:=nlx hy hxy
 have h₁:r.y^2≤2*r.x*r.y:=by omega
 have h₂:r.x≤2*r.x*r.y-r.y^2:=by omega
 have h₃:r.y≤2*r.x:=by omega
 have h₄:1≤2*r.y:=by omega
 unfold origin azV vert aau Sea.nlH
 simp only[tangent,aDf,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
 have hs:(Sea.nlZ:ℚ)≠0:=by norm_num[Sea.nlZ]
 field_simp
 ring
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:c2O}{q:baG}{l p k n:ℕ}
theorem nlW(a b c z y i j τ:ℕ)(hj:j≤τ):
  let v:=max (Sea.nlH-c) (2*z)
  let d:c2O:=⟨a,b,v,1,0,y⟩
  (a:ℚ)+((Sea.nlH:ℚ)-b)*i+((Sea.nlH:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
    ≤ d.afq.value i τ:=by
 intro v d
 have ha:(Sea.nlH:ℚ)-c≤v:=
  (nlU _ _).trans (by exact_mod_cast (le_max_left (Sea.nlH-c) (2*z)))
 have hb:2*(z:ℚ)≤v:=by exact_mod_cast (le_max_right (Sea.nlH-c) (2*z))
 have hc:(j:ℚ)≤τ:=by exact_mod_cast hj
 have htail:0≤d.afq.tail i τ:=le_max_left ..
 have hv:((Sea.nlH:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j)≤v*(τ:ℚ):=by
  linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
   mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
 change _≤(a:ℚ)+((Sea.nlH:ℚ)-b)*i+(v:ℚ)*τ+d.afq.tail i τ
 linarith only[hv,htail]
theorem Cue.arh(u:Cue)(lo hi a b i j τ:ℕ)(hj:j≤τ)(hy:0<r.y)(hxy:r.y≤r.x):
  (Sea.nlH:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ ≤
   (u.dcw r lo hi).afq.value i τ:=by
 rw[u.line lo hi a b i j τ hy hxy]
 exact nlW (u.origin r lo hi) (u.azV r lo hi) (u.vert r lo hi)
  (u.aau r lo hi) r.y i j τ hj
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:c2O}{q:baG}{l p k n:ℕ}
theorem nlJ{A B c w:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hc:nlF lo A B c w=true):
  3*(c:ℚ)<4*Sea.nlH*88021*(w:ℚ)*density lo A B:=by
 have hx:=Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
 push_cast at hx
 unfold density
 have hl':0<(lo:ℚ):=by exact_mod_cast hl
 have ha':0<(A:ℚ):=by exact_mod_cast ha
 have hb':0<(B:ℚ):=by exact_mod_cast hb
 have hp:0<(band.start:ℚ):=by exact_mod_cast (show 0<band.start by have:=band.low;omega)
 field_simp
 linarith only[hx]
theorem nlK{A B:ℕ}(_hl:0<lo)(ha:0<A)(hb:0<B)
  (_hh:lo≤h)(ha':A≤a)(hb':B≤b):density lo A B≤density h a b:=by
 unfold density
 gcongr
theorem nlI:0<(Sea.nlH:ℚ):=by norm_num[Sea.nlH,Sea.nlZ]
theorem c2O.nlV{a b:ℕ}
  (he:d.good q p n=true)(hg:aAv (mass q))
  (hl:0<lo)(ha:0<a)(hb:0<b)
  (hc:nlF lo a b (d.units q p n) (wall q)=true)
  (htt:lo≤h)(ha':a≤q.a*q.A)(hb':b≤q.b*q.B):
  mean (mass q) (fun i j=>(3*h:ℚ)/Sea.nlH*d.afq.value i j) (p*n) <
   density h (q.a*q.A) (q.b*q.B)*h*88021*wall q:=by
 have hh:=nlJ hl ha hb hc
 have hm:=d.nlT he hg
 have ht:=nlK hl ha hb htt ha' hb'
 have hw:=mul_le_mul_of_nonneg_left ht
  (show 0≤(4:ℚ)*Sea.nlH*88021*wall q by positivity)
 have hf:3*mean (mass q) d.afq.value (p*n) <
   (Sea.nlH:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B):=by
  linarith only[hh,hm,hw]
 rw[bbH,div_mul_eq_mul_div]
 apply(div_lt_iff₀ nlI).mpr
 linarith only[mul_lt_mul_of_pos_left hf (show 0<(h:ℚ) by exact_mod_cast hl.trans_le htt)]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:a5j}{s:K}{t Γ:Finset K}{q:baG}{d:c2O}
theorem nlP(ha:0<q.a*q.A)(hb:0<q.b*q.B)(n:ℕ):
  aEK g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 apply bbc.mpr
 intro e he
 have hb':=nl1 slots ![q.a*q.A-1,q.b*q.B-1] (f2w g s t)
  (f2t (band.tip+h) (3*h)) (n+1) hQ
 rw[ba8,MvPolynomial.mem_restrictSupport_iff] at hb'
 obtain⟨hx,hy,hs⟩:=hb' he
 have hs₀:e 3≤q.a*q.A-1:=hs 0
 have hs₁:e 4≤q.b*q.B-1:=hs 1
 simp only[allowed,Nat.mul_zero,Nat.add_zero]
 exact⟨hx,hy,by omega,by omega⟩
def nlO(g:a5j)(s:K)(t:Finset K)(h:ℕ)(q:baG):=
 ∑n∈range (baw.avW.Mixed.altitude 64468 88021 28892 (h+band.shift)),(finrank Ω (aEK g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem nlQ(sp:nk3)(pk:boa g s t h)(hl:910≤h)(hh:h≤5588)
  (ha:0<q.a*q.A)(ha':q.a*q.A<bb9)
  (hb:0<q.b*q.B)(hb':q.b*q.B<bb9):
  density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b≤6*nlO g s t h q:=by
 have he:=sp pk hl hh ha ha' hb hb'
 change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
  ≤ nlO g s t h q at he
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num:(0:ℚ)≤6))
 unfold wall
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 ring
def load(d:c2O)(h:ℕ):ahI:=fun i j=>(3*h:ℚ)/Sea.nlH*d.afq.value i j
theorem Law.nlR(p:Law F J N D G)(l:baC P F 1)
  (ha:0<bbf F)(hb:0<bbg F)(hA:0<A)(hB:0<B)
  (hd:d.good (dRf F A B) u.step u.num=true)
  (hu:∀n i, ∀Q∈bbj (aEK g s t h (bbf F*A) (bbg F*B) n) F i,
    ¬ F∣Q→(n+1:ℚ)≤load d h i ((vertical F Q).natDegree)):
  6*nlO g s t h (dRf F A B) ≤
   mean (mass (dRf F A B)) (load d h) (u.step*u.num)*bbf F*bbg F:=by
 have he:=c2O.aAn hd
 have hh:=c2O.nlX hd (nlS l ha hb)
 have hn:(0:ℚ)≤(3*h:ℚ)/Sea.nlH:=div_nonneg (by positivity) nlI.le
 exact Law.integrate p l ha hb (nlP (q:=dRf F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
  (fun i _ j k hj=>mul_le_mul_of_nonneg_left (he.mono i hj) hn)
  (fun i hi j=>mul_nonneg hn (he.nonneg hi.le j))
  (hh.right _ 0 le_rfl) (fun n i _=>hu n i) (baw.avW.Mixed.altitude 64468 88021 28892 (h+band.shift))
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:a5j}{s:K}{t Γ:Finset K}{q:baG}{d:c2O}
theorem Cue.af6(u:Cue)(lo hi h i j τ a b:ℕ)(hj:j≤τ)
  (hy:0<r.y)(hxy:r.y≤r.x):
  (3*h:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ ≤
   load (u.dcw r lo hi) h i τ:=by
 rw[load,div_mul_eq_mul_div]
 apply(le_div_iff₀ nlI).mpr
 rw[mul_assoc,mul_comm _ (Sea.nlH:ℚ)]
 exact mul_le_mul_of_nonneg_left (u.arh lo hi a b i j τ hj hy hxy) (by positivity)
theorem Cue.regular(op:nk2)(sp:nk3)(pk:boa g s t h)
  (ht:Γ⊆t)(hl:lo≤h)(hh:h≤hi)
  (l:baC P F 1)(gr:bay P F H)
  (p:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=r.x)(hy:bbi F=r.y)
  (hc:anK r (bbf F) (bbg F))(hs:∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z))
  (ok:u.test r lo hi=true)(he:Coherent u r lo hi):
  (Γ.card:ℚ)≤(u.tangent lo hi).μ*bb9*bbg F:=by
 by_contra! hbig
 obtain⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩:=he
 obtain⟨fit,ha',_⟩:=coh _ _ _ hc hl hh
 simp only[test,Bool.and_eq_true] at ok
 obtain⟨⟨_,hgood⟩,ad3⟩:=ok
 let q:=dRf F u.A u.B
 let d:=u.dcw r lo hi
 have ha:=h₂.trans_le hc.1
 have hb:=h₃.trans_le hc.2.2.1
 have eq:q=u.box r (bbf F) (bbg F):=by simp only[q,box,dRf,hx,hy]
 have hg:d.good q u.step u.num=true:=eq.symm ▸
  (show d.good (u.box r (bbf F) (bbg F)) u.step u.num=true from hgood)
 have hv:nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)=true:=by
  rw[eq];exact ad3
 have hl':=h₀.trans hl
 have hh':=hh.trans h₁
 have hr:=c2O.nlV hg (nlS l ha hb) (by omega:0<lo)
  (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB) hv hl
  (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
 have hw:=nlQ (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
 have ht':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr
  (show 0<(bbf F:ℚ) by exact_mod_cast ha)) (show 0<(bbg F:ℚ) by exact_mod_cast hb)
 refine ht'.not_ge (hw.trans (Law.nlR p l ha hb hA hB hg ?_))
 intro n i Q hQ hd
 have fit':ajh (u.tangent lo hi) (dRf F u.A u.B) h:=by change ajh _ q _;rw[eq];exact fit
 have hx':=op pk hl' hh' ht l gr p fit' hs hbig hQ hd
 change (n+1:ℚ)≤(3*h:ℚ)*aDf (u.tangent lo hi) q i _ _ at hx'
 rw[eq] at hx'
 exact hx'.trans (u.af6 lo hi h i _ _ _ _ (p.dJm hd) hy₀ hxy)
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
theorem gj8:0<(Sea.nlZ:ℚ):=by norm_num[Sea.nlZ]
theorem nlC(hi:ℕ):0<rat Sea.nlZ (aka hi):=
 div_pos (by unfold aka;positivity) gj8
theorem nlB(_hh:h≤hi):
  (11048:ℚ)≤rat Sea.nlZ (aka hi)*((129/1000)*bb9):=by
 have hp:0<129*bb9:=by decide
 have hn:11048*1000*Sea.nlZ≤(129*bb9)*aka hi:=
  (Nat.lt_mul_div_succ _ hp).le
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hn
 push_cast at ht
 unfold rat
 have hs:=gj8
 field_simp
 norm_num[bb9]
 linarith only[ht]
theorem nlA(hl:910≤lo)(hm:lo≤h):
  (band.tip+h:ℚ)≤rat Sea.nlZ (nlz lo)*(3*h):=by
 have hp:0<3*lo:=by omega
 have hn:(band.tip+lo)*Sea.nlZ≤(3*lo)*nlz lo:=(Nat.lt_mul_div_succ _ hp).le
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hn
 push_cast at ht
 have hs:=gj8
 have he:(lo:ℚ)≤h:=by exact_mod_cast hm
 have hl₀:(0:ℚ)<lo:=by exact_mod_cast (show 0<lo by omega)
 unfold rat
 field_simp
 apply le_of_mul_le_mul_left _ hl₀
 linarith only[mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℚ) h),
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) band.tip)) hs.le]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
theorem Cue.nly(hb:u.basic r lo hi=true)(hc:u.cubic hi=true)
  (hx:anK r a b)(hl:lo≤h)(hh:h≤hi):
  ajh (u.tangent lo hi) (u.box r a b) h:=by
 obtain⟨hlo,_,_,_,ha,hb,hA,hB,hu,_,hf,hs⟩:=of_decide_eq_true hb
 obtain⟨hp,hsq,hline,hbase,hdisc,hpole⟩:=of_decide_eq_true hc
 obtain⟨ha',ha'',hb',hb''⟩:=hx
 have hd:=gj8
 have hm:=Nat.cast_le (α:=ℚ) |>.mpr hp
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr hsq
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hline
 have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hbase
 have hdisc':=Nat.cast_le (α:=ℚ) |>.mpr hdisc
 have hpole':=Nat.cast_le (α:=ℚ) |>.mpr hpole
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hm h₂ h₁ h₀ hdisc' hpole'
 have hpos:0<rat Sea.nlZ (u.slope hi):=by
  exact nlC hi
 refine⟨ha.trans_le ha',hb.trans_le hb',hA,hB,
  (Nat.mul_le_mul_right _ ha'').trans_lt hf,(Nat.mul_le_mul_right _ hb'').trans_lt hs,
  hpos,?_,nlA hlo hl,hG6 ..,?_,hG6 ..,hG6 ..,
  ?_,?_,?_,?_,?_,?_⟩
 · exact nlB hh
 · exact div_pos (by exact_mod_cast hu:(0:ℚ)<u.β) hd
 · dsimp only[Cue.tangent,rat]
   field_simp
   linarith only[hm]
 · dsimp only[Cue.tangent,rat]
   have hpp:0<(bb9:ℚ):=by norm_num[bb9]
   field_simp
   rw[show(bb9:ℚ)=2130706433 by norm_num[bb9]]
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
   have hpp:0<(bb9:ℚ):=by norm_num[bb9]
   field_simp
   rw[show(bb9:ℚ)=2130706433 by norm_num[bb9]]
   linarith only[hpole']
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
theorem nl0{S L d k m n:ℕ}(h:L*d<S)
  (ht:((4*S^2+5*S*(S-L*d))*d+(S-L*d)^2)*k+(d+m)*(S-L*d)^2 ≤
   n*10000000*(S-L*d)^2):
  rat S L*d<1 ∧
  (m:ℚ)+((cost (rat S L*d)*d+1)*k+d)≤Dual.val n*aae.scale:=by
 have hs:0<(S:ℚ):=by exact_mod_cast (Nat.zero_le _).trans_lt h
 have hl:(L:ℚ)*d<S:=by exact_mod_cast h
 have hv:=sub_pos.mpr hl
 have hr:1-rat S L*d=(S-L*(d:ℚ))/S:=by unfold rat;field_simp
 have hc:cost (rat S L*d)*(S-L*(d:ℚ))^2≤4*(S:ℚ)^2+5*S*(S-L*(d:ℚ)):=by
  have hi:0≤rat S L*d:=mul_nonneg (hG6 ..) (Nat.cast_nonneg _)
  have hj:rat S L*d<1:=sub_pos.mp (hr.symm ▸ (div_pos hv hs))
  have hk:=nlG hi hj
  rw[hr] at hk
  field_simp at hk
  linarith only[hk]
 have ht':=Nat.cast_le (α:=ℚ) |>.mpr ht
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.le,Nat.cast_ofNat] at ht'
 have hn:Dual.val n*aae.scale=(n:ℚ)*10000000:=by
  unfold Dual.val Dual.unit rat aae.scale
  push_cast
  ring
 refine⟨sub_pos.mp (hr.symm ▸ (div_pos hv hs)),?_⟩
 rw[hn]
 apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
 linarith only[ht',mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) d)) (Nat.cast_nonneg (α:=ℚ) k)]
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
theorem nlE(h:u.pre r lo hi=true):Coherent u r lo hi:=by
 simp only[Cue.pre,Bool.and_eq_true] at h
 obtain⟨⟨hd,hc⟩,hf⟩:=h
 obtain⟨hl,hh,hy,hxy,ha,hb,hA,hB,_,hs,_,_⟩:=of_decide_eq_true hd
 refine⟨hl,hh,hy,hxy,ha,hb,hA,hB,?_⟩
 intro a b h h₁ h₂ h₃
 have fit:=Cue.nly hd hc h₁ h₂ h₃
 obtain⟨_,ha',_,hb'⟩:=h₁
 have hU:u.A≤r.y*u.A+28892+(2*r.y-1)*14446:=
  (Nat.le_mul_of_pos_left _ hy).trans (by omega)
 refine⟨fit,(Nat.mul_le_mul_left a hU).trans_lt fit.first,
  (Nat.mul_le_mul_left _ ha').trans_lt hs,?_⟩
 obtain⟨hc₀,ad3⟩:=of_decide_eq_true hf
 obtain⟨hr,ht⟩:=nl0 hc₀ ad3
 have hm:(u.μ:ℚ)*bb9*b≤ ↑(u.μ*bb9*r.bh):=by
  rw[Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb') (by positivity)
 have hk:(nk6 r.y a b:ℚ)≤nk6 r.y r.ah r.bh:=
  Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')))
 have hu:=nlb hr
 refine⟨hr,le_trans (add_le_add hm (add_le_add (mul_le_mul_of_nonneg_left hk ?_) le_rfl)) ht⟩
 exact add_nonneg (mul_nonneg hu.le (Nat.cast_nonneg _)) zero_le_one
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:a5j}{s:K}{t Γ:Finset K}{q:baG}{d:c2O}
theorem Cue.valid(op:nk2)(bp:nkX)(sp:nk3)
  (ok:u.test r lo hi=true):r.ngo lo hi:=by
 intro P F H g s t Γ h N pk hl hh ht hz l gr asH hx hy ha ha' hb hb' _ _ hn _ _
 have hpre:=ok
 simp only[Cue.test,Bool.and_eq_true] at hpre
 have he:=nlE hpre.1.1
 have hc:anK r (bbf F) (bbg F):=⟨ha,ha',hb,hb'⟩
 obtain⟨G,p⟩:=bbb l gr (he.2.2.1.trans_eq hy.symm)
 let test (z:K):Prop:=Regular F (dZ8 H) (dZ5 H) (point g s z)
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
 have hh₁:=bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p asH
  (fun z h=>hz z (hb₁ h)) (fun z h=>(mem_filter.mp h).2) hsa (nlB hh) hd
 have hm:(reg.card:ℚ)+bad.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not test
 apply le_of_mul_le_mul_right _ (show(0:ℚ)<aae.scale by norm_num[aae.scale])
 exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
theorem nlM{N:ℚ}{k:ℕ}(h:N*aae.scale≤k)(hr:k≤r.rate*10000000):
  N≤Dual.val r.rate:=by
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hr
 norm_num[aae.scale,Dual.val,Dual.unit,rat] at h ht ⊢
 linarith only[h,ht]
theorem nlN(h:nlL lo r=true):r.ngo lo hi:=by
 intro P F H g s t Γ h₁ N _ _ _ _ _ _ _ _ hx hy _ _ _ hb _ hn hm h₄ h₃
 simp only[nlL,Bool.or_eq_true,decide_eq_true_eq] at h
 rcases h with (h|⟨h₁,h₂,hc⟩)|⟨h₁,h₂,hc⟩
 · apply hn.trans
   unfold Dual.val Dual.unit rat
   rw[le_div_iff₀ (by norm_num)]
   exact_mod_cast h
 · exact nlM hm ((h₄ (hx.trans h₁) (hy.trans h₂)).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
 have h':=h₃ (h₁.trans_eq hy.symm) (by rwa[hx,hy])
 rw[hx,hy] at h'
 exact nlM hm (h'.trans ((nl2 _ _ _ hb).trans hc))
end ahk.Geo.ahm.kRp
end
end
section
/-! Near-height adaptation of the Sea ticket and order bounds in RibbonSea.lean. -/
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable [band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable {P:Ideal R} {d w A B i j n τ:ℕ} {F Q J D N:R} {G:Root F}
variable {q:baG} {e:kbU} {U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable {g:a5j} {s:K} {t Γ:Finset K} {h m:ℕ}
variable {H:Raw} {r:Tangent}
def clipped (r:Tangent) (q:baG) (i j τ B:ℕ):=
 aDf r q i j τ-r.e*r.β*q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)
theorem nkY.nma (a:nkY q i j d w A B τ) (p:ajh r q h):
  (nln q d w A B j τ 2:ℚ)+1≤q.b*(nk9 q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hb:(q.b:ℚ)≠0:=by exact_mod_cast p.b.ne'
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 have heq:(q.b:ℚ)*((B:ℚ)/q.b)=B:=mul_div_cancel₀ _ hb
 dsimp only[nk9]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  congrArg (fun z:ℚ=>q.y*z) heq]
theorem nkY.nl7 (a:nkY q i j d w A B τ) (p:ajh r q h):
  ((nln q d w A B j τ 1+bb9*nln q d w A B j τ 2:ℕ):ℚ)≤bb9*q.b*(nk9 q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hp:0<(bb9:ℚ):=by norm_num[bb9]
 have ht:(nln q d w A B j τ 1:ℚ)≤bb9:=by exact_mod_cast (a.aBo p).le
 rw[Nat.cast_add,Nat.cast_mul]
 calc
  _≤(bb9:ℚ)+bb9*nln q d w A B j τ 2:=add_le_add ht le_rfl
  _=(bb9:ℚ)*((nln q d w A B j τ 2:ℚ)+1):=by ring
  _≤_:=by
   rw[mul_assoc (bb9:ℚ) (q.b:ℚ)]
   exact mul_le_mul_of_nonneg_left (a.nma p) hp.le
theorem nkY.nmi (a:nkY q i j d w A B τ) (p:ajh r q h):
  0≤(nk9 q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.nma p)) hp
theorem nkY.nl9 (a:nkY q i j d w A B τ) (p:ajh r q h)
  (hc:n+1≤3*h*(i+j)+(band.tip+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*nln q d w A B j τ 0+r.β*(nk9 q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b))):
  (n+1:ℚ)≤(3*h:ℚ)*clipped r q i j τ B:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.nmi p
 have hs:0≤r.L+r.α:=add_nonneg p.nk1.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*nla q i j τ+r.β*(nk9 q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 dsimp only[clipped,aDf,nla,nk8,nk9] at h₃ ⊢
 linarith only[h₀,h₂,h₃]
def nl5:Prop:=
 ∀{g:a5j} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R} {F Q:R} {G:Root F} {H:Raw} {r:Tangent},
  boa g s t h→910≤h→h≤5588→Γ⊆t →
  baC P F d→ bay P F H→ Law F (dZ8 H) (d0l H) (dZ5 H) G →
  ajh r (dRf F A B) h →
  (∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z)) →
  r.μ*bb9*bbg F<(Γ.card:ℚ) →
  Q∈bbj (aEK g s t h (bbf F*A) (bbg F*B) n) F i →
  ¬F∣Q→ ∀Q₀∈bin (dRf F A B) i 0,vertical F Q₀=vertical F Q →
  ∃e∈Q₀.support,(vertical F Q).rootMultiplicity G≤e 2 ∧
   (n+1:ℚ)≤(3*h:ℚ)*clipped r (dRf F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree) (e 4)
theorem nmh (v:nk4):nl5:=by
 intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn Q₀ h₀ heq
 let j:=(vertical F Q).rootMultiplicity G
 obtain⟨d',w,A',B',c₀,hD⟩:=Law.sizes l hn (show(vertical F Q).rootMultiplicity G=j from rfl)
  (d4V p u.nlh i hq)
 have hne:¬F∣Q₀:=by
  rintro ⟨a,rfl⟩
  apply hn
  apply bcl l.prime l.free l.balance.positive
  have hv:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  rw[←heq,map_mul,bcm F l.free,hv,map_zero,zero_mul]
 obtain⟨a,ha,ea⟩:=exists_mem_eq_sup _ (support_nonempty.mpr
  (show Q₀≠0 by rintro rfl;exact hne (dvd_zero _))) (fun e:kbU=>e 2)
 have ha':j≤a 2:=by
  have hx:=l.nlm (G:=G) hne
  rw[heq,degreeOf_eq_sup,ea] at hx
  exact hx
 let top:=Q₀.support.filter (fun e=>j≤e 2)
 obtain⟨e,he,ee⟩:=exists_mem_eq_sup _ (show top.Nonempty from
  ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩) (fun u:kbU=>u 4)
 obtain⟨he₀,hj⟩:=mem_filter.mp he
 refine⟨e,he₀,hj,?_⟩
 have hB:=(bbc.mp h₀ e he₀).2.2.2
 let big:=bbf F*A-bbf F*i-1
 have hleft:A'≤big:=by
  have hl':=c₀.left
  dsimp only[dRf] at hl'
  unfold big
  omega
 have hD':d4n Q d' w big B':=by
  intro a ha
  obtain⟨h₁,h₂,h₃,h₄⟩:=hD a ha
  exact⟨h₁,h₂,h₃.trans hleft,h₄⟩
 have c:nkY (dRf F A B) i j d' w big (e 4) (vertical F Q).natDegree:=
  { c₀ with
    right:=hB
    left:=by
     have hl':=c₀.left
     dsimp only[dRf,big] at *
     omega }
 have hh':nl4 Q₀ d' w big (e 4) j:=by
  intro u hu hv
  have⟨hd,hw,ha,_⟩:=bbc.mp h₀ u hu
  have hd':=c.total
  have hw':=c.index
  have left:=c₀.left
  refine⟨by omega,by omega,?_,(le_sup (s:=top) (f:=fun u:kbU=>u 4)
   (mem_filter.mpr ⟨hu,hv⟩)).trans_eq ee⟩
  dsimp only[dRf,big] at left ha ⊢
  omega
 obtain⟨m,hm,hstep⟩:=nlc h n i j
 apply c.nl9 u hm
 intro hpos
 have hw:w/2<bb9:=by have:=c.index;unfold bb9;omega
 obtain⟨f,hf,hb,hV⟩:=Law.nmb l hD' hh' heq hn hw (show(vertical F Q).rootMultiplicity G=j from rfl)
  (show 3*h≤band.tip+h by have:=band.long;omega) (hstep hpos)
 have h₀:∀k,degreeOf k f≤nln (dRf F A B) d' w big (e 4) j (vertical F Q).natDegree k:=hb
 obtain⟨hc,he,hd⟩:=kcx hf ((h₀ 1).trans_lt (c.aBo u))
 refine u.measure v pk hl hh hs hpos hc
  (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
  (hd.trans (h₀ 0)) ?_ u.b ht (c.nl7 u)
 intro z he'
 apply kcz (d0g g s z)
 apply hV _ (hz z he')
 change F^i*Q∈aEK g s t h (bbf F*A) (bbg F*B) n at hq
 exact hq.2 _ ⟨z,hs he',rfl⟩
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
open ahk.Geo.ahm.Sea
variable [band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
open ahk.Certificate
def Cue.ap7 (u:Cue) (r:atH) (lo hi:ℕ):nl3:=
 let v:=Sea.nlH-u.vert r lo hi
 let z:=2*u.aau r lo hi
 let s:=2*nlz lo*u.β*r.y
 ⟨u.origin r lo hi,u.azV r lo hi,v,z,s+(s*z+(v-z)-1)/(v-z),s⟩
open Sea.nl3 Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable {r:atH} {u:Cue} {lo hi h i j τ a b:ℕ}
theorem Cue.short (hy:0<r.y) (hx:r.y≤r.x)
  (ok:(u.ap7 r lo hi).check u.B=true) (a b i j τ B:ℕ):
  let p:=u.ap7 r lo hi
  (Sea.nlH:ℚ)*clipped (u.tangent lo hi) (u.box r a b) i j τ B =
   (p.c:ℚ)+((Sea.nlH:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((u.B:ℚ)-i-(B:ℚ)/b):=by
 obtain⟨_,_,hv,_⟩:=of_decide_eq_true ok
 change 0<Sea.nlH-u.vert r lo hi at hv
 have he:u.vert r lo hi≤Sea.nlH:=by omega
 dsimp only[clipped]
 rw[mul_sub,u.line lo hi a b i j τ hy hx]
 simp only[ap7,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
 simp only[tangent,box,rat,Sea.nlH,Sea.nlZ]
 norm_num
 ring
theorem Cue.nl6 {P:Ideal R} {F:R} {G:Root F} {H:Raw}
  {g:a5j} {s:K} {t Γ:Finset K} {d n:ℕ}
  (tp:nl5) (pk:boa g s t h) (hl:910≤h) (hh:h≤5588)
  (ht:Γ⊆t) (l:baC P F d) (gr:bay P F H)
  (p:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (fit:ajh (u.tangent lo hi) (dRf F u.A u.B) h)
  (hs:∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z))
  (hbig:(u.tangent lo hi).μ*bb9*bbg F<(Γ.card:ℚ))
  (eq:dRf F u.A u.B=u.box r (bbf F) (bbg F))
  (hy:0<r.y) (hx:r.y≤r.x) (ok:(u.ap7 r lo hi).check u.B=true) (i:ℕ):
  ((u.ap7 r lo hi).aOD h (bbg F) u.B).nl8 F
   (aEK g s t h (bbf F*u.A) (bbg F*u.B) n) (dRf F u.A u.B) i n:=by
 intro Q hQ hd Q₀ h₀ he
 have hne:¬F∣Q₀:=by
  rintro ⟨a,rfl⟩
  apply hd
  apply bcl p.prime p.free p.balance.positive
  have hv:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  rw[←he,map_mul,bcm F p.free,hv,map_zero,zero_mul]
 obtain⟨e,he',hj,ht'⟩:=tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
 let q:=u.ap7 r lo hi
 let key:=fun e:kbU=>q.v*bbg F*e 2+q.s*e 4
 have hQ₀:=support_nonempty.mpr (show Q₀≠0 by rintro rfl;exact hne (dvd_zero _))
 obtain⟨f,hf,ef⟩:=exists_mem_eq_sup _ hQ₀ key
 obtain⟨a,ha,ea⟩:=exists_mem_eq_sup _ hQ₀ (fun e:kbU=>e 2)
 have hd':(vertical F Q).natDegree≤a 2:=by
  rw[←he,←ea,←degreeOf_eq_sup]
  exact Polynomial.natDegree_map_le.trans (bcg 2 Q₀)
 have hm:q.v*bbg F*(vertical F Q).natDegree≤key f:=
  (Nat.mul_le_mul_left _ hd').trans ((Nat.le_add_right _ _).trans ((le_sup (f:=key) ha).trans_eq ef))
 refine⟨f,hf,ht'.trans (le_trans (le_of_eq ?_) (nl3.cut (h:=h) ok fit.b
  ((bbc.mp h₀ e he').2.2.2) hj hm ((le_sup (f:=key) he').trans_eq ef)))⟩
 rw[eq]
 have hp:=Cue.short hy hx ok (bbf F) (bbg F) i
  ((vertical F Q).rootMultiplicity G) (vertical F Q).natDegree (e 4)
 dsimp only[Cue.box] at hp ⊢
 rw[←hp]
 unfold Sea.nl3.nmc
 field_simp [nlI.ne']
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
open ahk.Geo.ahm.Sea
variable [band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
namespace nl3
variable {p:nl3} {h b B:ℕ} {F:R}
theorem nmd {a b lo h:ℕ} {V:ℕ→ System} {P:Ideal R}
  {r k A:ℕ} (l:baC P F 1)
  (hl:0<lo) (ht:lo≤h) (hh:901≤h)
  (ha:0<a) (hb:0<b) (ha':a≤bbf F*A) (hb':b≤bbg F*B)
  (pa:0<bbf F) (pb:0<bbg F)
  (ok:p.check B=true) (hg:(p.dcw B).good (dRf F A B) r k=true)
  (hc:nlF lo a b ((p.dcw B).units (dRf F A B) r k) (wall (dRf F A B))=true)
  (hu:∀n,V n≤bin (dRf F A B) 0 0)
  (ho:∀n, ∀i<r*k,(p.aOD h (bbg F) B).nl8 F (V n) (dRf F A B) i n)
  (t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ)) <
   density h (bbf F*A) (bbg F*B)*h*88021*wall (dRf F A B)*bbf F*bbg F:=by
 obtain⟨sc,hcp,hs,hx,h₀,h₁,h₂⟩:=Sea.nl3.prop ok pb hh
 have ht':=Tilt.bound l pa pb sc hcp hs hx hu ho (Sea.nl3.mul_pos h) h₀ h₁ h₂ hg t
 have hd:=nlJ hl ha hb hc
 have hw:=mul_le_mul_of_nonneg_left (nlK hl ha hb ht ha' hb')
  (show 0≤(4:ℚ)*Sea.nlH*88021*wall (dRf F A B) by positivity)
 have hp:0<(h:ℚ):=by exact_mod_cast hl.trans_le ht
 have he:Sea.nl3.nmc h*((p.dcw B).units (dRf F A B) r k:ℚ) <
   4*(density h (bbf F*A) (bbg F*B)*h*88021*wall (dRf F A B)):=by
  rw[Sea.nl3.nmc,div_mul_eq_mul_div]
  apply(div_lt_iff₀ nlI).mpr
  linarith only[mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
 have hu':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
  (show(0:ℚ)<bbf F by exact_mod_cast pa)) (show(0:ℚ)<bbg F by exact_mod_cast pb)
 linarith only[hu',ht']
end nl3
end ahk.Geo.ahm.kRp
end
noncomputable section
namespace ahk.Geo.ahm.kRp
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.Sea
variable [band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable {r:atH} {u:Cue} {lo hi h i j a b:ℕ}
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable {P:Ideal R} {F J D N:R} {G:Root F} {H:Raw} {A B n:ℕ}
variable {g:a5j} {s:K} {t Γ:Finset K} {q:baG} {d:c2O}
def Cue.nme (u:Cue) (r:atH) (lo hi:ℕ):=
 let q:=u.box r r.al r.bl
 let t:=u.ap7 r lo hi
 let d:=t.dcw u.B
 u.pre r lo hi && t.check u.B && d.good q u.step u.num &&
  nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
theorem Cue.nmf (tp:nl5) (sp:nk3) (pk:boa g s t h)
  (ht:Γ⊆t) (hl:lo≤h) (hh:h≤hi)
  (l:baC P F 1) (gr:bay P F H)
  (p:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=r.x) (hy:bbi F=r.y)
  (hc:anK r (bbf F) (bbg F)) (hs:∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z))
  (ok:u.nme r lo hi=true) (he:Coherent u r lo hi):
  (Γ.card:ℚ)≤(u.tangent lo hi).μ*bb9*bbg F:=by
 by_contra! hbig
 obtain⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩:=he
 obtain⟨fit,ha',_⟩:=coh _ _ _ hc hl hh
 simp only[nme,Bool.and_eq_true] at ok
 obtain⟨⟨⟨_,hok⟩,hgood⟩,ad3⟩:=ok
 let q:=dRf F u.A u.B
 let d:=(u.ap7 r lo hi).dcw u.B
 have ha:=h₂.trans_le hc.1
 have hb:=h₃.trans_le hc.2.2.1
 have eq:q=u.box r (bbf F) (bbg F):=by simp only[q,box,dRf,hx,hy]
 have hg:d.good q u.step u.num=true:=eq.symm ▸
  (show d.good (u.box r (bbf F) (bbg F)) u.step u.num=true from hgood)
 have hv:nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)=true:=by
  rw[eq];exact ad3
 have hl':=h₀.trans hl
 have hh':=hh.trans h₁
 have fit':ajh (u.tangent lo hi) (dRf F u.A u.B) h:=by change ajh _ q _;rw[eq];exact fit
 have hw:=nlQ (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
 have he:=nl3.nmd (V:=aEK g s t h (bbf F*u.A) (bbg F*u.B)) l
  (by omega:0<lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
  (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  ha hb hok hg hv (fun _=>fit'.nlh)
  (fun _ i _=>nl6 tp pk hl' hh' ht l gr p fit' hs hbig eq hy₀ hxy hok i)
  (baw.avW.Mixed.altitude 64468 88021 28892 (h+band.shift))
 exact he.not_ge hw
theorem Cue.nmg (tp:nl5) (bp:nkX) (sp:nk3)
  (ok:u.nme r lo hi=true):r.ngo lo hi:=by
 intro P F H g s t Γ h N pk hl hh ht hz l gr asH hx hy ha ha' hb hb' _ _ hn _ _
 have hpre:=ok
 simp only[Cue.nme,Bool.and_eq_true] at hpre
 have he:=nlE hpre.1.1.1
 have hc:anK r (bbf F) (bbg F):=⟨ha,ha',hb,hb'⟩
 obtain⟨G,p⟩:=bbb l gr (he.2.2.1.trans_eq hy.symm)
 let test (z:K):Prop:=Regular F (dZ8 H) (dZ5 H) (point g s z)
 let reg:=Γ.filter test
 let bad:=Γ.filter fun z=> ¬test z
 have hr:reg⊆Γ:=Finset.filter_subset ..
 have hb₁:bad⊆Γ:=Finset.filter_subset ..
 have hh₀:=nmf tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
  (fun z h=>(mem_filter.mp h).2) ok he
 obtain⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩:=he
 obtain⟨fit,_,hsa,hd,hpay⟩:=he' _ _ _ hc hl hh
 rw[←hy] at hsa
 rw[←hx,←hy] at hd hpay
 have hh₁:=bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p asH
  (fun z h=>hz z (hb₁ h)) (fun z h=>(mem_filter.mp h).2) hsa (nlB hh) hd
 have hm:(reg.card:ℚ)+bad.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not test
 apply le_of_mul_le_mul_right _ (show(0:ℚ)<aae.scale by norm_num[aae.scale])
 exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
end ahk.Geo.ahm.kRp
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.kRp
open baw baw.baA abk.Geometry Finset Module ahk.Geo.ahm.Sea
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed baw.avW.Mixed.dQE.kRE
def kRy(aTa:Fin 3):ℕ:=if aTa=0 then 1086 else if aTa=1 then 900 else 0
theorem nlu(aTa:Fin 3):kRy aTa≤1086:=by fin_cases aTa<;>decide
abbrev mode(aTa:Fin 3):Sea.Mode:=
 ⟨1097,0,47207-2*kRy aTa,by decide,by have:=nlu aTa;omega,by decide⟩
variable{r:I→K}{B V:Polynomial K}{g F:a5j}{w:K}{t:Finset K}{a h:ℕ}
theorem nlv(aTa:Fin 3)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (hl:1097≤h)(hh:h≤1144)(hd:B.natDegree≤a+h)
  (lf:dQC g w t h (47207-2*kRy aTa+h) (3*h)):
  @boa (mode aTa) g w t h:=by
 refine⟨⟨r,B,V,F,a,c,agree,?_⟩,?_,?_,hl,?_,?_⟩
 · change B.natDegree≤a+(h+0)
   simpa only[Nat.add_zero] using hd
 · change 1097≤h+0
   simpa only[Nat.add_zero] using hl
 · change h+0≤1144
   simpa only[Nat.add_zero] using hh
 · change 2*(h+0)≤3*h
   omega
 · change dQC g w t (h+0) (47207-2*kRy aTa+h) (3*h)
   simpa only[Nat.add_zero] using lf
theorem site(aTa:Fin 3)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (hl:a+1097≤B.natDegree)(hh:B.natDegree+a≤1144)
  (hroot:kRy aTa≤baw.Lift.d3g.d3i B):
  @boa (mode aTa) g w t (B.natDegree+a):=by
 obtain⟨hm,f⟩:=baw.Lift.d3g.d3j c hl hh
 have ht:=nlu aTa
 apply nlv aTa c agree (by omega) hh (by omega)
 exact f (3*(B.natDegree+a)) (47207-2*kRy aTa+(B.natDegree+a))
  (by omega) (by omega) (by omega) (by omega)
variable[band:Sea.Mode]
theorem nlr{h A B:ℕ}(hh:band.start≤h)(ha:0<A)(hb:0<B):
  36*(density h A B*(h*88021)*(A*B*15356474362984))≤(nfU A B (h+band.shift):ℚ):=by
 have h0:=band.low
 have hd:=band.small
 have hp:305851942665948666167≤780010554152270428*nli:=by unfold nli;omega
 have hi:(band.start:ℚ)≤h:=by exact_mod_cast hh
 have ha':(0:ℚ)<A:=by exact_mod_cast ha
 have hb':(0:ℚ)<B:=by exact_mod_cast hb
 have hl':(0:ℚ)<band.start:=by exact_mod_cast (show 0<band.start by omega)
 have hc:0≤305851942665948666167-780010554152270428*(band.shift:ℚ):=by
  have:(band.shift:ℚ)≤128:=by exact_mod_cast hd
  linarith
 unfold density dZw principal nfU
 push_cast [Nat.cast_sub hp]
 unfold nli
 push_cast
 field_simp
 have v:=mul_nonneg (sub_nonneg.mpr hi) (add_nonneg
  (mul_nonneg (mul_pos ha' hb').le hc)
  (show 0≤((A:ℚ)+B)*band.shift*15246162770275635472368 by positivity))
 linarith only[v]
theorem nls : nk3 := by
  intro g w t h A B pk _ _ ha _ hb _
  obtain ⟨⟨r,B₀,V,F,a,c,agree,he⟩,lo,hi,hs,hc,hlift⟩ := pk
  obtain ⟨nh,hd,U,hu⟩ := nfW A B ha hb agree hlift lo hi hc
  exact le_of_mul_le_mul_left ((nlr hs ha hb).trans
    (hu.kgA (dZ3 64468 88021 28892 hd))) (by norm_num : (0:ℚ) < 36)
theorem nlw:nk4:=by
 intro g w t Γ h d e m f pk _ _ hs hp hl hf ha hd hv
 obtain⟨⟨r,B,V,F,a,ch,agree,hdeg⟩,lo,hi,_⟩:=pk
 refine kfK (pair_injective g w).injOn (d3l ch agree hdeg hi hs)
  (by norm_num[d3k,bb9]) hp hl ?_ hf ha hd hv
 unfold d3k nll
 push_cast
 have hm:(0:ℚ)< m:=by exact_mod_cast hp
 have hp₀:(0:ℚ)<bb9:=by norm_num[bb9]
 field_simp
 linarith
end ahk.Geo.ahm.kRp
end
end
section
namespace ahk.Geo.ahm.kRp
def kRz(B:ℕ):Fin 3:=if B=343392 then 0 else if B=319872 then 1 else 2
def ngp(aTa:Fin 3)(r:atH)(u:Cue):Bool:=
 nlL 1097 r ||
  if u.alt then @Cue.nme (mode aTa) u r 1097 1144 else @Cue.test (mode aTa) u r 1097 1144
theorem ngq{aTa:Fin 3}{r:atH}{u:Cue}(h:ngp aTa r u=true):
  @atH.ngo (mode aTa) r 1097 1144:=by
 letI:Sea.Mode:=mode aTa
 simp only[ngp,Bool.or_eq_true] at h
 rcases h with h|h
 · exact @nlN (mode aTa) r 1097 1144 h
 split at h
 · exact @Cue.nmg (mode aTa) r u 1097 1144 (nmh nlw) (nk7 nlw) nls h
 · exact @Cue.valid (mode aTa) r u 1097 1144 (nlj nlw) (nk7 nlw) nls h
end ahk.Geo.ahm.kRp
end
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open ahk.Geo.ahm.kRp
def ngm(word start width:ℕ):ℕ:=(word >>> start)%(2^width)
def ngj(word i:ℕ):kRp.Cue:=
 let w:=ngm word (230*i) 230
 ⟨ngm w 0 31,ngm w 31 20,ngm w 51 27,ngm w 78 31,
  ngm w 109 34,ngm w 143 38,ngm w 181 32,ngm w 213 10,
  ngm w 223 6,decide (ngm w 229 1=1)⟩
def mgU(r:atH)(b:ℕ):atH:={r with bl:=b,bh:=b}
def nfF(B j:ℕ):Prop:=
 ∀{x y a b:ℕ},(bpa B j).covers x y a b →
  ∃row:atH,row.covers x y a b∧row.rate=(bpa B j).rate ∧
   @atH.ngo (mode (kRz B)) row 1097 1144
structure nga where
 base:ℕ
 count:ℕ
 offsetWidth:ℕ
 offsets:ℕ
 cues:ℕ
def nga.ngb(p:nga)(B i:ℕ):Bool:=
 let r:=bpa B (p.base+i)
 let field:=ngm p.offsets (p.offsetWidth*i) p.offsetWidth
 let c:=field/2
 if field%2=0 then ngp (kRz B) r (ngj p.cues c) else
  (List.range (r.bh+1-r.bl)).all fun k=>
   ngp (kRz B) (mgU r (r.bl+k)) (ngj p.cues (c+k))
def nga.check(p:nga)(B:ℕ):Bool:=
 (List.range p.count).all (p.ngb B)
theorem nga.sound{p:nga}{B j:ℕ}(hp:p.check B=true)
  (hl:p.base≤j)(hh:j<p.base+p.count):nfF B j:=by
 intro x y a b cov
 let i:=j-p.base
 have hi:i<p.count:=by dsimp[i];omega
 have hj:p.base+i=j:=by dsimp[i];omega
 have hc:=List.all_eq_true.mp hp i (List.mem_range.mpr hi)
 unfold nga.ngb at hc
 simp only[hj] at hc
 split at hc
 · exact⟨bpa B j,cov,rfl,@ngq _ _ _ hc⟩
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=cov
 let k:=b-(bpa B j).bl
 have hk:k<(bpa B j).bh+1-(bpa B j).bl:=by dsimp[k];omega
 have hd:=List.all_eq_true.mp hc k (List.mem_range.mpr hk)
 have he:(bpa B j).bl+k=b:=by dsimp[k];omega
 rw[he] at hd
 exact⟨mgU (bpa B j) b,⟨hx,hy,ha,ha',le_rfl,le_rfl⟩,rfl,@ngq _ _ _ hd⟩
def ngf(y:ℕ):ℕ:=if y=7 then 6 else 3
def ngd(y j:ℕ):ℕ:=
 if y=7 then
  if j=0 then 1 else if j=1 then 51 else if j=2 then 201 else
  if j=3 then 491 else if j=4 then 1201 else 2801
 else if j=0 then 1 else if j=1 then 51 else 1501
def ngc(y j:ℕ):ℕ:=
 if y=7 then
  if j=0 then 50 else if j=1 then 200 else if j=2 then 490 else
  if j=3 then 1200 else if j=4 then 2800 else 9300
 else if j=0 then 50 else if j=1 then 1500 else 11000
def ngg(B n y k j:ℕ):atH:=
 ⟨n-2*y,y,ngd y j,ngc y j,k,k,nge B n k⟩
def nfE(B n y k:ℕ):Prop:=
 ∀j<ngf y, @atH.ngo (mode (kRz B)) (ngg B n y k j) 1097 1144
structure nf9 where
 n:ℕ
 y:ℕ
 base:ℕ
 count:ℕ
 cues:ℕ
def nf9.check(p:nf9)(B:ℕ):Bool:=
 (List.range p.count).all fun i=>(List.range (ngf p.y)).all fun j=>
  ngp (kRz B) (ngg B p.n p.y (p.base+i) j)
   (ngj p.cues (i*ngf p.y+j))
theorem nf9.sound{p:nf9}{B k:ℕ}(hp:p.check B=true)
  (hl:p.base≤k)(hh:k<p.base+p.count):nfE B p.n p.y k:=by
 intro j hj
 let i:=k-p.base
 have hi:i<p.count:=by dsimp[i];omega
 have he:p.base+i=k:=by dsimp[i];omega
 have hc:=List.all_eq_true.mp (List.all_eq_true.mp hp i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
 rw[he] at hc
 exact @ngq _ _ _ hc
theorem ngh{y a:ℕ}(ha:0<a)(ha':a≤11000)
  (h₇:y=7→a≤9300):
  ∃j<ngf y,ngd y j≤a∧a≤ngc y j:=by
 by_cases h:y=7
 · subst y
   by_cases e:a≤50
   · exact⟨0,by decide,ha,e⟩
   by_cases f:a≤200
   · exact⟨1,by decide,show 51≤a by omega,f⟩
   by_cases g:a≤490
   · exact⟨2,by decide,show 201≤a by omega,g⟩
   by_cases s:a≤1200
   · exact⟨3,by decide,show 491≤a by omega,s⟩
   by_cases u:a≤2800
   · exact⟨4,by decide,show 1201≤a by omega,u⟩
   exact⟨5,by decide,show 2801≤a by omega,h₇ rfl⟩
 by_cases e:a≤50
 · exact⟨0,by simp[ngf,h],by simp[ngd,h];omega,by simpa[ngc,h] using e⟩
 by_cases f:a≤1500
 · exact⟨1,by simp[ngf,h],by simp[ngd,h];omega,by simpa[ngc,h] using f⟩
 exact⟨2,by simp[ngf,h],by simp[ngd,h];omega,by simpa[ngc,h] using ha'⟩
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{w:K}
variable{t Γ:Finset K}{B h:ℕ}{N:ℚ}
theorem ngk{j:ℕ}(agx:nfF B j)(st: @boa (mode (kRz B)) g w t h)
  (hl:1097≤h)(hh:h≤1144)(sub:Γ⊆t)(hon:On g w P Γ)
  (p:baC P F 1)(v:bay P F H)(lt:dQI P)
  (cov:(bpa B j).covers (bbh F) (bbi F) (bbf F) (bbg F))
  (hn:0≤N)(hu:N≤265)(hc:N*aae.scale≤Γ.card)
  (q₄:bbh F=4→ bbi F=1→Γ.card≤392000*(2130706433*bbg F+30100))
  (q₃:3≤bbi F→0<ngn (bbh F) (bbi F) →
   Γ.card≤ngl 1097 (bbh F) (bbi F) (bbg F)):
  N≤val (bpa B j).rate:=by
 obtain⟨r,⟨hx,hy,ha,ha',hb,hb'⟩,hh',use⟩:=agx cov
 rw[←hh']
 exact use st hl hh sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
theorem ngi(agx:∀n y k,18≤n→n≤22→1≤y→3*y≤n →
   (n=18→y=6)→0<k→k≤nfG n→nfE B n y k)
  (st: @boa (mode (kRz B)) g w t h)
  (hl:1097≤h)(hh:h≤1144)(sub:Γ⊆t)(hon:On g w P Γ)
  (p:baC P F 1)(v:bay P F H)(lt:dQI P)
  (hy:1≤bbi F)(ha0:0<bbf F)(ha1:bbf F≤11000)(hb0:0<bbg F)
  (hn:0≤N)(hu:N≤265)(hc:N*aae.scale≤Γ.card):
  nf8 B (bbh F) (bbi F) (bbf F) (bbg F) N:=by
 intro n he h₁ h₂ h₀ hk h₇
 obtain⟨j,hj,ha,ha'⟩:=ngh ha0 ha1 h₇
 have hxy:=p.xy
 have hx:bbh F=n-2*bbi F:=by omega
 have hx₀:6≤bbh F:=by omega
 have nx:¬ 0<ngn (bbh F) (bbi F):=by
  obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hx₀
  rw[he,Nat.add_comm 6]
  change ¬ 0<(0:ℕ)
  omega
 exact agx n (bbi F) (bbg F) h₁ h₂ hy (by omega) h₀ hb0 hk j hj
  st hl hh sub hon p v lt hx rfl ha ha' (le_refl _) (le_refl _) hn hu hc
  (fun hx' _=>False.elim (by omega)) (fun _ b=>False.elim (nx b))
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.fE4.Shore20
open ahk.Geo.ahm (atH baG wall)
open ahk.Geo.ahm.kRp
open ahk.Geo.ahm.Sea (c2O nl3 nlH column ink bau baq three syF)
private def triple(d:ℕ):ℕ:=Nat.mul (Nat.mul d (Nat.add d 1)) (Nat.add d 2)
private def jets(d w:ℕ):ℕ:=
 let r:=Nat.mul 2 d
 if r≤w then triple d else
  Nat.add
   (Nat.mul (Nat.mul (Nat.mul 3 (Nat.div (Nat.add w 1) 2)) (Nat.div (Nat.add w 2) 2))
    (Nat.sub (Nat.add r 1) w))
   (triple (Nat.sub (Nat.sub w d) 1))
private def weight(q:baG)(i:ℕ):ℕ:=
 let d:=Nat.sub 88022 (Nat.mul q.x i)
 let w:=Nat.sub 28893 (Nat.mul q.y i)
 Nat.mul (Nat.mul (jets d w) (Nat.sub q.A i)) (Nat.sub q.B i)
private theorem aFq(q:baG)(i:ℕ):weight q i=ink q i 0:=by
 simp only[ink,bau,Nat.mul_zero,Nat.sub_zero]
 rfl
private def aAd(q:baG)(p k shift:ℕ):ℕ:=
 Nat.rec 0 (fun i a=>Nat.add a (weight q (Nat.add (Nat.mul p i) shift))) k
private theorem sumS(k:ℕ)(f:ℕ→ℕ):bbK (k+1) f=bbK k f+f k:=rfl
private theorem series_eq(q:baG)(p k shift:ℕ):
  aAd q p k shift=bbK k (fun i=>ink q (p*i+shift) 0):=by
 unfold aAd
 simp only[aFq]
 rfl
private theorem up(q:baG)(p k:ℕ):
  bbK k (fun i=>syF q p (p*i) true)+2*(p+1)*ink q 0 0 =
   2*((p-1)+(p+1))*bbK k (fun i=>ink q (p*i) 0)+2*(p+1)*ink q (p*k) 0:=by
 induction k with
 | zero=>simp[bbK]
 | succ k ih=>
  rw[sumS,sumS k (fun i=>ink q (p*i) 0)]
  rw[add_right_comm _ _ (2*(p+1)*ink q 0 0),ih]
  simp only[syF,if_true,Nat.mul_succ p k]
  ring
private theorem down(q:baG)(p k:ℕ):
  bbK k (fun i=>syF q p (p*i) false) =
   4*p*bbK k (fun i=>ink q (p*i+(p+1)/2) 0):=by
 induction k with
 | zero=>simp[bbK]
 | succ k ih=>
  rw[sumS,sumS k (fun i=>ink q (p*i+(p+1)/2) 0),ih]
  simp[syF,Nat.mul_add]
private def flat(d:c2O)(q:baG)(p k:ℕ):=
 if d.u≤nlH then
  let u:=Nat.mul 2 (Nat.add p 1)
  let v:=Nat.add (Nat.mul 2 (Nat.sub p 1)) u
  let skJ:=Nat.mul u (weight q (Nat.mul p k))
  Nat.sub (Nat.add (Nat.mul v (aAd q p k 0)) skJ) (Nat.mul u (weight q 0))
 else
  Nat.mul (Nat.mul 4 p) (aAd q p k (Nat.div (Nat.add p 1) 2))
private theorem flat_eq(d:c2O)(q:baG)(p k:ℕ):
  flat d q p k=d.flat q p k:=by
 unfold flat c2O.flat
 split
 next h=>
  have he:=congrArg (fun a:ℕ=>a-2*(p+1)*ink q 0 0) (up q p k).symm
  simp only[Nat.add_sub_cancel,Nat.mul_add 2 (p-1) (p+1)] at he
  simp only[series_eq,aFq,decide_eq_true h,Nat.add_zero]
  exact he
 next h=>
  simp only[series_eq,decide_eq_false h]
  exact(down q p k).symm
private def aav(d:c2O)(q:baG)(p k:ℕ):=
 let f:=flat d q p k
 let c:=column q.A q.B 0
 4*d.c*wall q+nlH*f+4*d.v*c+4*1*c-d.u*f
private theorem tiny(a b t z y g u w:ℕ)(h:ℕ→ℕ)(ht:t=1)(hz:z=0):
  a+b+4*1*h 0-u=a+b+4*t*h (z*w/t)+z*y*g-u:=by
 simp only[ht,hz,zero_mul,Nat.zero_div,Nat.add_zero]
private theorem biB(d:c2O)(q:baG)(p k:ℕ)(ht:d.t=1)(hz:d.z=0):
  aav d q p k=d.units q p k:=by
 unfold aav
 rw[flat_eq]
 exact tiny (4*d.c*wall q+nlH*d.flat q p k) (4*d.v*column q.A q.B 0)
  d.t d.z d.y (d.diag q p k) (d.u*d.flat q p k) (28892-d.y*0) (column q.A q.B) ht hz
private def lift(d:ahk.Geo.ahm.c2O):c2O:=
 ⟨d.c,d.u,d.v,d.t,d.z,d.y⟩
private theorem lift_units(d:ahk.Geo.ahm.c2O)(q:baG)(p k:ℕ):
  (lift d).units q p k=d.units q p k:=by
 unfold ahk.Geo.ahm.c2O.units c2O.units
 rfl
private theorem lift_good(d:ahk.Geo.ahm.c2O)(q:baG)(p k:ℕ):
  (lift d).good q p k=d.good q p k:=rfl
private def checkPitch[ahk.Geo.ahm.Sea.Mode](d:c2O)(q:baG)(r:atH)(u:Cue):Bool:=
 d.good q u.step u.num &&
 nlF 1097 (r.al*u.A) (r.bl*u.B) (aav d q u.step u.num) (wall q)
private def c7a[ahk.Geo.ahm.Sea.Mode](r:atH)(u:Cue):Bool:=
 let q:=u.box r r.al r.bl
 if u.alt then
  let t:=u.ap7 r 1097 1144
  u.pre r 1097 1144 && t.check u.B && checkPitch (t.dcw u.B) q r u
 else u.pre r 1097 1144 && checkPitch (lift (u.dcw r 1097 1144)) q r u
private def verify(j:Fin 3)(r:atH)(u:Cue):Bool:=
 nlL 1097 r || @c7a (mode j) r u
private theorem verify_eq(j:Fin 3)(r:atH)(u:Cue):verify j r u=ngp j r u:=by
 letI:ahk.Geo.ahm.Sea.Mode:=mode j
 have he:∀q p k,aav (lift (u.dcw r 1097 1144)) q p k=(u.dcw r 1097 1144).units q p k:=
  fun q p k=>(biB _ q p k rfl rfl).trans (lift_units _ q p k)
 have ht:∀q p k,aav ((u.ap7 r 1097 1144).dcw u.B) q p k =
   ((u.ap7 r 1097 1144).dcw u.B).units q p k:=
  fun q p k=>biB _ q p k rfl rfl
 simp only[verify,ngp,c7a,checkPitch,Cue.test,Cue.nme,he,ht,lift_good,Bool.and_assoc]
def check(p:nf9)(B:ℕ):Bool:=
 (List.range p.count).all fun i=>(List.range (ngf p.y)).all fun j=>
  verify (kRz B) (ngg B p.n p.y (p.base+i) j)
   (ngj p.cues (i*ngf p.y+j))
theorem check_eq(p:nf9)(B:ℕ):
  check p B=p.check B:=by
 simp only[check,nf9.check,verify_eq]
end ahk.Certificate.a9e.a9c.aAy.fE4.Shore20
end
end
