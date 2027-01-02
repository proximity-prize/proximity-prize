import ProximityPrize.SubmissionLower.RevisedGates
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
section
namespace ahk.Geo.ahm.Sea
class Mode where
 start:ℕ
 shift:ℕ
 tip:ℕ
 low:910≤ start
 long:40000≤tip
 small:shift≤128
variable[band:Mode]
def principal(l:ℕ):=779906530890254092*l-305919205579294157266
def nli:=band.start+band.shift
def dZw:=nli*15246162770275635472368
noncomputable def density(_h a b:ℕ):ℚ:=
 ((principal nli:ℚ)-(dZw:ℚ)*(1/a+1/b))/(band.start*88021*15356474362984:ℚ)
end ahk.Geo.ahm.Sea
noncomputable section
namespace ahk.Geo.ahm.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
def boa(g:a5j)(w:K)(t:Finset K)(h:ℕ):Prop:=
 gc8 g w t (h+band.shift)∧1145≤h+band.shift∧h+band.shift≤5588 ∧
  band.start≤h∧2*(h+band.shift)≤3*h ∧
  baw.Lift.dQC g w t (h+band.shift) (band.tip+h) (3*h)
def aEK(g:a5j)(w:K)(t:Finset K)(h A B i:ℕ):System:=
 baw.avW.Mixed.aLv g w t A B 88021 28892 (band.tip+h) (3*h) (3*h) i
def nll(h d m:ℕ):ℚ:=(10002+bee (h+band.shift))*d/((129/1000)*bb9*m:ℚ)
def nk4:Prop:=
 ∀{g:a5j} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 boa g w t h→910≤h→h≤5588→Γ⊆t →
 0< m→nll h d m<1→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈afE ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (nll h d m)*d*e+(e+(d:ℚ))*m
structure Tangent where
 μ:ℚ
 α:ℚ
 β:ℚ
 L:ℚ
 c:ℚ
 t:ℚ
 e:ℚ
structure ajh(r:Tangent) (q:baG) (h:ℕ):Prop where
 a:0<q.a
 b:0<q.b
 A:0<q.A
 B:0<q.B
 first:q.a*(q.y*q.A+28892+(2*q.y-1)*14446)<bb9
 second:q.b*q.B<bb9
 nk1:0<r.L
 nkZ:(10002+bee (h+band.shift):ℚ)≤r.L*((129/1000)*bb9)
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
  6*bbi F*bbf F<bb9→(10002+bee (h+band.shift):ℚ)≤L*((129/1000)*bb9) →
  L*nk5 (bbh F) (bbi F)<1 →
  let m:ℚ:=nk5 (bbh F) (bbi F)
  let k:ℚ:=nk6 (bbi F) (bbf F) (bbg F)
  (Γ.card:ℚ)≤(cost (L*m)*m+1)*k+m
end
section
variable{g:a5j}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
section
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
end
section
theorem nlk{u:ℚ}(hp:0< m)
  (hu:(10002+bee (h+band.shift):ℚ)≤u*((129/1000)*bb9)):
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
end
end
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA baw.avW abk.Geometry MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def nk3:Prop:=
 ∀{g:a5j} {w:K} {t:Finset K} {h A B:ℕ},
 boa g w t h→910≤h→h≤5588→0<A→ A<bb9→0<B→B<bb9 →
 density h A B*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (baw.avW.Mixed.altitude 64378 88021 28892 (h+band.shift)),(Module.finrank Ω (aEK g w t h A B i):ℚ)
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
set_option backward.isDefEq.respectTransparency false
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
section
variable{M C v μ D E b l x:ℚ}
theorem syx(hM:0<M)(hx:0<x)(he:M=x+l*D):
  (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2=(8001/1000*x+4*l*D)*M:=by
 have h:1-l*D/M=x/M:=by
  field_simp
  linarith
 rw[h]
 field_simp
 linarith only[he]
theorem aQI(hd:0≤D)(hb:1≤b)(hM:0<M)(he:E≤bb9*b*v)
  (ht:μ*bb9*b*M^2≤C*D*E+(E+D)*M)(hc:0≤C):
  (μ*M-D/bb9)*M≤(C*D+M)*v:=by
 have hp:(0:ℚ)<bb9:=by unfold bb9;norm_num
 have hp':0<(bb9:ℚ)*b:=mul_pos hp (by linarith)
 have hv:C*D*E+(E+D)*M≤C*D*(bb9*b*v)+(bb9*b*v+D*b)*M:=
  add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
   (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
 apply le_of_mul_le_mul_left _ hp'
 have hq:(bb9:ℚ)*(D/bb9)=D:=by field_simp
 calc
  _=μ*bb9*b*M^2-(bb9:ℚ)*(D/bb9)*b*M:=by ring
  _≤C*D*(bb9*b*v)+(bb9*b*v+D*b)*M-D*b*M:=by
   rw[hq]
   exact sub_le_sub (ht.trans hv) le_rfl
  _=_:=by ring
theorem khi(hM:0<M)(hx:0<x)(he:M=x+l*D)
  (ht:(μ*M-D/bb9)*M≤((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v):
  (μ*(x+l*D)-D/bb9)*x^2≤((8001/1000*x+4*l*D)*D+x^2)*v:=by
 apply le_of_mul_le_mul_right _ hM
 rw[←he]
 have hh:=syx hM hx he
 linarith only[mul_le_mul_of_nonneg_right ht (sq_nonneg x),
  congrArg (fun z:ℚ=>z*D*v) hh]
end
section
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
  have hr := nlk (d:=d) hp hOld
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
end ahk.Geo.ahm.Sea
end
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
namespace ahm
variable[band:Sea.Mode]
def ngl(lo x y b:ℕ):ℕ:=
 a6I.a6H.a6L.whole x y
  (2130706433*(min b (if lo=1862 then 120 else 2000))+11010+2000000*y)
theorem nl2{b B:ℕ}(lo x y:ℕ)(hb:b≤B):
  ngl lo x y b≤ngl lo x y B:=by
 apply a6I.a6H.a6L.szw
 split<;>omega
def atH.nY6(r:atH)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:a5j} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Sea.boa g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  baC P F 1→ bay P F H→dQI P →
  bbh F=r.x→ bbi F=r.y →
  r.al≤bbf F→ bbf F≤r.ah→ r.bl≤bbg F→ bbg F≤r.bh →
  0≤N→N≤265→N*aae.scale≤Γ.card →
  (bbh F=4→ bbi F=1→ bbg F≤30 →
    Γ.card≤392000*(2130706433*bbg F+30100)) →
  (3≤bbi F→0<ngn (bbh F) (bbi F) →
    Γ.card≤ngl lo (bbh F) (bbi F) (bbg F)) →
  N≤val r.rate
def a9d.nY6(b:a9d)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).nY6 lo hi
end ahm
end ahk.Geo
noncomputable section
namespace ahk.Geo.ahm.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
section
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
def nlZ:ℕ:=1000000000000
def syB(l:ℕ):=bee l
def aka(hi:ℕ):=(10002+syB (hi+band.shift))*1000*nlZ/(129*bb9)+1
def Cue.slope(_u:Cue)(hi:ℕ):=aka hi
def nlz(lo:ℕ):=(band.tip+lo)*nlZ/(3*lo)+1
def Cue.tangent(u:Cue)(lo hi:ℕ):Tangent:=
 ⟨u.μ,rat nlZ u.α,rat nlZ u.β,rat nlZ (u.slope hi),
  rat nlZ u.c,rat nlZ u.t,rat nlZ (nlz lo)⟩
def Cue.box(u:Cue)(r:atH)(a b:ℕ):baG:=⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 decide (910≤lo∧hi≤5588∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl ∧
  0<u.A∧0<u.B∧0<u.β∧6*r.y*r.ah<bb9 ∧
  r.ah*(r.y*u.A+28892+(2*r.y-1)*14446)<bb9∧r.bh*u.B<bb9)
def Cue.cubic(u:Cue)(hi:ℕ):Bool:=
 let aGe:=u.μ*u.β-nlZ
 decide (nlZ≤u.μ*u.β ∧
  1000*(u.c*bb9*nlZ+u.β*nlZ)+8001*bb9*nlZ^2 ≤
   1000*(2*aGe*u.t*bb9+u.μ*(u.slope hi)*u.β*bb9+u.α*nlZ*bb9) ∧
  1000*(aGe*u.t^2+4*(u.slope hi)*nlZ^2)≤8001*u.α*nlZ^2+2000*u.c*u.t*nlZ ∧
  u.c*u.t^2≤4*(u.slope hi)*u.α*nlZ ∧
  89*nlZ^2≤40*aGe*(u.α+u.slope hi) ∧
  u.β≤bb9*(u.α+u.slope hi))
def Cue.ajC(u:Cue)(r:atH)(hi:ℕ):Bool:=
 let d:=nk5 r.x r.y
 let k:=nk6 r.y r.ah r.bh
 let v:=nlZ-(aka hi)*d
 decide ((aka hi)*d<nlZ ∧
  ((4*nlZ^2+5*nlZ*v)*d+v^2)*k+(d+u.μ*bb9*r.bh)*v^2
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
   rat nlZ (aka hi)*d<1 ∧
   t.μ*bb9*b+((cost (rat nlZ (aka hi)*d)*d+1)*k+d)≤Dual.val r.rate*aae.scale)
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
section
def Shelf(d w:ℕ):=
 Σ z:Fin d,Σ v:Fin (min (d-z.val) (w-2*z.val)),Fin (d-z.val-v.val)
instance (d w:ℕ):Fintype (Shelf d w):=by unfold Shelf;infer_instance
def bbN(d w:ℕ):= ∑v∈range (min d w),(d-v)
def jets(d w:ℕ):= ∑z∈range d,bbN (d-z) (w-2*z)
theorem kf3(d w:ℕ):Fintype.card (Shelf d w)=jets d w:=by
 unfold Shelf jets bbN
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑v:Fin (min (d-z) (w-2*z)),(d-z-v.val))]
 apply sum_congr rfl
 intro z _
 rw[Fin.sum_univ_eq_sum_range (fun v=>d-z-v)]
theorem d5d(d w:ℕ):
  2*bbN d w=min d w*(2*d+1-min d w):=by
 set n:=min d w
 have hh:bbN d w + ∑v∈range n,v=n*d:=by
  unfold bbN;rw[←sum_add_distrib]
  trans ∑_∈range n,d
  · exact sum_congr rfl fun v hv=>Nat.sub_add_cancel
     ((mem_range.mp hv).le.trans (min_le_left _ _))
  simp
 by_cases hn:n=0
 · simp[bbN,←show n=min d w from rfl,hn]
 have he:=sum_range_id_mul_two n
 have hx:2*d+1-min d w+(n-1)=2*d:=by omega
 change 2*bbN d w=n*(2*d+1-min d w)
 have:2*bbN d w+n*(n-1)=n*(2*d+1-min d w)+n*(n-1):=by
  rw[←mul_add,hx,←he];nlinarith
 exact Nat.add_right_cancel this
theorem d5b(d w:ℕ):
  jets (d+1) w=bbN (d+1) w+jets d (w-2):=by
 unfold jets
 rw[sum_range_succ',add_comm]
 simp only[Nat.sub_zero,Nat.mul_zero]
 congr 1
 exact sum_congr rfl fun z _=>by
  rw[show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three(d:ℕ):=d*(d+1)*(d+2)
def baq(d w:ℕ):=
 if 2*d≤w then three d
 else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem szp(n:ℕ):three n=three (n-1)+3*n*(n+1):=by
 cases n with
 | zero=>rfl
 | succ n=>rw[Nat.add_sub_cancel];unfold three;ring
def szs(d w:ℕ):=3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem syu(d w:ℕ):szs (d+1) w =
  szs d (w-2)+3*w*(2*(d+1)+1-w):=by
 unfold szs
 by_cases h:w≤1
 · interval_cases w<;>simp<;>ring
 obtain⟨u,hu⟩:∃u,(w+1)/2=u+1:=⟨(w+1)/2-1,by omega⟩
 obtain⟨v,hv⟩:∃v,(w+2)/2=v+1:=⟨(w+2)/2-1,by omega⟩
 rw[hu,hv,show(w-2+1)/2=u by omega,show(w-2+2)/2=v by omega,
  show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
 ring
theorem bbD(d w:ℕ):baq d w=6*jets d w:=by
 induction d generalizing w with
 | zero=>simp[baq,three,jets]
 | succ d ih=>
  rw[d5b,Nat.mul_add,show 6*bbN (d+1) w=3*(2*bbN (d+1) w) by ring,
   d5d,←ih]
  unfold baq
  by_cases h:2*(d+1)≤w
  · rw[ite_eq_left h,ite_eq_left (show 2*d≤w-2 by omega),min_eq_left (by omega),
     show 2*(d+1)+1-(d+1)=d+2 by omega]
    unfold three;ring
  rw[ite_eq_right h]
  by_cases hd:d=0
  · subst d;interval_cases w<;>decide
  rw[ite_eq_right (show ¬2*d≤w-2 by omega)]
  change szs (d+1) w+three _=_+(szs d (w-2)+three _)
  rw[syu]
  by_cases hw:w≤d+1
  · rw[min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
    ring
  rw[min_eq_left (by omega)]
  obtain⟨r,hr⟩:∃r,w=d+r+2:=⟨w-2-d,by omega⟩
  obtain⟨t,ht⟩:∃t,d=r+t:=⟨d-r,by omega⟩
  rw[show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,szp r,
   show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
  ring
end
section
def bau(x y A B i j:ℕ):=
 baq (88022-x*i-j) (28893-y*i-2*j)*(A-i)*(B-i)
def mass(q:baG)(i j:ℕ):ℚ:=bau q.x q.y q.A q.B i j
def kbO(q:baG)(i j:ℕ):=
 Shelf (88022-q.x*i-j) (28893-q.y*i-2*j)×Fin (q.a*(q.A-i))×Fin (q.b*(q.B-i))
instance (q:baG) (i j:ℕ):Fintype (kbO q i j):=by
 unfold kbO;infer_instance
def toShelf(q:baG)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set kbU)):kbO q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · rw[Nat.mul_sub];omega
 rw[Nat.mul_sub];omega
def ke1(q:baG)(i j:ℕ)(z:kbO q i j): ↥({e | allowed q i j e}:Set kbU):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤88021∧v+2*w+q.y*i+2*j≤28892 ∧
  a+q.a*i<q.a*q.A∧b+q.b*i<q.b*q.B
 rw[Nat.mul_sub] at ha hb
 dsimp only at hv hu
 omega
def kf2(q:baG)(i j:ℕ):
  ↥({e | allowed q i j e}:Set kbU) ≃ kbO q i j where
 toFun:=toShelf q i j
 invFun:=ke1 q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem d48(q:baG)(i j:ℕ):
  6*finrank Ω (bin q i j)=bau q.x q.y q.A q.B i j*q.a*q.b:=by
 let:=Fintype.ofEquiv _ (kf2 q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (kf2 q i j)]
 unfold kbO
 rw[Fintype.card_prod,kf3,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bau,bbD]
 ring
theorem bcu(q:baG)(i j:ℕ):
  6*(finrank Ω (bin q i j):ℚ)=mass q i j*q.a*q.b:=by
 unfold mass
 exact_mod_cast d48 q i j
end
section
variable{k l:ℕ}
def first(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m (i+1) j
def second(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m i (j+1)
def bbm(m:ℕ→ℕ→ℚ)(i j:ℕ):=first m i j-first m i (j+1)
structure aAv(m:ℕ→ℕ→ℚ):Prop where
 nonneg:∀i j,0≤ m i j
 anti:∀{i j k l},i≤k→j≤l→m k l≤ m i j
 horizontal:∀{i j k l},i≤k→j≤l→first m k l≤first m i j
 vertical:∀{i j k l},i≤k→j≤l→second m k l≤ second m i j
theorem bco(q:baG)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine bbc.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=bbc.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
theorem syt:
  MvPolynomial.X 2*Q∈bin q i j↔Q∈bin q i (j+1):=by
 rw[bbc,bbc,support_X_mul,forall_mem_map]
 apply forall_congr'
 intro e
 apply forall_congr'
 intro _
 change allowed q i j (Finsupp.single 2 1+e)↔_
 simp[allowed]
 omega
theorem bcz{U V U' V':System} [Module.Finite Ω U][Module.Finite Ω V]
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
 rw[he,bcx hf,bcx hf] at hh
 exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem syR{s t:ℕ}(ha:0<q.a)(hb:0<q.b)
  (hr:finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
   finrank Ω (bin q s t)+finrank Ω (bin q A B)):
  mass q i j+mass q k l≤ mass q s t+mass q A B:=by
 apply le_of_mul_le_mul_right _ (show 0<(q.b:ℚ) by exact_mod_cast hb)
 apply le_of_mul_le_mul_right _ (show 0<(q.a:ℚ) by exact_mod_cast ha)
 rw[mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
 simp only[add_mul,←bcu,←mul_add]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem nlS(p:baC P F d)(ha:0<bbf F)(hb:0<bbg F):
  aAv (mass (dRf F A B)):=by
 let q:=dRf F A B
 have sub_le_sub_iff_add_le_add (a b c d:ℚ):a-b≤c-d↔a+d≤c+b:=by
  constructor<;>intro<;>linarith
 refine⟨fun _ _=>Nat.cast_nonneg _,?_,?_,?_⟩
 · intro i j k l hi hj
   exact le_of_add_le_add_right (syR (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
    (Nat.add_le_add_right (Submodule.finrank_mono (bco q hi hj)) _))
 · intro i j k l hi hj
   rw[first,first,sub_le_sub_iff_add_le_add]
   exact syR ha hb (bcz p.prime.ne_zero (bco q hi hj)
    (fun _=>d8c p) (fun _=>d8c p))
 · intro i j k l hi hj
   rw[second,second,sub_le_sub_iff_add_le_add]
   exact syR ha hb (bcz (X_ne_zero 2) (bco q hi hj)
    (fun _=>syt) (fun _=>syt))
end
section
abbrev ahI:=ℕ→ℕ→ℚ
variable{m W:ahI}{k t:ℕ}
theorem bba(q:baG)(h:q.x*i+j≥88022∨q.y*i+2*j≥28893 ∨
  q.A≤ i∨q.B≤ i):mass q i j=0:=by
 unfold mass bau
 rcases h with h|h|h|h
 · rw[show 88022-q.x*i-j=0 by omega];simp[baq,three]
 · rw[show 28893-q.y*i-2*j=0 by omega]
   generalize 88022-q.x*i-j=l
   cases l<;>simp[baq,three]
 · simp[Nat.sub_eq_zero_of_le h]
 simp[Nat.sub_eq_zero_of_le h]
theorem syO(q:baG)(i:ℕ)(hj:14447≤j):first (mass q) i j=0:=by
 have hf (l:ℕ):mass q l j=0:=bba _ (Or.inr (Or.inl (by omega)))
 rw[first,hf,hf,sub_zero]
theorem aAv.syw(h:aAv m)(i j:ℕ):0≤bbm m i j:=
 sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem bav(f:ℕ→ℚ)(k t:ℕ):
  ∑j∈range t,(f (k+j)-f (k+j+1))=f k-f (k+t):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def aKV(m W:ahI)(n i:ℕ):=
 ∑j∈range 14447,if (n+1:ℚ)≤W i j then bbm m i j else 0
theorem syY(hg:aAv (mass q))(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first (mass q) i k≤aKV (mass q) W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then bbm (mass q) i j else 0:=
  ite_nonneg (hg.syw ..) le_rfl
 by_cases hl:14447≤k
 · rw[syO q i hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold aKV
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),bbm (mass q) i (k+j)
 · unfold bbm
   rw[bav,←he,syO q i le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem bcy{t:ℕ}{c w:ℚ}(hc:0≤c)(hw:0≤w):
  (∑n∈range t,if (n+1:ℚ)≤w then c else 0)≤w*c:=by
 by_cases h:(t:ℚ)≤w
 · exact(sum_le_sum (s:=range t) (g:=fun _=>c)
    (fun _ _=>by split<;>first | exact le_rfl | exact hc)).trans (by
     rw[sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
 cases t with
 | zero=>simp;exact mul_nonneg hw hc
 | succ t=>
  rw[sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ)≤w by simpa using h),add_zero]
  exact bcy hc hw
def mean(m W:ahI)(k:ℕ):= ∑i∈range k, ∑j∈range 14447,W i j*bbm m i j
theorem nyg(hg:aAv m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,aKV m W n i)≤ mean m W k:=by
 unfold aKV mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>bcy (hg.syw ..) (hw _ (mem_range.mp hi) _)
end
end
section
open Finset
open scoped Classical
section
variable{m W V:ahI}{k l n i j a b:ℕ}
section
structure bbp(m:ahI) (n:ℕ):Prop extends aAv m where
 right:∀i j,n≤ i→m i j=0
 top:∀i j,14447≤j→m i j=0
def flag(a b:ℕ):ahI:=fun i j=>if a≤ i∧b≤j then 1 else 0
theorem szk(f:ℕ→ℚ)(a n:ℕ)(ht:∀i,n≤ i→f i=0):
  ∑i∈range n,(if a≤ i then f i-f (i+1) else 0)=f a:=by
 by_cases h:a≤n
 · rw[←Nat.add_sub_of_le h,sum_range_add]
   have hl: ∑i∈range a,(if a≤ i then f i-f (i+1) else 0)=0:=by
    exact sum_eq_zero fun i hi=>ite_eq_right (mem_range.mp hi).not_ge
   rw[hl,zero_add,←sub_zero (f a)]
   trans ∑i∈range (n-a),(f (a+i)-f (a+i+1))
   · exact sum_congr rfl fun i _=>ite_eq_left (Nat.le_add_right ..)
   rw[bav,Nat.add_sub_of_le h,ht n le_rfl]
 rw[ht _ (le_of_not_ge h)]
 exact sum_eq_zero fun i hi=>ite_eq_right (fun hx=>h (hx.trans (mem_range.mp hi).le))
theorem bbp.bby(p:bbp m n)(a b:ℕ):mean m (flag a b) n=m a b:=by
 unfold mean
 rw[←szk (fun i=>m i b) a n (fun i=>p.right i b)]
 apply sum_congr rfl
 intro i _
 by_cases h:a≤ i
 · rw[ite_eq_left h]
   change _=first m i b
   rw[←szk (first m i) b 14447 (fun j hj=>by rw[first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
   apply sum_congr rfl
   intro j _
   simp[flag,h,bbm,ite_mul]
 simp[flag,h]
theorem aAv.syS(p:aAv m)(h:∀i<n, ∀j<14447,W i j≤V i j):
  mean m W n≤ mean m V n:=by
 exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right
  (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.syw i j)
theorem bbF(m W V:ahI)(n:ℕ):
  mean m (fun i j=>W i j+V i j) n=mean m W n+mean m V n:=by
 simp only[mean,add_mul,sum_add_distrib]
theorem bbH(m W:ahI)(c:ℚ)(n:ℕ):
  mean m (fun i j=>c*W i j) n=c*mean m W n:=by
 simp only[mean,mul_assoc,Finset.mul_sum]
theorem syT(m:ahI)(f:ℕ→ahI)(k n:ℕ):
  mean m (fun i j=> ∑a∈range k,f a i j) n= ∑a∈range k,mean m (f a) n:=by
 induction k with
 | zero=>simp[mean]
 | succ k ih=>
  simp only[sum_range_succ]
  rw[bbF,ih]
def aAd(n:ℕ)(f:ℕ→ℚ):= ∑i∈range n,f (i+1)
theorem aid(i n:ℕ)(hi:i≤n):
  ∑j∈range n,(if j+1≤ i then (1:ℚ) else 0)=i:=by
 rw[←Nat.add_sub_of_le hi,sum_range_add]
 have h: ∑j∈range i,(if j+1≤ i then (1:ℚ) else 0)= ∑_∈range i,(1:ℚ):=
  sum_congr rfl fun j hj=>ite_eq_left (mem_range.mp hj)
 rw[h,sum_const,card_range,nsmul_eq_mul,mul_one]
 apply add_eq_left.mpr
 exact sum_eq_zero fun j _=>ite_eq_right (by omega)
end
section
def bbT(n:ℕ):=n*(n-1)*(2*n-1)
def column(A B j:ℕ):=A*B*73576*bbT (14447-j)
theorem szc(n:ℕ): ∑i∈range n,6*(n-(i+1))^2=bbT n:=by
 induction n with
 | zero=>simp[bbT]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  cases n with
  | zero=>rfl
  | succ n=>
   unfold bbT
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
    show 2*(n+1)-1=2*n+1 by omega]
   ring
theorem syL(j:ℕ):
  baq (88022-j) (28893-2*j)=6*(14447-j)^2*73576:=by
 by_cases h:j≤14446
 · rw[baq,ite_eq_right (by omega),show(28893-2*j+1)/2=14447-j by omega,
    show(28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
    show 28893-2*j-(88022-j)-1=0 by omega]
   unfold three;ring
 rw[show 28893-2*j=0 by omega,show 14447-j=0 by omega]
 cases 88022-j<;>simp[baq,three]
theorem syD(q:baG):
  mass q 0 0=6*(q.A:ℚ)*q.B*15356474362984:=by
 unfold mass bau
 simp only[Nat.mul_zero,Nat.sub_zero]
 rw[show baq 88022 28893=6*15356474362984 by decide]
 push_cast
 ring
theorem syC(q:baG)(k:ℕ):
  aAd (14447-k) (fun j=>mass q 0 (k+j))=column q.A q.B k:=by
 unfold aAd column
 rw[←szc,Finset.mul_sum,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 unfold mass bau
 simp only[Nat.mul_zero,Nat.sub_zero,syL]
 simp only[←Nat.sub_sub]
 push_cast
 ring
theorem bbx(q:baG):aAd 14447 (mass q 0)=column q.A q.B 0:=by
 simpa only[Nat.sub_zero,Nat.zero_add] using syC q 0
end
section
structure syp where
 c:ℚ
 u:ℚ
 v:ℚ
 t:ℚ
 z:ℚ
 y:ℕ
def syp.tail(r:syp)(i j:ℕ):=
 max (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))
def syp.value(r:syp)(i j:ℕ):=r.c+r.u*i+r.v*j+r.tail i j
structure Stable(r:syp) (n:ℕ):Prop where
 c:0≤r.c
 d0U:0≤r.c+r.u*n
 v:0≤r.v
 t:0≤r.t
 z:0≤r.z
def syr(r:syp)(L:ℕ→ℕ)(n:ℕ):Prop:=
 ∀i≤n,L i=0∨r.t*(L i)≤r.z*(28892-r.y*(i:ℚ))
variable{r:syp}{L:ℕ→ℕ}
theorem Stable.mono(p:Stable r n)(i:ℕ):Monotone (r.value i):=by
 intro a b h
 have hh:(a:ℚ)≤b:=by exact_mod_cast h
 exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
  (max_le_max le_rfl (szf (mul_le_mul_of_nonneg_left hh p.t)))
 where szf {a b c:ℚ} (h:a≤b):a-c≤b-c:=by linarith
theorem Stable.nonneg(p:Stable r n)(hi:i≤n)(j:ℕ):0≤r.value i j:=by
 refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
 rcases le_total 0 r.u with h|h
 · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
 exact p.d0U.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.aNK(p:Stable r n)(h:syr r L n)(hj:j≤14447):
  r.tail 0 j≤r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j):=by
 have he: ∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j=((j-L 0:ℕ):ℚ):=by
  rw[←aid (j-L 0) (14447-L 0) (by omega)]
  apply sum_congr rfl
  intro b _
  have hb:L 0+(b+1)≤j↔b+1≤j-L 0:=by omega
  simp[flag,hb]
 rw[he,syp.tail,Nat.cast_zero,mul_zero,sub_zero]
 apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
 have he':r.t*L 0≤r.z*28892:=by
  rcases h 0 (Nat.zero_le _) with hl|hl
  · rw[hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
  simpa using hl
 have hj':(j:ℚ)≤L 0+((j-L 0:ℕ):ℚ):=by exact_mod_cast (show j≤L 0+(j-L 0) by omega)
 linarith only[he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance(p:Stable r n)(h:syr r L n)
  (hi:i+1≤n)(j:ℕ):
  r.tail (i+1) j≤r.tail i j+r.z*r.y*flag (i+1) (L (i+1)) (i+1) j:=by
 have hz:=mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
 unfold syp.tail flag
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
theorem Stable.tails(p:Stable r n)(h:syr r L n)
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
section
variable{r:syp}{L:ℕ→ℕ}
def counter(r:syp)(n:ℕ)(L:ℕ→ℕ):ahI:=fun i j=>
 r.c*flag 0 0 i j +
 r.u*(∑a∈range n,flag (a+1) 0 i j) +
 r.v*(∑b∈range 14447,flag 0 (b+1) i j) +
 (r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j) +
  r.z*r.y*(∑a∈range n,flag (a+1) (L (a+1)) i j))
def d4M(r:syp)(m:ahI)(n:ℕ)(L:ℕ→ℕ):=
 r.c*m 0 0 +
 r.u*aAd n (fun i=>m i 0) +
 r.v*aAd 14447 (m 0) +
 (r.t*aAd (14447-L 0) (fun j=>m 0 (L 0+j)) +
  r.z*r.y*aAd n (fun i=>m i (L i)))
private theorem szo(i j m:ℕ)(hj:j≤ m):
  ∑b∈range m,flag 0 (b+1) i j=j:=by
 simpa only[flag,Nat.zero_le,true_and] using aid j m hj
theorem Stable.szq(p:Stable r n)(h:syr r L n)
  (hi:i≤n)(hj:j≤14447):r.value i j≤counter r n L i j:=by
 have he: ∑a∈range n,flag (a+1) 0 i j=i:=by
  simpa[flag] using aid _ _ hi
 have hf: ∑b∈range 14447,flag 0 (b+1) i j=j:=by
  exact szo i j _ hj
 unfold counter syp.value
 rw[he,hf,show flag 0 0 i j=1 by simp[flag],mul_one]
 refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.aNK h hj)
  (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
 exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _=>by simp[flag];split<;>norm_num
theorem bbz(p:bbp m n)(a b:ℕ→ℕ)(k:ℕ):
  mean m (fun i j=> ∑t∈range k,flag (a t) (b t) i j) n =
  ∑t∈range k,m (a t) (b t):=by
 rw[syT m (fun t=>flag (a t) (b t))]
 exact sum_congr rfl (fun t _=>p.bby ..)
theorem Stable.szr(p:Stable r n)(h:syr r L n)
  (g:bbp m n):mean m r.value n≤d4M r m n L:=by
 refine(g.syS (fun i hi j hj=>p.szq h hi.le hj.le)).trans_eq ?_
 unfold counter d4M aAd
 simp only[bbF,bbH,bbz g,g.bby]
end
end
section
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
def nlH:=2*nlZ^2
structure c2O where
 c:ℕ
 u:ℕ
 v:ℕ
 t:ℕ
 z:ℕ
 y:ℕ
def Cue.dcw(u:Cue)(r:atH)(lo hi:ℕ):c2O:=
 let x:=r.x
 let y:=r.y
 let e:=nlz lo
 let d:=2*x*y-y^2
 let α:=u.slope hi+u.α
 let z:=e*(α*(d-x)+u.β*(2*y-1))
 let c:=2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
 let b:=2*e*(α*d+2*u.β*y)
 let v₀:=nlH-2*e*(α*(2*x-y)+2*u.β)
 let v:=max v₀ (2*z)
 ⟨c,b,v,1,0,y⟩
def c2O.afq(d:c2O):syp:=
 ⟨d.c,(nlH:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def c2O.stop(d:c2O)(i:ℕ):=d.z*(28892-d.y*i)/d.t
def c2O.good(d:c2O)(q:baG)(p k:ℕ):Bool:=
 let n:=p*k
 decide (0<d.t∧3≤p∧p%2=1∧d.u*n≤d.c+nlH*n ∧
  (88022≤q.x*n∨28893≤q.y*n∨q.A≤n∨q.B≤n))
def ink(q:baG):ℕ→ℕ→ℕ:=bau q.x q.y q.A q.B
def syF(q:baG)(p l:ℕ)(up:Bool):ℕ:=
 if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
 else 4*p*ink q (l+(p+1)/2) 0
def syy(q:baG)(p l a b:ℕ):ℕ:=
 (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def c2O.flat(d:c2O)(q:baG)(p k:ℕ):=
 bbK k fun i=>syF q p (p*i) (decide (d.u≤nlH))
def c2O.diag(d:c2O)(q:baG)(p k:ℕ):=
 bbK k fun i=>
  let l:=p*i
  let j:=d.stop (l+p)
  syy q p l (if j=0 then 0 else d.stop l-1) (j-1)
def wall(q:baG):=6*q.A*q.B*15356474362984
def c2O.units(d:c2O)(q:baG)(p k:ℕ):=
 4*d.c*wall q+nlH*d.flat q p k +
 4*d.v*column q.A q.B 0+4*d.t*column q.A q.B (d.stop 0) +
 d.z*d.y*d.diag q p k-d.u*d.flat q p k
def nlF(lo A B cap wall:ℕ):Bool:=
 let w:=4*nlH*wall
 decide (3*cap*A*B*band.start*15356474362984+w*(A+B)*dZw <
  w*A*B*principal nli)
def Cue.test(u:Cue)(r:atH)(lo hi:ℕ):Bool:=
 let q:=u.box r r.al r.bl
 let d:=u.dcw r lo hi
 u.pre r lo hi && d.good q u.step u.num &&
  nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def nlL(lo:ℕ)(r:atH):Bool:=
 decide (265*Dual.unit≤r.rate) ||
 decide (r.x=4∧r.y=1∧r.bh≤30 ∧
  392000*(2130706433*r.bh+30100)≤r.rate*10000000) ||
 decide (3≤r.y∧0<ngn r.x r.y ∧
  ngl lo r.x r.y r.bh≤r.rate*10000000)
def nlD(v:a9d)(w:ℕ→ Cue)(lo hi i:ℕ):Bool:=
 let r:=v.row i
 nlL lo r || (w i).test r lo hi
end
section
variable{m W V:ahI}{k l n i j a b:ℕ}
variable{f:ℕ→ℚ}{l p:ℕ}
section
def syo(f:ℕ→ℚ):=Antitone (fun i=>f i-f (i+1))
theorem syo.lower(h:syo f)(i j:ℕ):
  f i+((i:ℚ)-j)*(f i-f (i+1))≤f j:=by
 rcases le_total i j with h₁|h₁
 · have hh: ∑s∈range (j-i),(f (i+s)-f (i+s+1)) ≤
     ∑_∈range (j-i),(f i-f (i+1)):=
    sum_le_sum fun s _=>h (Nat.le_add_right ..)
   rw[bav,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
   linarith only[hh]
 have hh: ∑_∈range (i-j),(f i-f (i+1)) ≤
   ∑s∈range (i-j),(f (j+s)-f (j+s+1)):=
  sum_le_sum fun s hs=>h (show j+s≤ i from by have:=mem_range.mp hs;omega)
 rw[bav,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
 linarith only[hh]
theorem syo.bGl(h:syo f)(ha:Antitone f)(hk:k≤p)
  (hh:((p:ℚ)-k)*i+(k:ℚ)*j≤(p:ℚ)*l):
  (p:ℚ)*f l≤((p:ℚ)-k)*f i+(k:ℚ)*f j:=by
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (h.lower l i) ht
 have h₂:=mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
 linarith only[h₁,h₂,h₃]
theorem aAv.szx(g:aAv m)(j:ℕ):syo (fun i=>m i j):=
 fun _ _ hi=>g.horizontal hi le_rfl
theorem aAv.szy(g:aAv m)(i:ℕ):syo (m i):=
 fun _ _ hj=>g.vertical le_rfl hj
theorem aAv.cross(g:aAv m)(l p:ℕ)(h:b≤a):
  0≤ m l b+m (l+p) a-m l a-m (l+p) b:=by
 have hh: ∑k∈range p,(m (l+k) a-m (l+k+1) a) ≤
   ∑k∈range p,(m (l+k) b-m (l+k+1) b):=
  sum_le_sum fun _ _=>g.horizontal le_rfl h
 rw[bav (fun i=>m i a),bav (fun i=>m i b)] at hh
 linarith only[hh]
theorem aAv.skX(g:aAv m)(l:ℕ)(hk:k≤p)(j:ℕ):
  (p:ℚ)*m (l+k) j≤((p:ℚ)-k)*m l j+(k:ℚ)*m (l+p) j:=by
 apply(g.szx j).bGl (fun i k hi=>g.anti hi le_rfl) hk
 push_cast;exact le_of_eq (by ring)
theorem aAv.diagonal(g:aAv m)(hp:0<p)(hk:k≤p)
  (l:ℕ)(hab:b≤a)(hj:((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*j):
  4*(p:ℚ)*m (l+k) j≤4*((p:ℚ)-k)*m l a+4*(k:ℚ)*m (l+p) b +
   p*(m l b+m (l+p) a-m l a-m (l+p) b):=by
 have h₁:=g.skX l hk j
 have h₂ (i:ℕ):=(g.szy i).bGl (fun a b ha=>g.anti le_rfl ha) hk hj
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have he:=mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
 apply le_of_mul_le_mul_left _ (show 0<(p:ℚ) by exact_mod_cast hp)
 linarith only[he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
  mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end
section
theorem szj(p:ℕ):2*(∑i∈range p,((i+1:ℕ):ℚ))=(p:ℚ)*(p+1):=by
 induction p with
 | zero=>simp
 | succ p ih=>
  rw[sum_range_succ]
  push_cast at ih ⊢
  linarith only[ih]
def segment(f:ℕ→ℚ)(l p:ℕ):= ∑i∈range p,f (l+(i+1))
theorem slM(hp:0<p){a b c:ℚ}
  (hs:∀k,1≤k→k≤p→4*(p:ℚ)*f (l+k) ≤
    4*((p:ℚ)-k)*a+4*(k:ℚ)*b+p*c):
  4*segment f l p≤2*(((p:ℚ)-1)*a+(p+1)*b)+p*c:=by
 have h:=sum_le_sum (s:=range p) fun i hi=>hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
 simp only[←Finset.mul_sum,sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,
  sum_const,card_range,nsmul_eq_mul] at h
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<p by exact_mod_cast hp)
 unfold segment
 linarith only[h,congrArg (· * a) (szj p),congrArg (· * b) (szj p)]
theorem bbB(g:aAv m)(hp:0<p)(l:ℕ):
  4*segment (fun i=>m i 0) l p ≤
   2*(((p:ℚ)-1)*m l 0+(p+1)*m (l+p) 0):=by
 refine(slM (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
 intro k _ hk
 linarith only[g.skX l hk 0]
theorem syQ(h:syo f)(hp:p%2=1)(l:ℕ):
  4*p*f (l+(p+1)/2)≤4*segment f l p:=by
 let c:=l+(p+1)/2
 have hs:=sum_le_sum (s:=range p) fun i _=>h.lower c (l+(i+1))
 simp only[sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
 have ht:(∑i∈range p,((l+(i+1):ℕ):ℚ))=(p:ℚ)*c:=by
  have he:2*c=2*l+(p+1):=by unfold c;omega
  have he':2*(c:ℚ)=2*l+(p+1):=by exact_mod_cast he
  simp only[Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only[szj p,congrArg (· * (p:ℚ)) he']
 rw[ht,sub_self,zero_mul,add_zero] at hs
 change 4*(p:ℚ)*f c≤_
 unfold segment
 linarith only[hs]
theorem syA(g:aAv m)(hp:0<p)(hab:b≤a){L:ℕ→ℕ}
  (hj:∀k,1≤k→k≤p→((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*L (l+k)):
  4*segment (fun i=>m i (L i)) l p ≤
   ((p:ℚ)-2)*m l a+(p+2)*m (l+p) b+p*(m l b+m (l+p) a):=by
 refine(slM (a:=m l a) (b:=m (l+p) b)
  (c:=m l b+m (l+p) a-m l a-m (l+p) b) hp ?_).trans_eq (by ring)
 intro k hk hk'
 exact g.diagonal hp hk' l hab (hj k hk hk')
theorem bbM(f:ℕ→ℚ)(p n:ℕ):
  ∑j∈range n,segment f (p*j) p=aAd (p*n) f:=by
 induction n with
 | zero=>simp[aAd]
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,aAd,aAd,sum_range_add]
  simp only[segment,Nat.add_assoc]
end
end
section
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:c2O}{q:baG}{l p k n:ℕ}
section
theorem c2O.aAn(h:d.good q p n=true):Stable d.afq (p*n):=by
 obtain⟨_,_,_,he,_⟩:=of_decide_eq_true h
 refine⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
 have h':=Nat.cast_le (α:=ℚ) |>.mpr he
 simp only[afq,Nat.cast_mul,Nat.cast_add] at h' ⊢
 linarith only[h']
theorem c2O.szd(d:c2O):Antitone d.stop:=by
 intro i j h
 exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
  (Nat.mul_le_mul_left d.y h) _))
theorem c2O.sze(h:d.stop i≠0):d.y*i≤28892:=by
 by_contra! hh
 exact h (by simp[stop,Nat.sub_eq_zero_of_le hh.le])
theorem c2O.syP(hi:d.y*i≤28892):
  (d.t:ℚ)*d.stop i≤d.z*(28892-d.y*(i:ℚ)):=by
 have h:d.t*d.stop i≤d.z*(28892-d.y*i):=Nat.mul_div_le _ _
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
 exact hh
theorem c2O.fP6(d:c2O)(n:ℕ):syr d.afq d.stop n:=by
 intro i _
 by_cases h:d.stop i=0
 · exact .inl h
 exact .inr (syP (sze h))
theorem c2O.sy1(ht:0<d.t)(hi:d.y*i≤28892):
  d.z*(28892-d.y*(i:ℚ))≤(d.t:ℚ)*(d.stop i+1):=by
 have h:d.z*(28892-d.y*i)<(d.stop i+1)*d.t:=
  (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h.le
 rw[Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
  Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
 exact hh
theorem c2O.bGl(ht:0<d.t)(l:ℕ)(hk:k≤p):
  ((p:ℚ)-k)*((if d.stop (l+p)=0 then 0 else d.stop l-1:ℕ):ℚ) +
  (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ)≤(p:ℚ)*d.stop (l+k):=by
 by_cases h:d.stop (l+p)=0
 · simp[h];positivity
 have hp:=sze h
 have hl:=(Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
 have hs:=(Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
 have ha:1≤d.stop (l+p):=Nat.pos_of_ne_zero h
 have hb:=ha.trans (d.szd (Nat.le_add_right l p))
 rw[ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
 have he:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (syP hl) he
 have h₂:=mul_le_mul_of_nonneg_left (syP hp) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_left (sy1 ht hs) (Nat.cast_nonneg (α:=ℚ) p)
 apply le_of_mul_le_mul_left _ (show 0<(d.t:ℚ) by exact_mod_cast ht)
 rw[Nat.cast_add l p] at h₂
 rw[Nat.cast_add l k] at h₃
 linarith only[h₁,h₂,h₃]
end
section
theorem c2O.nlX(h:d.good q p n=true)(g:aAv (mass q)):
  bbp (mass q) (p*n):=by
 obtain⟨_,_,_,_,hz⟩:=of_decide_eq_true h
 refine⟨g,?_,fun i j hj=>bba _ (Or.inr (Or.inl (by omega)))⟩
 intro i j hi
 have he:mass q (p*n) 0=0:=bba _ (by simpa using hz)
 exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem c2O.bbB(h:d.good q p n=true)(g:aAv (mass q))(l:ℕ):
  d.afq.u*(4*segment (fun i=>mass q i 0) l p) ≤
   d.afq.u*syF q p l (decide (d.u≤nlH)):=by
 obtain⟨_,hp,hp',_,_⟩:=of_decide_eq_true h
 by_cases hd:d.u≤nlH
 · have hs:0≤d.afq.u:=sub_nonneg.mpr (by exact_mod_cast hd)
   apply mul_le_mul_of_nonneg_left _ hs
   have hh:=Sea.bbB g (by omega:0<p) l
   simp only[syF,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (show 1≤p by omega),Nat.cast_one,Nat.cast_ofNat]
   exact hh
 have hs:d.afq.u≤0:=sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
 apply mul_le_mul_of_nonpos_left _ hs
 have hh:=syQ (g.szx 0) hp' l
 simp only[syF,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
 exact hh
theorem c2O.stV(h:d.good q p n=true)(g:aAv (mass q)):
  d.afq.u*(4*aAd (p*n) (fun i=>mass q i 0))≤d.afq.u*d.flat q p n:=by
 have hh:=sum_le_sum (s:=range n) fun i _=>bbB h g (p*i)
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,bbM] at hh
 rw[flat,bbL,Nat.cast_sum]
 exact hh
theorem c2O.syz(h:d.good q p n=true)(g:aAv (mass q))(l:ℕ):
  4*segment (fun i=>mass q i (d.stop i)) l p ≤
   syy q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1):=by
 obtain⟨ht,hp,_,_,_⟩:=of_decide_eq_true h
 have hl:d.stop (l+p)-1≤ if d.stop (l+p)=0 then 0 else d.stop l-1:=by
  have he:=d.szd (Nat.le_add_right l p)
  split<;>omega
 have hh:=syA (L:=d.stop) (l:=l) g (by omega:0<p) hl
  (fun k _ hk=>bGl ht l hk)
 rw[syy]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2≤p by omega),Nat.cast_ofNat]
 exact hh
theorem c2O.diag_sum(h:d.good q p n=true)(g:aAv (mass q)):
  4*aAd (p*n) (fun i=>mass q i (d.stop i))≤d.diag q p n:=by
 rw[diag,bbL,Nat.cast_sum,←bbM,Finset.mul_sum]
 exact sum_le_sum fun i _=>syz h g (p*i)
end
section
theorem nlU(a b:ℕ):(a:ℚ)-b≤((a-b:ℕ):ℚ):=by
 rcases le_total a b with h|h
 · exact(sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
 rw[Nat.cast_sub h]
theorem c2O.nlT(h:d.good q p n=true)(g:aAv (mass q)):
  4*mean (mass q) d.afq.value (p*n)≤d.units q p n:=by
 have hm:=(aAn h).szr (d.fP6 _) (nlX h g)
 have hi:=stV h g
 have hj:=mul_le_mul_of_nonneg_left (diag_sum h g)
  (show(0:ℚ)≤d.z*(d.y:ℚ) by positivity)
 unfold units
 apply le_trans _ (nlU _ _)
 refine(mul_le_mul_of_nonneg_left hm (by norm_num:(0:ℚ)≤4)).trans ?_
 rw[d4M,syD,bbx,syC]
 unfold wall
 simp only[afq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
 linarith only[hi,hj]
end
section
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
  (nlH:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ =
   u.origin r lo hi+((nlH:ℚ)-u.azV r lo hi)*i +
   ((nlH:ℚ)-u.vert r lo hi)*j+2*u.aau r lo hi*((τ:ℚ)-j):=by
 have h₀:=nlx hy hxy
 have h₁:r.y^2≤2*r.x*r.y:=by omega
 have h₂:r.x≤2*r.x*r.y-r.y^2:=by omega
 have h₃:r.y≤2*r.x:=by omega
 have h₄:1≤2*r.y:=by omega
 unfold origin azV vert aau nlH
 simp only[tangent,aDf,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
 have hs:(nlZ:ℚ)≠0:=by norm_num[nlZ]
 field_simp
 ring
end
section
theorem nlW(a b c z y i j τ:ℕ)(hj:j≤τ):
  let v:=max (nlH-c) (2*z)
  let d:c2O:=⟨a,b,v,1,0,y⟩
  (a:ℚ)+((nlH:ℚ)-b)*i+((nlH:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
    ≤ d.afq.value i τ:=by
 intro v d
 have ha:(nlH:ℚ)-c≤v:=
  (nlU _ _).trans (by exact_mod_cast (le_max_left (nlH-c) (2*z)))
 have hb:2*(z:ℚ)≤v:=by exact_mod_cast (le_max_right (nlH-c) (2*z))
 have hc:(j:ℚ)≤τ:=by exact_mod_cast hj
 have htail:0≤d.afq.tail i τ:=le_max_left ..
 have hv:((nlH:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j)≤v*(τ:ℚ):=by
  linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
   mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
 change _≤(a:ℚ)+((nlH:ℚ)-b)*i+(v:ℚ)*τ+d.afq.tail i τ
 linarith only[hv,htail]
theorem Cue.arh(u:Cue)(lo hi a b i j τ:ℕ)(hj:j≤τ)(hy:0<r.y)(hxy:r.y≤r.x):
  (nlH:ℚ)*aDf (u.tangent lo hi) (u.box r a b) i j τ ≤
   (u.dcw r lo hi).afq.value i τ:=by
 rw[u.line lo hi a b i j τ hy hxy]
 exact nlW (u.origin r lo hi) (u.azV r lo hi) (u.vert r lo hi)
  (u.aau r lo hi) r.y i j τ hj
end
section
theorem nlJ{A B c w:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hc:nlF lo A B c w=true):
  3*(c:ℚ)<4*nlH*88021*(w:ℚ)*density lo A B:=by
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
theorem nlI:0<(nlH:ℚ):=by norm_num[nlH,nlZ]
theorem c2O.aBj{a b:ℕ}
  (he:d.good q p n=true)(hg:aAv (mass q))
  (hl:0<lo)(ha:0<a)(hb:0<b)
  (hc:nlF lo a b (d.units q p n) (wall q)=true)
  (htt:lo≤h)(ha':a≤q.a*q.A)(hb':b≤q.b*q.B):
  mean (mass q) (fun i j=>(3*h:ℚ)/nlH*d.afq.value i j) (p*n) <
   density h (q.a*q.A) (q.b*q.B)*h*88021*wall q:=by
 have hh:=nlJ hl ha hb hc
 have hm:=d.nlT he hg
 have ht:=nlK hl ha hb htt ha' hb'
 have hw:=mul_le_mul_of_nonneg_left ht
  (show 0≤(4:ℚ)*nlH*88021*wall q by positivity)
 have hf:3*mean (mass q) d.afq.value (p*n) <
   (nlH:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B):=by
  linarith only[hh,hm,hw]
 rw[bbH,div_mul_eq_mul_div]
 apply(div_lt_iff₀ nlI).mpr
 linarith only[mul_lt_mul_of_pos_left hf (show 0<(h:ℚ) by exact_mod_cast hl.trans_le htt)]
end
end
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
variable{m W:ahI}{k:ℕ}
theorem Law.syZ(p:Law F J N D G)(l:baC P F d)
  (hu:U≤bin (dRf F A B) 0 0)
  (hg:aAv (mass (dRf F A B)))(hw:Monotone (W i))
  (ho:∀Q∈bbj U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1))) ≤
   aKV (mass (dRf F A B)) W n i*bbf F*bbg F:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈bbj U F i, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 let q:=dRf F A B
 have hh:6*((finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1))) ≤
   6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (p.szi l hu hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  change _≤6*(finrank Ω (bin (dRf F A B) i k):ℚ)-6*(finrank Ω (bin (dRf F A B) (i+1) k):ℚ)
  linarith only[h]
 rw[bcu,bcu,←sub_mul,←sub_mul] at hh
 exact hh.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (syY hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.syX(p:Law F J N D G)(l:baC P F d)
  (hu:U≤bin (dRf F A B) 0 0)
  (hg:aAv (mass (dRf F A B)))(hw:∀i<k,Monotone (W i))
  (ht:mass (dRf F A B) k 0=0)
  (ho:∀i<k, ∀Q∈bbj U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*(finrank Ω U:ℚ)≤(∑i∈range k,aKV (mass (dRf F A B)) W n i)*bbf F*bbg F:=by
 have hr:=sum_le_sum (s:=range k) (fun i hi=>Law.syZ p l hu hg
  (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
 have h₁:=bcu (dRf F A B) k 0
 rw[ht,zero_mul,zero_mul] at h₁
 have hn:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (d4V l hu k))
 have hz:(finrank Ω (bbj U F k):ℚ)=0:=
  le_antisymm (by linarith only[h₁,hn]) (Nat.cast_nonneg _)
 let f (j:ℕ):=(finrank Ω (bbj U F j):ℚ)
 have hb:=bav f 0 k
 have hzx27:f k=0:=hz
 have hf:f 0=(finrank Ω U:ℚ):=by unfold f;rw[d4W]
 simp only[zero_add,hzx27,hf,sub_zero] at hb
 rw[←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_mul] at hr
 rw[←hb]
 exact hr
theorem Law.integrate(p:Law F J N D G)(l:baC P F d)
  (ha:0<bbf F)(hb:0<bbg F){V:ℕ→ System}
  (hu:∀n,V n≤bin (dRf F A B) 0 0)
  (hw:∀i<k,Monotone (W i))(hw':∀i<k, ∀j,0≤W i j)
  (ht:mass (dRf F A B) k 0=0)
  (ho:∀n, ∀i<k, ∀Q∈bbj (V n) F i, ¬F∣Q →
   (n+1:ℚ)≤W i ((vertical F Q).natDegree))(t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ))≤ mean (mass (dRf F A B)) W k*bbf F*bbg F:=by
 have hg:=nlS (A:=A) (B:=B) l ha hb
 rw[Finset.mul_sum]
 refine(sum_le_sum (s:=range t) (fun n _=>Law.syX p l (hu n) hg hw ht (ho n))).trans ?_
 rw[←Finset.sum_mul,←Finset.sum_mul]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (nyg hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
section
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
 ∑n∈range (baw.avW.Mixed.altitude 64378 88021 28892 (h+band.shift)),(finrank Ω (aEK g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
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
def load(d:c2O)(h:ℕ):ahI:=fun i j=>(3*h:ℚ)/nlH*d.afq.value i j
theorem Law.nlR(p:Law F J N D G)(l:baC P F 1)
  (ha:0<bbf F)(hb:0<bbg F)(hA:0<A)(hB:0<B)
  (hd:d.good (dRf F A B) u.step u.num=true)
  (hu:∀n i, ∀Q∈bbj (aEK g s t h (bbf F*A) (bbg F*B) n) F i,
    ¬ F∣Q→(n+1:ℚ)≤load d h i ((vertical F Q).natDegree)):
  6*nlO g s t h (dRf F A B) ≤
   mean (mass (dRf F A B)) (load d h) (u.step*u.num)*bbf F*bbg F:=by
 have he:=c2O.aAn hd
 have hh:=c2O.nlX hd (nlS l ha hb)
 have hn:(0:ℚ)≤(3*h:ℚ)/nlH:=div_nonneg (by positivity) nlI.le
 exact Law.integrate p l ha hb (nlP (q:=dRf F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
  (fun i _ j k hj=>mul_le_mul_of_nonneg_left (he.mono i hj) hn)
  (fun i hi j=>mul_nonneg hn (he.nonneg hi.le j))
  (hh.right _ 0 le_rfl) (fun n i _=>hu n i) (baw.avW.Mixed.altitude 64378 88021 28892 (h+band.shift))
end
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
set_option backward.isDefEq.respectTransparency false
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
section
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
 rw[mul_assoc,mul_comm _ (nlH:ℚ)]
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
 have hr:=d.aBj hg (nlS l ha hb) (by omega:0<lo)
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
end
section
theorem gj8:0<(nlZ:ℚ):=by norm_num[nlZ]
theorem nlC(hi:ℕ):0<rat nlZ (aka hi):=
 div_pos (by unfold aka;positivity) gj8
theorem nlB(hh:h≤hi):
  (10002+bee (h+band.shift):ℚ)≤rat nlZ (aka hi)*((129/1000)*bb9):=by
 have hp:0<129*bb9:=by decide
 have hm:bee (h+band.shift)≤ syB (hi+band.shift):=by
  exact beg (Nat.add_le_add_right hh band.shift)
 have hn:(10002+bee (h+band.shift))*1000*nlZ≤(129*bb9)*aka hi:=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _))).trans
   (Nat.lt_mul_div_succ _ hp).le
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hn
 push_cast at ht
 unfold rat
 have hs:=gj8
 field_simp
 norm_num[bb9]
 linarith only[ht]
theorem nlA(hl:910≤lo)(hm:lo≤h):
  (band.tip+h:ℚ)≤rat nlZ (nlz lo)*(3*h):=by
 have hp:0<3*lo:=by omega
 have hn:(band.tip+lo)*nlZ≤(3*lo)*nlz lo:=(Nat.lt_mul_div_succ _ hp).le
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
end
section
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
 have hpos:0<rat nlZ (u.slope hi):=by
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
end
section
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
end
section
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
end
section
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:a5j}{s:K}{t Γ:Finset K}{q:baG}{d:c2O}
theorem Cue.valid(op:nk2)(bp:nkX)(sp:nk3)
  (ok:u.test r lo hi=true):r.nY6 lo hi:=by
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
theorem nlN(h:nlL lo r=true):r.nY6 lo hi:=by
 intro P F H g s t Γ h₁ N _ _ _ _ _ _ _ _ hx hy _ _ _ hb _ hn hm h₄ h₃
 simp only[nlL,Bool.or_eq_true,decide_eq_true_eq] at h
 rcases h with (h|⟨h₁,h₂,h₃',hc⟩)|⟨h₁,h₂,hc⟩
 · apply hn.trans
   unfold Dual.val Dual.unit rat
   rw[le_div_iff₀ (by norm_num)]
   exact_mod_cast h
 · exact nlM hm ((h₄ (hx.trans h₁) (hy.trans h₂) (hb.trans h₃')).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
 have h':=h₃ (h₁.trans_eq hy.symm) (by rwa[hx,hy])
 rw[hx,hy] at h'
 exact nlM hm (h'.trans ((nl2 _ _ _ hb).trans hc))
end
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{V:ValuationSubring K}
variable{a b u w:K}{f g:K[X]}{i j n:ℕ}
theorem al8(hf:∀k,j≤k→((Polynomial.X-C u)^j*g).coeff k∈V)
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
theorem sy6(ha:a≠0)
  (hf:∀k,j≤k→(C w*shrink a ((Polynomial.X-C u)^j*g)).coeff k∈V)
  (hn:g.natDegree≤n)(hb:b∈V)(hb':b*(a*u)∈V):
  b^n*(w*a⁻¹^j*g.eval u)∈V:=by
 let r:=C (w*a⁻¹^j)*shrink a g
 have hr:r.natDegree≤n:=
  (natDegree_C_mul_le _ _).trans ((sy8 a g).trans hn)
 have he:∀k,j≤k→((Polynomial.X-C (a*u))^j*r).coeff k∈V:=by
  rw[map_mul,map_pow,sy7 ha,mul_pow,←C_pow] at hf
  unfold r
  rw[map_mul C w (a⁻¹^j),show(Polynomial.X-C (a*u))^j*
   (C w*C (a⁻¹^j)*shrink a g)=C w *
   (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
  exact hf
 have hx:=al8 he hr hb hb'
 unfold r at hx
 rwa[eval_mul,eval_C,sy5 ha] at hx
end ahk.Gauss
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw.baA Gauss
open Polynomial (C)
open scoped Classical
variable{F Q:R}{d w a b i j:ℕ}
def nl4(F:R)(d w a b j:ℕ):Prop:=
 ∀e∈F.support,j≤e 2→e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧e 3≤a∧e 4≤b
theorem nl4.szt(h:nl4 F d w a b j)(hi:j≤ i):
  d4n ((unpack 2 F).coeff i) (d-i) (w-2*i) a b:=by
 intro e he
 obtain⟨g,hg,rfl,rfl⟩:=szu he
 obtain⟨h₁,h₂,h₃,h₄⟩:=h g hg hi
 simp only[Finsupp.erase_same,Finsupp.erase_ne (by decide:(0:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(1:Fin 5)≠2),Finsupp.erase_ne (by decide:(3:Fin 5)≠2),
  Finsupp.erase_ne (by decide:(4:Fin 5)≠2)]
 exact⟨by omega,by omega,h₃,h₄⟩
variable{L:Type} [Field L][Algebra Ω L]{χ:Scalar →ₐ[Ω] L}{V:ValuationSubring L}
variable{α:Fin 3→ L}{q:L}{τ:Root F →ₐ[Ω] L}
theorem nl4.scale(h:nl4 Q d w a b j)(hc:abn χ V α)
  (ht:∀c,τ (AdjoinRoot.of (plane F) c)=χ c)
  (hq:Normal V (α 0*τ (AdjoinRoot.root (plane F))) q):
  ∀i,j≤ i→(C (Gauss.cost α a b d*q^w) *
   shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)).coeff i∈V:=by
 intro i hi
 rw[Polynomial.coeff_C_mul,sy4,Polynomial.coeff_map,bck]
 by_cases he:(unpack 2 Q).coeff i=0
 · rw[he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
 obtain⟨e,he'⟩:=MvPolynomial.support_nonempty.mpr he
 obtain⟨g,hg,hgi,_⟩:=szu he'
 obtain⟨h₀,h₁,_⟩:=h g hg (by omega)
 rw[mul_comm (τ.toRingHom _),←mul_assoc,
  sy0 (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
 exact(h.szt hi).mJ1 hc ht hq
variable{G:Root F}{Q':Polynomial (Root F)}{D N:R}{x y r A B:ℕ}
theorem Balance.syv(p:Balance F N D x y a b G)(h:nl4 Q d w A B j)
  (hf:vertical F Q=(Polynomial.X-C G)^j*Q')(hi:j≤d)(hj:2*j≤w)
  (hn:Q'.natDegree≤r):
  syq (plane F) (residue F D^r*Q'.eval G)
   (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r):=by
 intro L _ _ χ V α hc τ ht q hq
 have hb:=p.aLs.mJ1 hc ht hq
 have hb':(Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
   ((α 0*q^2)*τ G)∈V:=by
  rw[sy3 (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
   map_neg,mul_neg]
  exact neg_mem (p.top.mJ1 hc ht hq)
 have he:=h.scale hc ht hq
 rw[hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
  Polynomial.map_X,Polynomial.map_C] at he
 have hu:=sy6 (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
  he (Polynomial.natDegree_map_le.trans hn) hb hb'
 rw[sy0 (hc.nonzero 0) hq.nonzero hi hj,
  Polynomial.eval_map_apply,sy2] at hu
 rw[map_mul,map_pow]
 exact hu
open MvPolynomial abk.Geometry baw.avW
variable{J:R}{k m n s u:ℕ}
theorem Law.nmb(p:Law F J N D G)(h:d4n Q d w A B)
  {Q₀:R}{b:ℕ}(hh:nl4 Q₀ d w A b j)(heq:vertical F Q₀=vertical F Q)(hn:¬F∣Q)
  (hsmall:w/2<bb9)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤nlo (bbh F) (bbi F) (bbf F) (bbg F) d w A b j (vertical F Q).natDegree l) ∧
   ∀z,Regular F J D z→dZ2 (f2t u s) z (F^i*Q) n →
    f∈afE (d4o z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.dZ7⟩
 have hv:vertical F Q≠0:=fun h=>hn (bcl p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((bcg 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=nps hv (le_refl _) hj
 have hr:=Balance.syv p.balance hh (heq.trans hq) (by omega) (by omega)
  (show q.natDegree≤((vertical F Q).natDegree-j) by omega)
 have hc:=szl p.dZ7.ne_zero (mgy p.free) p.balance.ordered (kfi p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.ab6 (szm _ p.dZ7
  (mul_ne_zero (pow_ne_zero _ p.kb8) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (szn p.dZ7.ne_zero (kfi p.free) hr
  (p.visit hz h.bound hq (by omega) (d4K (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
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
variable{q:baG}{e:kbU}{U:System}{w:Tilt}{x:ℚ}
def key(w:Tilt)(e:kbU):=w.v*e 2+w.s*e 4
def pay(w:Tilt)(i:ℕ)(e:kbU):=w.c+w.h*i+w.scale*w.key e
def szg(w:Tilt)(q:baG)(i:ℕ)(r:ℚ):System:=
 restrictSupport Ω {e | allowed q i 0 e∧w.pay i e<r}
theorem syU{r:ℚ}:
  Q∈w.szg q i r↔Q∈bin q i 0∧ ∀e∈Q.support,w.pay i e<r:=by
 rw[szg,mem_restrictSupport_iff,bbc]
 exact⟨fun h=>⟨fun _ he=>(h he).1,fun _ he=>(h he).2⟩,fun h _ he=>⟨h.1 _ he,h.2 _ he⟩⟩
theorem szh(w:Tilt)(q:baG)(i:ℕ)(r:ℚ):
  w.szg q i r≤bin q i 0:=fun _ h=>(syU.mp h).1
instance (w:Tilt) (q:baG) (i:ℕ) (r:ℚ):Module.Finite Ω (w.szg q i r):=
 Submodule.finiteDimensional_of_le (w.szh q i r)
theorem syN(w:Tilt)(a b:kbU):w.key (a+b)=w.key a+w.key b:=by
 simp only[key,Finsupp.add_apply];ring
theorem syV(l:baC P F d)(sc:0≤w.scale)
  (hs:w.h≤w.scale*(w.s*bbg F:ℕ)+x){r:ℚ}:
  F*Q∈w.szg (dRf F A B) i r →
   Q∈w.szg (dRf F A B) (i+1) (r+x):=by
 intro h
 rw[syU] at h ⊢
 refine⟨(d8c l).mp h.1,?_⟩
 intro e he
 have hQ:=support_nonempty.mp (show Q.support.Nonempty from ⟨e,he⟩)
 have hu:w.s*bbg F≤F.support.sup w.key:=by
  obtain⟨a,ha,heq⟩:=exists_mem_eq_sup _ (support_nonempty.mpr l.prime.ne_zero) (fun e:kbU=>e 4)
  unfold bbg
  rw[degreeOf_eq_sup,heq]
  exact(Nat.le_add_left _ _).trans (le_sup (f:=w.key) ha)
 obtain⟨a,ha,heq⟩:=exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero l.prime.ne_zero hQ)) w.key
 rw[bcA _ w.syN l.prime.ne_zero hQ] at heq
 have h₂:w.s*bbg F+w.key e≤w.key a:=
  (Nat.add_le_add hu (le_sup he)).trans_eq heq
 have h₃:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr h₂) sc
 have hx:=h.2 a ha
 unfold pay at hx ⊢
 rw[Nat.cast_add] at h₃
 rw[Nat.cast_add,Nat.cast_one]
 linarith only[hs,hx,h₃]
def nl8(w:Tilt)(F:R)(U:System)(q:baG)(i n:ℕ):=
 ∀Q∈bbj U F i, ¬ F∣Q →
  ∀Q₀∈bin q i 0,vertical F Q₀=vertical F Q →
   ∃e∈Q₀.support,(n+1:ℚ)≤w.pay i e
theorem blc(l:baC P F d)(sc:0≤w.scale)
  (hs:w.h≤w.scale*(w.s*bbg F:ℕ)+x)
  (hu:U≤bin (dRf F A B) 0 0)
  (ho:w.nl8 F U (dRf F A B) i n):
  finrank Ω (bbj U F i)+finrank Ω (w.szg (dRf F A B) i (n+1)) +
    finrank Ω (bin (dRf F A B) (i+1) 0) ≤
   finrank Ω (bbj U F (i+1))+finrank Ω (bin (dRf F A B) i 0) +
    finrank Ω (w.szg (dRf F A B) (i+1) (n+1+x)):=by
 let q:=dRf F A B
 let T:=w.szg q i (n+1)
 let V:=bin q (i+1) 0
 let L:=T⊔times F V
 have hu₀:=Submodule.finiteDimensional_of_le (d4V l hu i)
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have a:L⊔bbj U F i≤bin q i 0:=by
  refine sup_le (sup_le (szh ..) ?_) (d4V l hu i)
  rintro _ ⟨Q,hQ,rfl⟩
  exact(d8c l).mpr hQ
 have b:L⊓bbj U F i≤times F (bbj U F (i+1)):=by
  rintro Q ⟨h,hQ⟩
  by_cases hd:F∣Q
  · obtain⟨Z₀,rfl⟩:=hd
    exact⟨_,kgx.mpr hQ,rfl⟩
  obtain⟨Z₀,hZ,_,⟨Y₀,_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
  obtain⟨hz,hh⟩:=syU.mp hZ
  have hf:vertical F F=0:=by
   have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
   rw[bcm F l.free,hr,map_zero]
  have heq:vertical F Z₀=vertical F Q:=by
   change Z₀+F*Y₀=Q at he
   rw[←he,map_add,map_mul,hf,zero_mul,add_zero]
  obtain⟨e,he',hv⟩:=ho _ hQ hd _ hz heq
  exact((hh e he').not_ge hv).elim
 have c:T⊓times F V≤times F (w.szg q (i+1) (n+1+x)):=by
  rintro _ ⟨h,R',_,rfl⟩
  exact⟨_,syV l sc hs h,rfl⟩
 have ha:=Submodule.finrank_mono a
 have hb:=Submodule.finrank_mono b
 have hc:=Submodule.finrank_mono c
 have hd:=Submodule.finrank_sup_add_finrank_inf_eq L (bbj U F i)
 have he:=Submodule.finrank_sup_add_finrank_inf_eq T (times F V)
 rw[bcx l.prime.ne_zero] at hb hc he
 dsimp only[L,T,V,q] at *
 omega
end Tilt
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
namespace Tilt
variable{P:Ideal R}{d A B i j n k t:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}{w:Tilt}{x:ℚ}
abbrev Slice(q:baG) (i:ℕ):= ↥({e | allowed q i 0 e}:Set kbU)
instance sza (q:baG) (i:ℕ):Fintype (Slice q i):=
 Fintype.ofEquiv _ (kf2 q i 0).symm
theorem szb(q:baG)(i:ℕ):
  Fintype.card (Slice q i)=finrank Ω (bin q i 0):=by
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _)]
def akt(w:Tilt)(q:baG)(i:ℕ)(s:ℚ):=
 ∑a:Slice q i,if s≤w.pay i a.val then (1:ℚ) else 0
theorem syJ(w:Tilt)(q:baG)(i:ℕ)(s:ℚ):
  w.akt q i s=(finrank Ω (bin q i 0):ℚ)-finrank Ω (w.szg q i s):=by
 let u:=fun e:kbU=>allowed q i 0 e
 let v:=fun e:kbU=>w.pay i e<s
 let e:{a:Slice q i // v a.val} ≃ {a // u a∧v a}:=Equiv.subtypeSubtypeEquivSubtypeInter u v
 let inst:Fintype {a // u a∧v a}:=Fintype.ofEquiv {a:Slice q i // v a.val} e
 have hc:finrank Ω (w.szg q i s)=Fintype.card {a:Slice q i // v a.val}:=by
  rw[szg,finrank_eq_card_basis (basisRestrictSupport Ω _)]
  exact Fintype.card_congr e.symm
 rw[akt,←szb,hc,Fintype.card_subtype (fun a:Slice q i=>v a.val)]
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
theorem syM(t:ℕ)(s:ℚ):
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
theorem arh(r x:ℚ)(t:ℕ)(hx:0≤x):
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
theorem syI(w:Tilt)(q:baG)(i t:ℕ)(hx:0≤x):
  (∑n∈range t,(w.akt q i (n+1)-w.akt q i (n+1+x))) ≤
   (x+1)*finrank Ω (bin q i 0):=by
 have hh:=sum_le_sum (s:=univ) (fun a (_:a∈(@univ (Slice q i) _))=>arh (w.pay i a.val) x t hx)
 rw[sum_const,card_univ,nsmul_eq_mul,szb,mul_comm] at hh
 have hm (a b:ℚ):a+x≤b↔a≤b-x:=by constructor<;>intro<;>linarith
 simp only[akt,←sum_sub_distrib,hm]
 rw[sum_comm]
 simp_rw [sum_sub_distrib,syM]
 rwa[sum_sub_distrib] at hh
theorem syK(w:Tilt)(q:baG)(t:ℕ)(hc:0≤w.c)(hs:0≤w.scale):
  (∑n∈range t,w.akt q 0 (n+1))≤ ∑a:Slice q 0,w.pay 0 a.val:=by
 unfold akt
 rw[sum_comm]
 refine sum_le_sum fun a _=> ?_
 rw[syM,Nat.cast_min]
 exact min_le_of_right_le (Nat.floor_le (by unfold pay;rw[Nat.cast_zero,mul_zero,add_zero];positivity))
theorem lDt(l:baC P F d)(sc:0≤w.scale)
  (hs:w.h≤w.scale*(w.s*bbg F:ℕ)+x)
  (hu:U≤bin (dRf F A B) 0 0)
  (ho:∀i<k,w.nl8 F U (dRf F A B) i n)
  (hk:mass (dRf F A B) k 0=0):
  (finrank Ω U:ℚ)≤w.akt (dRf F A B) 0 (n+1) +
  ∑i∈range k,(w.akt (dRf F A B) (i+1) (n+1)-w.akt (dRf F A B) (i+1) (n+1+x)):=by
 let q:=dRf F A B
 let f (i:ℕ):=(finrank Ω (bbj U F i):ℚ)-w.akt q i (n+1)
 have hstep (i:ℕ) (hi:i∈range k):
   f i-f (i+1)≤w.akt q (i+1) (n+1)-w.akt q (i+1) (n+1+x):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (blc l sc hs hu (ho i (mem_range.mp hi)))
  simp only[Nat.cast_add] at h
  simp only[f,syJ,q]
  linarith only[h]
 have he:=sum_le_sum hstep
 have hb:=bav f 0 k
 simp only[zero_add] at hb
 rw[hb] at he
 have hz:=bcu q k 0
 have hk':mass q k 0=0:=hk
 rw[hk',zero_mul,zero_mul] at hz
 have hl:f k≤0:=by
  have h₀:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (d4V l hu k))
  have h₁:0≤w.akt q k (n+1):=by
   unfold akt
   apply sum_nonneg;intro a _;split<;>norm_num
  unfold f
  dsimp only[q] at *
  linarith only[hz,h₀,h₁]
 have h0:f 0=(finrank Ω U:ℚ)-w.akt q 0 (n+1):=by unfold f;rw[d4W]
 rw[h0] at he
 dsimp only[q] at *
 linarith only[he,hl]
theorem aid(l:baC P F d)(sc:0≤w.scale)(hc:0≤w.c)
  (hs:w.h≤w.scale*(w.s*bbg F:ℕ)+x)(hx:0≤x){V:ℕ→ System}
  (hu:∀n,V n≤bin (dRf F A B) 0 0)
  (ho:∀n, ∀i<k,w.nl8 F (V n) (dRf F A B) i n)
  (hk:mass (dRf F A B) k 0=0)(t:ℕ):
  (∑n∈range t,(finrank Ω (V n):ℚ)) ≤
   (∑a:Slice (dRf F A B) 0,w.pay 0 a.val) +
   (x+1)*aAd k (fun j=>(finrank Ω (bin (dRf F A B) j 0):ℚ)):=by
 have hf:=sum_le_sum (s:=range t) fun n _=>lDt l sc hs (hu n) (ho n) hk
 rw[sum_add_distrib] at hf
 refine hf.trans (add_le_add (syK w _ t hc sc) ?_)
 rw[sum_comm,aAd,mul_sum]
 exact sum_le_sum fun i _=>syI w _ (i+1) t hx
end Tilt
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
namespace Tilt
variable{P:Ideal R}{d A B i j n k t:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}{w:Tilt}{x:ℚ}
private def bar:Tilt:=⟨1,0,0,0,1⟩
theorem syH(q:baG)(j:ℕ):
  (∑a:Slice q 0,if j≤a.val 2 then (1:ℚ) else 0)=(finrank Ω (bin q 0 j):ℚ):=by
 have he:bar.szg q 0 j=bcq q 0 j:=by
  apply Submodule.ext
  intro Q
  rw[syU,bcq,Submodule.mem_inf,mem_restrictSupport_iff]
  simp only[pay,bar,key,zero_mul,one_mul,add_zero,zero_add,Nat.cast_lt]
  exact⟨fun h=>⟨h.1,fun _ he=>h.2 _ he⟩,fun h=>⟨h.1,fun _ he=>h.2 he⟩⟩
 have hh:=syJ bar q 0 j
 rw[he] at hh
 simp only[akt,pay,key,bar,zero_mul,one_mul,add_zero,zero_add,Nat.cast_le] at hh
 rw[hh]
 have hr:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q 0 j)
  (times (MvPolynomial.X 2^j) (bin q 0 j))
 have hx:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[anw,bcp,finrank_bot,add_zero,bcx hx] at hr
 rw[hr,Nat.cast_add]
 ring
theorem szv(q:baG):
  6*(∑a:Slice q 0,(a.val 2:ℚ))=(column q.A q.B 0:ℚ)*q.a*q.b:=by
 rw[←bbx,aAd,Finset.sum_mul,Finset.sum_mul]
 simp_rw [←bcu,←syH]
 rw[←Finset.mul_sum,sum_comm (s:=range 14447)]
 refine congrArg (fun z:ℚ=>6*z) ?_
 apply sum_congr rfl
 intro a _
 have hu:allowed q 0 0 a.val:=a.property
 have hl:a.val 2≤14447:=by unfold allowed at hu;omega
 have he:(range 14447).filter (fun j:ℕ=>j+1≤a.val 2)=range (a.val 2):=by
  ext j;simp only[mem_filter,mem_range];omega
 rw[sum_boole,he,card_range]
theorem sy9(q:baG):
  2*(∑a:Slice q 0,(a.val 4:ℚ))≤(q.b:ℚ)*q.B*finrank Ω (bin q 0 0):=by
 let f (z:kbO q 0 0):=(z.2.2.val:ℚ)
 have he:(∑a:Slice q 0,(a.val 4:ℚ))= ∑z,f z:=
  Fintype.sum_equiv (kf2 q 0 0) _ f (fun _=>rfl)
 let flip:kbO q 0 0 ≃ kbO q 0 0:=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)
 have hh:(∑z,f z)= ∑z,f (flip z):=(Fintype.sum_equiv flip _ f (fun _=>rfl)).symm
 have hl (z:kbO q 0 0):f z+f (flip z)≤(q.b:ℚ)*q.B:=by
  change (z.2.2.val:ℚ)+(z.2.2.rev.val:ℚ)≤_
  exact_mod_cast (show z.2.2.val+z.2.2.rev.val≤q.b*q.B by
   have:=z.2.2.isLt
   simp only[Fin.val_rev,Nat.sub_zero] at *
   omega)
 rw[he,two_mul,←szb,Fintype.card_congr (kf2 q 0 0)]
 nth_rw 2 [hh]
 rw[←sum_add_distrib]
 refine(sum_le_sum (s:=univ) fun z _=>hl z).trans ?_
 rw[sum_const,card_univ,nsmul_eq_mul,mul_comm]
end Tilt
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
section
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
namespace Tilt
variable{P:Ideal R}{d A B i j n k t:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}{w:Tilt}{x:ℚ}
variable{p:c2O}{m:ℚ}{r:ℕ}
theorem kXI(w:Tilt)(q:baG)(sc:0≤w.scale)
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
  card_univ,nsmul_eq_mul,szb]
 have hh:=mul_le_mul_of_nonneg_left (sy9 q) (show 0≤w.scale*w.s by positivity)
 have ha:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) (finrank Ω (bin q 0 0)))
 have hb:=mul_le_mul_of_nonneg_right hv
  (show(0:ℚ)≤ ∑a:Slice q 0,(a.val 2:ℚ) by positivity)
 have h0:6*(finrank Ω (bin q 0 0):ℚ)=(wall q:ℚ)*q.a*q.b:=by
  rw[bcu,syD,wall]
  push_cast;ring
 linarith only[hh,ha,hb,congrArg (fun z:ℚ=>m*p.c*z) h0,
  congrArg (fun z:ℚ=>m*p.v*z) (szv q)]
theorem raw(p:c2O)(q:baG)(r k:ℕ)(g:aAv (mass q))
  (hg:p.good q r k=true):
  4*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ)+
   ((nlH:ℚ)-p.u)*aAd (r*k) (fun i=>mass q i 0))≤(p.units q r k:ℚ):=by
 have h:=p.stV hg g
 simp only[c2O.afq] at h
 unfold c2O.units
 apply le_trans _ (nlU _ _)
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 linarith only[h,show 0≤(4:ℚ)*p.t*column q.A q.B (p.stop 0) by positivity,
  show 0≤(p.z:ℚ)*p.y*p.diag q r k by positivity]
theorem bound(l:baC P F d)(ha:0<bbf F)(hb:0<bbg F)
  (sc:0≤w.scale)(hc:0≤w.c)
  (hs:w.h≤w.scale*(w.s*bbg F:ℕ)+x)(hx:0≤x){V:ℕ→ System}
  (hu:∀n,V n≤bin (dRf F A B) 0 0)
  (ho:∀n, ∀i<r*k,w.nl8 F (V n) (dRf F A B) i n)
  (hm:0≤ m)(h₀:w.c+w.scale*w.s*((bbg F:ℚ)*B)/2≤ m*p.c)
  (h₁:w.scale*w.v≤ m*p.v)(h₂:x+1≤ m*((nlH:ℚ)-p.u))
  (hg:p.good (dRf F A B) r k=true)(t:ℕ):
  4*(6*(∑n∈range t,(finrank Ω (V n):ℚ))) ≤
   m*(p.units (dRf F A B) r k:ℚ)*bbf F*bbg F:=by
 let q:=dRf F A B
 have g:=nlS (A:=A) (B:=B) l ha hb
 have hz:mass q (r*k) 0=0:=by
  obtain⟨_,_,_,_,hh⟩:=of_decide_eq_true hg
  exact bba _ (by simpa[q] using hh)
 have he:=aid l sc hc hs hx hu ho hz t
 have hi:=kXI w q sc h₀ h₁
 have hj:=mul_le_mul_of_nonneg_right h₂
  (show 0≤aAd (r*k) (fun i=>(finrank Ω (bin q i 0):ℚ)) by unfold aAd;positivity)
 have hs':6*aAd (r*k) (fun i=>(finrank Ω (bin q i 0):ℚ)) =
   aAd (r*k) (fun i=>mass q i 0)*q.a*q.b:=by
  simp only[aAd,Finset.mul_sum,Finset.sum_mul,bcu]
 have ht:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
 have hs'':=congrArg (fun z:ℚ=>m*((nlH:ℚ)-p.u)*z) hs'
 dsimp only[q,dRf] at *
 linarith only[he,hi,hj,hs'',ht]
end Tilt
end
section
set_option backward.isDefEq.respectTransparency false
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
def clipped(r:Tangent)(q:baG)(i j τ B:ℕ):=
 aDf r q i j τ-r.e*r.β*q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)
theorem nkY.nma(a:nkY q i j d w A B τ)(p:ajh r q h):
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
theorem nkY.nl7(a:nkY q i j d w A B τ)(p:ajh r q h):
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
theorem nkY.nmi(a:nkY q i j d w A B τ)(p:ajh r q h):
  0≤(nk9 q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)):=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.nma p)) hp
theorem nkY.nl9(a:nkY q i j d w A B τ)(p:ajh r q h)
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
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  boa g s t h→910≤h→h≤5588→Γ⊆t →
  baC P F d→ bay P F H→ Law F (dZ8 H) (d0l H) (dZ5 H) G →
  ajh r (dRf F A B) h →
  (∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z)) →
  r.μ*bb9*bbg F<(Γ.card:ℚ) →
  Q∈bbj (aEK g s t h (bbf F*A) (bbg F*B) n) F i →
  ¬F∣Q→ ∀Q₀∈bin (dRf F A B) i 0,vertical F Q₀=vertical F Q →
  ∃e∈Q₀.support,(vertical F Q).rootMultiplicity G≤e 2 ∧
   (n+1:ℚ)≤(3*h:ℚ)*clipped r (dRf F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree) (e 4)
theorem nmh (v : nk4) : nl5 := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn Q₀ h₀ heq
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c₀,hD⟩ := Law.sizes l hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (d4V p u.nlh i hq)
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hn
    apply bcl l.prime l.free l.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←heq,map_mul,bcm F l.free,hv,map_zero,zero_mul]
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ (support_nonempty.mpr
    (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))) (fun e : kbU => e 2)
  have ha' : j ≤ a 2 := by
    have hx := l.nlm (G:=G) hne
    rw [heq,degreeOf_eq_sup,ea] at hx
    exact hx
  let top := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he,ee⟩ := exists_mem_eq_sup _ (show top.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩) (fun u : kbU => u 4)
  obtain ⟨he₀,hj⟩ := mem_filter.mp he
  refine ⟨e,he₀,hj,?_⟩
  have hB := (bbc.mp h₀ e he₀).2.2.2
  let big := bbf F*A-bbf F*i-1
  have hleft : A' ≤ big := by
    have hl' := c₀.left
    dsimp only [dRf] at hl'
    unfold big
    omega
  have hD' : d4n Q d' w big B' := by
    intro a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hD a ha
    exact ⟨h₁,h₂,h₃.trans hleft,h₄⟩
  have c : nkY (dRf F A B) i j d' w big (e 4) (vertical F Q).natDegree :=
    { c₀ with
      right := hB
      left := by
        have hl' := c₀.left
        dsimp only [dRf,big] at *
        omega }
  have hh' : nl4 Q₀ d' w big (e 4) j := by
    intro u hu hv
    have ⟨hd,hw,ha,_⟩ := bbc.mp h₀ u hu
    have hd' := c.total
    have hw' := c.index
    have left := c₀.left
    refine ⟨by omega,by omega,?_,(le_sup (s:=top) (f:=fun u : kbU => u 4)
      (mem_filter.mpr ⟨hu,hv⟩)).trans_eq ee⟩
    dsimp only [dRf,big] at left ha ⊢
    omega
  obtain ⟨m,hm,hstep⟩ := nlc h n i j
  apply c.nl9 u hm
  intro hpos
  have hw : w/2 < bb9 := by have := c.index;unfold bb9;omega
  obtain ⟨f,hf,hb,hV⟩ := Law.nmb l hD' hh' heq hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ band.tip+h by have := band.long; omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ nln (dRf F A B) d' w big (e 4) j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := kcx hf ((h₀ 1).trans_lt (c.aBo u))
  refine u.measure v pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.nl7 u)
  intro z he'
  apply kcz (d0g g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ aEK g s t h (bbf F*A) (bbg F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
open ahk.Certificate
structure nl3 where
 c:ℕ
 u:ℕ
 v:ℕ
 z:ℕ
 s:ℕ
 g:ℕ
def Cue.ap7(u:Cue)(r:atH)(lo hi:ℕ):nl3:=
 let v:=nlH-u.vert r lo hi
 let z:=2*u.aau r lo hi
 let s:=2*nlz lo*u.β*r.y
 ⟨u.origin r lo hi,u.azV r lo hi,v,z,s+(s*z+(v-z)-1)/(v-z),s⟩
namespace nl3
def pad:ℕ:=740740740740740740741
def nmc(h:ℕ):=(3*h:ℚ)/nlH
def slope(p:nl3)(h:ℕ):=nmc h*((nlH:ℚ)-↑(p.u+(p.s-p.g):ℕ))
def aOD(p:nl3)(h b B:ℕ):Tilt:=
 ⟨p.v*b,p.s,nmc h*((p.c:ℚ)-p.g*B),nmc h*((nlH:ℚ)-p.u+p.g),nmc h/b⟩
def dcw(p:nl3)(B:ℕ):c2O:=
 ⟨p.c-(2*p.g-p.s)*B/2,p.u+(p.s-p.g)-pad,p.v,1,0,1⟩
def check(p:nl3)(B:ℕ):=decide (pad≤p.u+(p.s-p.g)∧p.u+(p.s-p.g)≤nlH ∧
 0<p.v∧p.z≤p.v∧p.g*p.v≤(p.v-p.z)*p.s∧p.g≤p.s ∧
 p.s≤2*p.g∧p.g*B≤p.c)
variable{p:nl3}{B b h i j τ:ℕ}{e:kbU}{u:Cue}{r:atH}
theorem mul_pos(h:ℕ):0≤nmc h:=
 div_nonneg (by positivity) nlI.le
theorem fEQ(p:nl3)(h B i:ℕ)(hb:0<b)(e:kbU):
  (p.aOD h b B).pay i e=nmc h*((p.c:ℚ)+((nlH:ℚ)-p.u)*i+
   (p.v*e 2+p.s*((e 4:ℚ)/b))-p.g*((B:ℚ)-i)):=by
 have hb':(b:ℚ)≠0:=by positivity
 simp only[aOD,Tilt.pay,Tilt.key,Nat.cast_add,Nat.cast_mul]
 field_simp
 ring
theorem lIO(v z s g j τ m B a:ℚ)
  (hv:0<v)(hz:0≤z)(h₀:z≤v)
  (hg:g*v≤(v-z)*s)(hb:0≤a)
  (ht:v*τ≤ m)(hj:v*j+s*a≤ m):
  v*j+z*(τ-j)-g*(B-a)≤ m-g*B:=by
 apply le_of_mul_le_mul_left _ hv
 linarith only[mul_le_mul_of_nonneg_left ht hz,
  mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h₀),
  mul_le_mul_of_nonneg_right hg hb]
theorem cut(ok:p.check B=true)(hb:0<b)(_he:e 4+b*i<b*B)
  (hj:j≤e 2){f:kbU}
  (ht:p.v*b*τ≤p.v*b*f 2+p.s*f 4)
  (hm:p.v*b*e 2+p.s*e 4≤p.v*b*f 2+p.s*f 4):
  nmc h*((p.c:ℚ)+((nlH:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-
   p.g*((B:ℚ)-i-(e 4:ℚ)/b))≤(p.aOD h b B).pay i f:=by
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
 have hcut:=lIO _ _ _ _ _ _ _ ((B:ℚ)-i) _ (by exact_mod_cast hv) (by positivity)
  (by exact_mod_cast hz) h₀ (by positivity) ht' hj'
 rw[fEQ p _ _ _ hb]
 apply mul_le_mul_of_nonneg_left _ (mul_pos h)
 dsimp only[m] at hcut
 linarith only[hcut]
end nl3
open nl3 Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{r:atH}{u:Cue}{lo hi h i j τ a b:ℕ}
theorem Cue.short(hy:0<r.y)(hx:r.y≤r.x)
  (ok:(u.ap7 r lo hi).check u.B=true)(a b i j τ B:ℕ):
  let p:=u.ap7 r lo hi
  (nlH:ℚ)*clipped (u.tangent lo hi) (u.box r a b) i j τ B =
   (p.c:ℚ)+((nlH:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((u.B:ℚ)-i-(B:ℚ)/b):=by
 obtain⟨_,_,hv,_⟩:=of_decide_eq_true ok
 change 0<nlH-u.vert r lo hi at hv
 have he:u.vert r lo hi≤nlH:=by omega
 dsimp only[clipped]
 rw[mul_sub,u.line lo hi a b i j τ hy hx]
 simp only[ap7,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
 simp only[tangent,box,rat,nlH,nlZ]
 norm_num
 ring
theorem Cue.nl6{P:Ideal R}{F:R}{G:Root F}{H:Raw}
  {g:a5j}{s:K}{t Γ:Finset K}{d n:ℕ}
  (tp:nl5)(pk:boa g s t h)(hl:910≤h)(hh:h≤5588)
  (ht:Γ⊆t)(l:baC P F d)(gr:bay P F H)
  (p:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (fit:ajh (u.tangent lo hi) (dRf F u.A u.B) h)
  (hs:∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z))
  (hbig:(u.tangent lo hi).μ*bb9*bbg F<(Γ.card:ℚ))
  (eq:dRf F u.A u.B=u.box r (bbf F) (bbg F))
  (hy:0<r.y)(hx:r.y≤r.x)(ok:(u.ap7 r lo hi).check u.B=true)(i:ℕ):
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
 rw[eq,←Cue.short hy hx ok (bbf F)]
 unfold nmc
 field_simp [nlI.ne']
 rfl
end ahk.Geo.ahm.Sea
end
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
namespace nl3
variable{p:nl3}{h b B:ℕ}{F:R}
theorem prop(ok:p.check B=true)(hb:0<b)(hh:901≤h):
  let w:=p.aOD h b B
  let d:=p.dcw B
  0≤w.scale∧0≤w.c∧w.h≤w.scale*(w.s*b:ℕ)+p.slope h∧0≤p.slope h ∧
  w.c+w.scale*w.s*((b:ℚ)*B)/2≤nmc h*d.c∧w.scale*w.v≤nmc h*d.v ∧
  p.slope h+1≤nmc h*((nlH:ℚ)-d.u):=by
 obtain⟨hl,hu,_,_,_,hs,hd,hc⟩:=of_decide_eq_true ok
 have hb':(b:ℚ)≠0:=by positivity
 have hm:=mul_pos h
 have h₀:(p.g:ℚ)*B≤p.c:=by exact_mod_cast hc
 have h₂:(↑(p.u+(p.s-p.g):ℕ):ℚ)≤nlH:=by exact_mod_cast hu
 dsimp only[aOD,dcw,slope]
 refine⟨by positivity,mul_nonneg hm (sub_nonneg.mpr h₀),?_,
  mul_nonneg hm (sub_nonneg.mpr h₂),?_,?_,?_⟩
 · rw[Nat.cast_mul,show nmc h/(b:ℚ)*((p.s:ℚ)*b)=nmc h*p.s by field_simp]
   rw[Nat.cast_add,Nat.cast_sub hs]
   exact le_of_eq (by ring)
 · have hl':((2*p.g-p.s)*B/2:ℕ)*2≤(2*p.g-p.s)*B:=Nat.div_mul_le_self _ _
   have hl'':=Nat.cast_le (α:=ℚ) |>.mpr hl'
   rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat] at hl''
   have hl₀:=nlU p.c ((2*p.g-p.s)*B/2)
   have he:(p.c:ℚ)-p.g*B+p.s*B/2≤(↑(p.c-(2*p.g-p.s)*B/2:ℕ):ℚ):=by
    linarith only[hl'',hl₀]
   rw[show nmc h/b*p.s*((b:ℚ)*B)/2=nmc h*(p.s*B/2) by field_simp,
    ←mul_add]
   exact mul_le_mul_of_nonneg_left he hm
 · rw[Nat.cast_mul]
   exact le_of_eq (by field_simp)
 · rw[Nat.cast_sub hl]
   have hmin:1≤nmc h*pad:=by
    have hh':(901:ℚ)≤h:=by exact_mod_cast hh
    norm_num[nmc,pad,nlH,nlZ]
    linarith
   linarith only[hmin]
theorem under{a b lo h:ℕ}{V:ℕ→ System}{P:Ideal R}
  {r k A:ℕ}(l:baC P F 1)
  (hl:0<lo)(ht:lo≤h)(hh:901≤h)
  (ha:0<a)(hb:0<b)(ha':a≤bbf F*A)(hb':b≤bbg F*B)
  (pa:0<bbf F)(pb:0<bbg F)
  (ok:p.check B=true)(hg:(p.dcw B).good (dRf F A B) r k=true)
  (hc:nlF lo a b ((p.dcw B).units (dRf F A B) r k) (wall (dRf F A B))=true)
  (hu:∀n,V n≤bin (dRf F A B) 0 0)
  (ho:∀n, ∀i<r*k,(p.aOD h (bbg F) B).nl8 F (V n) (dRf F A B) i n)
  (t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ)) <
   density h (bbf F*A) (bbg F*B)*h*88021*wall (dRf F A B)*bbf F*bbg F:=by
 obtain⟨sc,hcp,hs,hx,h₀,h₁,h₂⟩:=prop ok pb hh
 have ht':=Tilt.bound l pa pb sc hcp hs hx hu ho (mul_pos h) h₀ h₁ h₂ hg t
 have hd:=nlJ hl ha hb hc
 have hw:=mul_le_mul_of_nonneg_left (nlK hl ha hb ht ha' hb')
  (show 0≤(4:ℚ)*nlH*88021*wall (dRf F A B) by positivity)
 have hp:0<(h:ℚ):=by exact_mod_cast hl.trans_le ht
 have he:nmc h*((p.dcw B).units (dRf F A B) r k:ℚ) <
   4*(density h (bbf F*A) (bbg F*B)*h*88021*wall (dRf F A B)):=by
  rw[nmc,div_mul_eq_mul_div]
  apply(div_lt_iff₀ nlI).mpr
  linarith only[mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
 have hu':=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
  (show(0:ℚ)<bbf F by exact_mod_cast pa)) (show(0:ℚ)<bbg F by exact_mod_cast pb)
 linarith only[hu',ht']
end nl3
end ahk.Geo.ahm.Sea
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea
variable[band:Mode]
open Finset
open scoped Classical
open ahk.Certificate
variable{r:atH}{u:Cue}{lo hi h i j a b:ℕ}
open baw baw.baA baw.avW abk.Geometry Flow baE Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:a5j}{s:K}{t Γ:Finset K}{q:baG}{d:c2O}
def Cue.nme(u:Cue)(r:atH)(lo hi:ℕ):=
 let q:=u.box r r.al r.bl
 let t:=u.ap7 r lo hi
 let d:=t.dcw u.B
 u.pre r lo hi && t.check u.B && d.good q u.step u.num &&
  nlF lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
theorem Cue.nmf(tp:nl5)(sp:nk3)(pk:boa g s t h)
  (ht:Γ⊆t)(hl:lo≤h)(hh:h≤hi)
  (l:baC P F 1)(gr:bay P F H)
  (p:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=r.x)(hy:bbi F=r.y)
  (hc:anK r (bbf F) (bbg F))(hs:∀z∈Γ,Regular F (dZ8 H) (dZ5 H) (point g s z))
  (ok:u.nme r lo hi=true)(he:Coherent u r lo hi):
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
 have he:=nl3.under (V:=aEK g s t h (bbf F*u.A) (bbg F*u.B)) l
  (by omega:0<lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
  (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  ha hb hok hg hv (fun _=>fit'.nlh)
  (fun _ i _=>nl6 tp pk hl' hh' ht l gr p fit' hs hbig eq hy₀ hxy hok i)
  (baw.avW.Mixed.altitude 64378 88021 28892 (h+band.shift))
 exact he.not_ge hw
theorem Cue.nmg(tp:nl5)(bp:nkX)(sp:nk3)
  (ok:u.nme r lo hi=true):r.nY6 lo hi:=by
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
end ahk.Geo.ahm.Sea
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.avW baw.Lift baw.dZS dRo.dRq dRp.dRn dRo.dRr
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (d0b)
open abk.Protocol abk.a5m abk.a5m.Orbit
open Module Finset
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}
variable{a h τ C:ℕ}{w:K}
def amv(A B h:ℕ):ℤ:=
 36*((A:ℤ)*B*(779906530890254092*h-305919205579294157266) -
  ((A:ℤ)+B)*h*15246162770275635472368)
theorem syG(A B h:ℕ)(ha:0<A)(hb:0<B)(hh:2*h≤131071+h):
  amv A B h≤36*balance h 64378 178276 (131071+h) 88021 28892 28892 (28892/2) 0 0 (A-1) (B-1) +
   (((A-1:ℕ):ℤ)+1)*(((B-1:ℕ):ℤ)+1)*fui 64378 88021 28892 4836 (131071+h-2*h) (64378*178276) 0:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 have hx:=qIY
 obtain⟨ct,cd,ci,cg,cr,_⟩:=hx
 unfold qI1 at ct cd ci cg cr
 dsimp only at ct cd ci cg cr
 unfold amv balance fui ftv fuc
 rw[units,ct,cd,ci,cr,hc]
 push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
 have hl:=mul_le_mul_of_nonneg_left cg (show 0≤36*((A:ℤ)+B)*h by positivity)
 change 36*((A:ℤ)+B)*h*↑(fug 88021 28892 28892 14446 116913 0)≤36*((A:ℤ)+B)*h*15246162770275635472368 at hl
 linarith only[hl,show 0≤(A:ℤ)*B by positivity]
theorem syW(A₀ B₀:ℕ)(ha:0<A₀)(hb:0<B₀)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(hlift:dQC g w t h τ C)
  (hlo:1145≤h)(hhi:h≤5588):
  ∃nh≤h, ∃U,dZU 88021 28892 (altitude 64378 88021 28892 nh) (A₀-1) (B₀-1) g w t (2*nh-h) τ C C
   (amv A₀ B₀ h) U:=by
 obtain⟨low,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).agt
 obtain⟨m₁⟩:=(hsplit 1).agt
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have hi:altitude 64378 88021 28892 nh≤6*K1.p:=by
  unfold altitude
  change _≤6*2130706433
  omega
 refine⟨nh,hd,avw Crt word 64378 88021 28892 0 0,low,le_rfl,hcap,hi,?_,?_⟩
 · have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=dZT.fuf (by omega:0<nh) hp Dpole Crt word 64378 178276
    (131071+(2*nh-h)) 88021 28892 0 0 (A₀-1) (B₀-1) 4836 (by decide) (by decide) (by decide)
    (by omega) (by omega)
   rw[hshift] at hr
   refine(syG A₀ B₀ h ha hb (by omega)).trans (le_trans ?_ hr)
   exact add_le_add (mul_le_mul_of_nonneg_left
    (dZ4 hd hh 64378 178276 88021 28892 (A₀-1) (B₀-1))
    (by decide:(0:ℤ)≤36)) le_rfl
 intro i ih P hP z hz u v m hm
 have hdeg:(a7X (g z)).natDegree≤131071+(2*nh-h):=by
  rw[a7X,Polynomial.natDegree_map]
  exact hdegAll z hz
 have hit:∀j∈marks r (g z),(a7X (g z)).eval (d0b j)=word j:=by
  intro j hj
  have hj':=(Finset.mem_filter.mp hj).2
  dsimp only[a7X,d0b,word]
  rw[Polynomial.eval_map_apply,hj']
 obtain⟨ha',⟨hp,h₀⟩,h₁⟩:=hP
 exact mU5 m₀ m₁ ha' (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178276+2*q+2<2130706433;omega) hroots low hcap (ih.trans_le hi)
  (Nat.sub_add_cancel ih.le).le (by rw[mul_add,←add_assoc];exact hm)
end baw.avW.Mixed.dQE
namespace ahk.Geo.ahm.Sea
open baw.avW.Mixed.dQE
variable[band:Mode]
theorem nlr{h A B:ℕ}(hh:band.start≤h)(ha:0<A)(hb:0<B):
  36*(density h A B*(h*88021)*(A*B*15356474362984))≤(amv A B (h+band.shift):ℚ):=by
 have h0:=band.low
 have hd:=band.small
 have hp:305919205579294157266≤779906530890254092*nli:=by unfold nli;omega
 have hi:(band.start:ℚ)≤h:=by exact_mod_cast hh
 have ha':(0:ℚ)<A:=by exact_mod_cast ha
 have hb':(0:ℚ)<B:=by exact_mod_cast hb
 have hl':(0:ℚ)<band.start:=by exact_mod_cast (show 0<band.start by omega)
 have hc:0≤305919205579294157266-779906530890254092*(band.shift:ℚ):=by
  have:(band.shift:ℚ)≤128:=by exact_mod_cast hd
  linarith
 unfold density dZw principal amv
 push_cast [Nat.cast_sub hp]
 unfold nli
 push_cast
 field_simp
 have v:=mul_nonneg (sub_nonneg.mpr hi) (add_nonneg
  (mul_nonneg (mul_pos ha' hb').le hc)
  (show 0≤((A:ℚ)+B)*band.shift*15246162770275635472368 by positivity))
 linarith only[v]
theorem nls:nk3:=by
 intro g w t h A B pk _ _ ha _ hb _
 obtain⟨⟨r,B₀,V,F,a,c,agree,he⟩,lo,hi,hs,_,hlift⟩:=pk
 obtain⟨nh,hd,U,hu⟩:=syW A B ha hb c agree ⟨⟨he.1.1,lo.trans he.2.1⟩,he.2⟩ hlift lo hi
 exact le_of_mul_le_mul_left ((nlr hs ha hb).trans (hu.kgA (baw.avW.Mixed.dZ3 64378 88021 28892 hd))) (by norm_num:(0:ℚ)<36)
end ahk.Geo.ahm.Sea
end
end
end
noncomputable section
namespace ahk.Geo.ahm.Sea
open baw baw.baA abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable[band:Mode]
theorem nlw:nk4:=by
 intro g w t Γ h d e m f pk _ _ hs hp hl hf ha hd hv
 obtain⟨⟨r,B,V,F,a,ch,agree,eq⟩,lo,hi,_⟩:=pk
 refine kfK (pair_injective g w).injOn (dRj ch agree ⟨⟨eq.1.1,lo.trans eq.2.1⟩,eq.2⟩ (by omega) hi hs)
  (dRl _) hp hl ?_ hf ha hd hv
 unfold dV9 nll
 push_cast
 have hm:(0:ℚ)< m:=by exact_mod_cast hp
 have hp₀:(0:ℚ)<bb9:=by norm_num[bb9]
 field_simp
 linarith
end ahk.Geo.ahm.Sea
end
namespace ahk.Geo.ahm.Sea
open ahk.Certificate
variable[band:Mode]
def syE(bm1:Bool)(r:atH):Bool:=
 decide (r.x=5∧r.y=1∧0<r.al∧r.ah≤11000∧0<r.bl∧r.bh≤100 ∧
  ahl.dQA.charge bm1 r.ah r.bh*10000000≤r.rate)
def verify(bm1:Bool)(r:atH)(u:Cue)(aOD:Bool)(hi:ℕ):Bool:=
 nlL band.start r || syE bm1 r ||
 (if aOD then u.nme r band.start hi else u.test r band.start hi)
end ahk.Geo.ahm.Sea
end
section
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bbI:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open Finset ahk.Certificate
/-- Summing the coordinate flags gives the two marginal first moments. -/
theorem bbG{k:ℕ}(q:baG){L t:ℚ}(ht:mass q k 0=0)(hg:aAv (mass q)):
  mean (mass q) (fun i j=>L*(t+((i:ℚ)+j)/88024)) k =
  L*(t*mass q 0 0+((∑i∈range k,mass q (i+1) 0) +
   (∑j∈range 14447,mass q 0 (j+1)))/88024):=by
 have place:bbp (mass q) k:=
  ⟨hg,fun i j hi=>le_antisymm ((hg.anti hi (Nat.zero_le j)).trans_eq ht) (hg.nonneg ..),
   fun _ _ hj=>bba _ (Or.inr (Or.inl (by omega)))⟩
 let W:ahI:=fun i j=>L*(t*flag 0 0 i j+(1/88024) *
  ((∑u∈range k,flag (u+1) 0 i j) + ∑u∈range 14447,flag 0 (u+1) i j))
 have eq:mean (mass q) (fun i j=>L*(t+((i:ℚ)+j)/88024)) k=mean (mass q) W k:=by
  unfold mean
  refine sum_congr rfl fun i hi=>sum_congr rfl fun j hj=> ?_
  have hx: ∑u∈range k,flag (u+1) 0 i j=(i:ℚ):=by
   simpa[flag] using aid i k (mem_range.mp hi).le
  have hy: ∑u∈range 14447,flag 0 (u+1) i j=(j:ℚ):=by
   simpa[flag] using aid j 14447 (mem_range.mp hj).le
  unfold W
  rw[hx,hy,show flag 0 0 i j=1 by simp[flag]]
  ring
 rw[eq]
 unfold W
 simp only[bbH,bbF,bbz place,place.bby]
 ring
structure bbo where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 p:ℕ
 n:ℕ
namespace bbo
def ink(o:bbo)(i:ℕ):ℕ:=
 baq (88022-o.x*i) (28893-o.y*i)*(3120000+o.A-1-o.a*i)*(276800+o.B-1-o.b*i)
def bbA(o:bbo):ℕ:=
 bbK o.n fun i=>(o.p-1)*o.ink (o.p*i)+(o.p+1)*o.ink (o.p*i+o.p)
def vertical(o:bbo):ℕ:=column (3120000+o.A-1) (276800+o.B-1) 0
def valid(o:bbo)(M R:ℕ):Bool:=
 decide (0<o.x∧0<o.y∧0<o.a∧0<o.b∧0<o.A∧0<o.B ∧
  0<o.p∧0<o.n∧o.ink (o.p*o.n)=0 ∧
  2*R*88024*o.ink 0+(o.bbA+2*o.vertical)*100000000 ≤
   2*M*88024*92151602049024*3120000*276800)
private theorem bbO{d e w v:ℕ}(hd:d≤e)(hw:w≤v):
  bbN d w≤bbN e v:=by
 unfold bbN
 exact(sum_le_sum (s:=range (min d w)) (fun i _=>Nat.sub_le_sub_right hd i)).trans
  (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_min hd hw)) fun _ _ _=>Nat.zero_le _)
private theorem bbE{d e w v:ℕ}(hd:d≤e)(hw:w≤v):
  baq d w≤baq e v:=by
 rw[bbD,bbD]
 apply Nat.mul_le_mul_left
 unfold jets
 exact(sum_le_sum (s:=range d) (fun i _=>
  bbO (Nat.sub_le_sub_right hd i) (Nat.sub_le_sub_right hw (2*i)))).trans
  (sum_le_sum_of_subset_of_nonneg (range_mono hd) fun _ _ _=>Nat.zero_le _)
private theorem block{u v x m B i:ℕ}(hx:x≤u)(hB:u≤B)
  (hu:u*v< m+u):(v-i)*u≤ m+B-1-x*i:=by
 rw[Nat.sub_mul,mul_comm v u,mul_comm i u]
 have:=Nat.mul_le_mul_right i hx
 omega
variable{o:bbo}{q:baG}{M R k:ℕ}{t L:ℚ}
theorem bbC(hx:o.x≤q.x)(hy:o.y≤q.y)
  (ha:o.a≤q.a)(hb:o.b≤q.b)(hA:q.a≤o.A)(hB:q.b≤o.B)
  (hau:q.a*q.A<3120000+q.a)(hbu:q.b*q.B<276800+q.b)(i:ℕ):
  mass q i 0*q.a*q.b≤o.ink i:=by
 have h:bau q.x q.y q.A q.B i 0*q.a*q.b≤o.ink i:=by
  simp only[bau,Nat.sub_zero,Nat.mul_zero,ink]
  rw[show ∀a b c d e:ℕ,a*b*c*d*e=a*(b*d)*(c*e) by intros;ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (bbE
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hx) _)
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hy) _))
   (block ha hA hau)) (block hb hB hbu)
 unfold mass
 exact_mod_cast h
private theorem bbJ(hp:0<o.p)(hg:aAv (mass q))
  (cost:∀i,mass q i 0*q.a*q.b≤o.ink i)(l:ℕ):
  2*segment (fun i=>mass q i 0) l o.p*q.a*q.b ≤
   (((o.p-1)*o.ink l+(o.p+1)*o.ink (l+o.p):ℕ):ℚ):=by
 have h:2*segment (fun i=>mass q i 0) l o.p ≤
   ((o.p:ℚ)-1)*mass q l 0+(o.p+1)*mass q (l+o.p) 0:=by
  linarith only[bbB hg hp l]
 refine(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q.a))
  (Nat.cast_nonneg q.b)).trans ?_
 rw[add_mul,add_mul]
 push_cast [Nat.cast_sub hp]
 have hp':1≤(o.p:ℚ):=by exact_mod_cast hp
 rw[mul_assoc ((o.p:ℚ)-1),mul_assoc ((o.p:ℚ)-1),mul_assoc ((o.p:ℚ)+1),mul_assoc ((o.p:ℚ)+1)]
 exact add_le_add (mul_le_mul_of_nonneg_left (cost l) (by linarith))
  (mul_le_mul_of_nonneg_left (cost (l+o.p)) (by positivity))
theorem horizontal(hp:0<o.p)(hpa:0<q.a)(hpb:0<q.b)
  (he:o.ink (o.p*o.n)=0)(hg:aAv (mass q))
  (cost:∀i,mass q i 0*q.a*q.b≤o.ink i)(k:ℕ):
  2*(∑i∈range k,mass q (i+1) 0)*q.a*q.b≤(o.bbA:ℚ):=by
 have hz:mass q (o.p*o.n) 0≤0:=by
  have z:=cost (o.p*o.n)
  rw[he,Nat.cast_zero] at z
  have pa:(0:ℚ)<q.a:=by exact_mod_cast hpa
  have pb:(0:ℚ)<q.b:=by exact_mod_cast hpb
  exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left z pb) pa
 have h:(∑i∈range k,mass q (i+1) 0) ≤
   aAd (o.p*o.n) (fun i=>mass q i 0):=by
  unfold aAd
  rcases le_total k (o.p*o.n) with hk|hk
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _=>hg.nonneg ..)
  rw[←Nat.add_sub_of_le hk,sum_range_add]
  apply add_le_of_nonpos_right
  exact sum_nonpos fun i _=>(hg.anti (by omega:o.p*o.n≤o.p*o.n+i+1) le_rfl).trans hz
 have s:=sum_le_sum (s:=range o.n) fun i _=>bbJ hp hg cost (o.p*i)
 rw[←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum,bbM] at s
 unfold bbA
 rw[bbL,Nat.cast_sum]
 exact(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left h (by norm_num)) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)).trans s
theorem bbP(hA:q.a≤o.A)(hB:q.b≤o.B)
  (hau:q.a*q.A<3120000+q.a)(hbu:q.b*q.B<276800+q.b):
  (∑j∈range 14447,mass q 0 (j+1))*q.a*q.b≤(o.vertical:ℚ):=by
 change aAd 14447 (mass q 0)*q.a*q.b≤_
 rw[bbx]
 have ha:q.A*q.a≤3120000+o.A-1:=by rw[mul_comm];omega
 have hb:q.B*q.b≤276800+o.B-1:=by rw[mul_comm];omega
 have h:column q.A q.B 0*q.a*q.b≤o.vertical:=by
  unfold vertical column
  rw[show ∀a b c d e f:ℕ,a*b*c*d*e*f=(a*e)*(b*f)*c*d by intros;ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb))
 exact_mod_cast h
theorem sound
  (h:o.valid M R=true)(hx:o.x≤q.x)(hy:o.y≤q.y)
  (ha:o.a≤q.a)(hb:o.b≤q.b)(hA:q.a≤o.A)(hB:q.b≤o.B)
  (hau:q.a*q.A<3120000+q.a)(hbu:q.b*q.B<276800+q.b)
  (hg:aAv (mass q))(h0:mass q k 0=0)(hL:0<L)(ht:0≤t)
  (hm:((M:ℚ)/100000000)*L*(92151602049024*3120000*276800) ≤
   mean (mass q) (fun i j=>L*(t+((i:ℚ)+j)/88024)) k*q.a*q.b):
  (R:ℚ)/100000000≤t:=by
 unfold valid at h
 obtain⟨_,_,hpa,hpb,_,_,hp,_,he,hr⟩:=of_decide_eq_true h
 have cost:=bbC hx hy ha hb hA hB hau hbu
 have hh:=horizontal hp (hpa.trans_le ha) (hpb.trans_le hb) he hg cost k
 have hv:=bbP hA hB hau hbu
 have hfirst:=mul_le_mul_of_nonneg_left (cost 0) ht
 have hprice:2*(R:ℚ)*88024*o.ink 0+(o.bbA+2*(o.vertical:ℚ))*100000000 ≤
   2*(M:ℚ)*88024*92151602049024*3120000*276800:=by exact_mod_cast hr
 have hwall:0<o.ink 0:=by
  simp only[ink,Nat.mul_zero,Nat.sub_zero]
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
 rw[bbG q h0 hg] at hm
 have hv':
   (M:ℚ)/100000000*(92151602049024*3120000*276800) ≤
    (t*mass q 0 0+((∑i∈range k,mass q (i+1) 0) +
     (∑j∈range 14447,mass q 0 (j+1)))/88024)*q.a*q.b:=by
  apply le_of_mul_le_mul_left _ hL
  linarith only[hm]
 apply le_of_mul_le_mul_right _ (show(0:ℚ)<o.ink 0 by exact_mod_cast hwall)
 linarith only[hh,hv,hfirst,hprice,hv']
end bbo
/-- The horizontal jet count after removing a factor of degrees at least 5 and 2. -/
private def bbr(j:ℕ):=3*j^2*(31576+8*j)
theorem bbu(i:ℕ):
  baq (88022-5*i) (28893-2*i)=3*(14447-i)^2*(31576+8*(14447-i)):=by
 by_cases h:i≤14446
 · rw[baq,ite_eq_right (by omega),
     show(28893-2*i+1)/2=14447-i by omega,
     show(28893-2*i+2)/2=14447-i by omega,
     show 2*(88022-5*i)+1-(28893-2*i)=31576+8*(14447-i) by omega,
     show 28893-2*i-(88022-5*i)-1=0 by omega]
   unfold three
   ring
 rw[show 28893-2*i=0 by omega,show 14447-i=0 by omega]
 cases 88022-5*i<;>simp[baq,three]
private theorem bbs(n:ℕ):
  ∑i∈range n,bbr (n-i)=15788*n*(n+1)*(2*n+1)+6*n^2*(n+1)^2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  unfold bbr
  ring
theorem bbv(N:ℕ):
  ∑i∈range N,baq (88022-5*(i+1)) (28893-2*(i+1))≤356539324448305872:=by
 have he:∀i,baq (88022-5*(i+1)) (28893-2*(i+1))=bbr (14446-i):=by
  intro i
  rw[bbu,show 14447-(i+1)=14446-i by omega]
  rfl
 simp only[he]
 have ht: ∑i∈range 14446,bbr (14446-i)=356539324448305872:=by
  rw[bbs]
  decide
 rcases le_total N 14446 with h|h
 · exact(sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _=>Nat.zero_le _)).trans_eq ht
 rw[←Nat.add_sub_of_le h,sum_range_add,ht]
 have hz: ∑i∈range (N-14446),bbr (14446-(14446+i))=0:=by
  apply sum_eq_zero
  intro i _
  simp[bbr]
 rw[hz,add_zero]
private def bbq(j:ℕ):=baq (88022-5*(j/10)) (28893-2*(j/10))
private theorem bbt(n:ℕ):
  (∑j∈range n,bbq j)≤10*(356539324448305872+92138846177904):=by
 have unpack:∀a:ℕ,(∑j∈range (10*a),bbq j) =
    10*∑j∈range a,baq (88022-5*j) (28893-2*j):=by
  intro a
  induction a with
  | zero=>simp
  | succ a ih=>
    rw[Nat.mul_succ,sum_range_add,ih,sum_range_succ (f:=fun j=>baq (88022-5*j) (28893-2*j)),mul_add]
    congr 1
    have step:∀j<10,bbq (10*a+j)=baq (88022-5*a) (28893-2*a):=by
     intro j hj
     unfold bbq
     rw[show(10*a+j)/10=a by omega]
    rw[sum_congr rfl (fun j hj=>step j (mem_range.mp hj)),sum_const,card_range,smul_eq_mul]
 refine(sum_le_sum_of_subset_of_nonneg (range_mono (by omega:n≤10*(n+1))) (fun _ _ _=>Nat.zero_le _)).trans ?_
 rw[unpack,sum_range_succ']
 apply Nat.mul_le_mul_left
 exact Nat.add_le_add (bbv n) (by decide)
theorem bbw(N:ℕ)(w x y:ℕ→ℕ)(h:∀i,w i≤2*x i∧w i≤5*y i):
  (∑i∈range N,w i*baq (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j)) ≤
    10*(356539324448305872+92138846177904):=by
 have part:∀n:ℕ,(∑i∈range n,
   w i*baq (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j)) ≤
   ∑j∈range (∑i∈range n,w i),bbq j:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[sum_range_succ,sum_range_succ (f:=w),sum_range_add (f:=bbq)]
   apply Nat.add_le_add ih
   have hx:(∑i∈range n,w i)+w n≤2*(∑i∈range (n+1),x i):=by
    rw[←sum_range_succ,Finset.mul_sum]
    exact sum_le_sum fun i _=>(h i).1
   have hy:(∑i∈range n,w i)+w n≤5*(∑i∈range (n+1),y i):=by
    rw[←sum_range_succ,Finset.mul_sum]
    exact sum_le_sum fun i _=>(h i).2
   have hc:∀t:ℕ,w n*t= ∑_∈range (w n),t:=by intro t;simp
   rw[hc]
   apply sum_le_sum
   intro j hj
   have hj':=mem_range.mp hj
   unfold bbq
   exact bbo.bbE (by omega) (by omega)
 exact(part N).trans (bbt _)
end ahk.Geo.ahm.Sea
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bcw:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open baw baw.baA Gauss abk.Geometry MvPolynomial Module Finset
open scoped Classical Pointwise
variable{P:Ideal R}{F J N D:R}{G:Root F}
variable{i j k n:ℕ}{U:System}{W:ahI}
/-- Residual dimensions after the first i horizontal factors. -/
def a9R(x y a b:ℕ→ℕ)(i:ℕ):baG:=
 ⟨∑s∈range i,x s, ∑s∈range i,y s,1,1,
  (3120000 - ∑s∈range i,a s)+1,(276800 - ∑s∈range i,b s)+1⟩
abbrev a9Q(q:ℕ→ baG):ahI:=fun i j=>mass (q i) 1 j
theorem baU(l:baC P F 1){x y a b:ℕ→ℕ}
  (hx:x i=bbh F)(hy:y i=bbi F)
  (ha:a i=bbf F)(hb:b i=bbg F)(Q:R)(j:ℕ):
  F*Q∈bin (a9R x y a b i) 1 j↔
   Q∈bin (a9R x y a b (i+1)) 1 j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero l.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) l.prime.ne_zero h,
  bcA _ (bcr slots) l.prime.ne_zero h,
  degreeOf_mul_eq l.prime.ne_zero h,degreeOf_mul_eq l.prime.ne_zero h]
 have hi:=l.index
 unfold wt at hi
 simp only[a9R,sum_range_succ,hx,hy,ha,hb,bbh,bbf,bbg,wt,mul_one,one_mul]
 omega
variable{q:ℕ→ baG}
def baB(F:R)(q:ℕ→ baG)(i:ℕ):Prop:=
 ∀Q:R, ∀j:ℕ,F*Q∈bin (q i) 1 j↔Q∈bin (q (i+1)) 1 j
theorem Law.aKc(p:Law F J N D G)
  (hu:U≤bin (q i) 1 0)(hstep:baB F q i)
  (hj:∀Q∈U, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω U+finrank Ω (bin (q (i+1)) 1 j) ≤
   finrank Ω (bbj U F 1)+finrank Ω (bin (q i) 1 j):=by
 let V:=times (MvPolynomial.X 2^j) (bin (q (i+1)) 1 j)
 let T:=bcq (q i) 1 j⊔times F V
 let L:=bin (q i) 1 0
 have hu₀:=Submodule.finiteDimensional_of_le hu
 have hs:bbj U F 1≤bin (q (i+1)) 1 0:=by
  intro Q hQ
  change F^1*Q∈U at hQ
  rw[pow_one] at hQ
  exact(hstep Q 0).mp (hu hQ)
 have hu₁:=Submodule.finiteDimensional_of_le hs
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin (q i) 1 j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(hstep Q j).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔U≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw (q i) 1 j)) hu
 have h₂:=Submodule.finrank_mono h₁
 have hsub:T⊓U≤times F (bbj U F 1):=by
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
   rw[bcm F p.free,hr,map_zero]
  have ht:=hj Q hq hn
  rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact(bct (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (bcg 2 L)))
 have h₃:=Submodule.finrank_mono hsub
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T U
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq (q i) 1 j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq (q i) 1 j)
  (times (MvPolynomial.X 2^j) (bin (q i) 1 j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq (q i) 1 j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,bcx p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 rw[bcx p.prime.ne_zero] at h₃
 dsimp only[T,V,L] at *
 rw[bcx hw] at h₅
 omega
variable{m:ahI}
def baz(m:ahI):Prop:=
 (∀i j,0≤bbm m i j)∧(∀i j,14447≤j→first m i j=0)
def Units(q:ℕ→ baG):Prop:= ∀i,(q i).a=1∧(q i).b=1
theorem ba1(hs:Units q)(i j:ℕ):
  6*(finrank Ω (bin (q i) 1 j):ℚ)=a9Q q i j:=by
 rw[bcu,(hs i).1,(hs i).2,Nat.cast_one,mul_one,mul_one]
theorem baN(hs:Units q)(hh:∀i, ∃F≠(0:R),baB F q i):
  baz (a9Q q):=by
 constructor
 · intro i j
   obtain⟨F,hf,he⟩:=hh i
   have z:=(Nat.cast_le (α:=ℚ)).mpr (bcz hf
    (bco (q i) (i:=1) le_rfl (Nat.le_succ j))
    (fun u=>he u j) (fun u=>he u (j+1)))
   rw[Nat.cast_add,Nat.cast_add] at z
   rw[bbm,first,first,←ba1 hs, ←ba1 hs, ←ba1 hs, ←ba1 hs]
   linarith only[z]
 intro i j hj
 have hh (v:ℕ):a9Q q v j=0:=
  bba _ (Or.inr (Or.inl (by omega)))
 rw[first,hh,hh,sub_zero]
theorem bcn(hg:baz m)(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first m i k≤aKV m W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then bbm m i j else 0:=
  ite_nonneg (hg.1 ..) le_rfl
 by_cases hl:14447≤k
 · rw[hg.2 i _ hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold aKV
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),bbm m i (k+j)
 · unfold bbm
   rw[bav,←he,hg.2 i _ le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem baW{t:ℕ}(hg:baz m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,aKV m W n i)≤ mean m W k:=by
 unfold aKV mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>bcy (hg.1 ..) (hw _ (mem_range.mp hi) _)
theorem Law.ba4(p:Law F J N D G)(hs:Units q)(he:baB F q i)
  (hu:U≤bin (q i) 1 0)
  (hg:baz (a9Q q))(hw:Monotone (W i))
  (ho:∀Q∈U, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω U:ℚ)-finrank Ω (bbj U F 1)) ≤
   aKV (a9Q q) W n i:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈U, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 have hh:6*((finrank Ω U:ℚ)-finrank Ω (bbj U F 1))≤first (a9Q q) i k:=by
  have h:=(Nat.cast_le (α:=ℚ)).mpr (Law.aKc p hu he hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  rw[first,←ba1 hs,←ba1 hs]
  linarith only[h]
 exact hh.trans (bcn hg hw hk)
end ahk.Geo.ahm.Sea
end
end
section
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bbn:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem bbl(a g:ℕ→ℚ)(n:ℕ):
  ∑i∈range n,a i*(g i-g (i+1)) =
   a 0*g 0-a n*g n +
   ∑i∈range n,(a (i+1)-a i)*g (i+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,sum_range_succ]
  ring
theorem bbk(m:ahI)(n:ℕ)(v:ℕ→ℕ)(L t W:ℚ)
  (h:∀j,m n j=0)(h':∀i,m i 14447=0):
  mean m (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n =
  L*(t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W) +
   (∑j∈range 14447,m 0 (j+1))/88024):=by
 let a (i:ℕ):ℚ:=t+(∑k∈range i,(v k:ℚ))/(88024*W)
 have row (i:ℕ):(∑j∈range 14447,
   L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))*bbm m i j) =
   L*(a i*first m i 0+(∑j∈range 14447,first m i (j+1))/88024):=by
  let b (j:ℕ):ℚ:=L*(a i+(j:ℚ)/88024)
  have hb (j:ℕ):b (j+1)-b j=L/88024:=by
   simp only[b,Nat.cast_add,Nat.cast_one]
   ring
  have he:first m i 14447=0:=by rw[first,h',h',sub_zero]
  simp only[←add_assoc]
  change (∑j∈range 14447,b j*(first m i j-first m i (j+1)))=_
  rw[bbl b (first m i),he]
  simp only[hb, ←Finset.mul_sum,show b 0=L*a i by simp[b]]
  ring
 have ha (i:ℕ):a (i+1)-a i=(v i:ℚ)/(88024*W):=by
  simp only[a,sum_range_succ]
  ring
 have hh:(∑i∈range n,a i*first m i 0) =
   t*m 0 0+(∑i∈range n,(v i:ℚ)*m (i+1) 0)/(88024*W):=by
  unfold first
  rw[bbl a (fun i=>m i 0),h]
  simp only[ha,show a 0=t by simp[a],mul_zero,sub_zero,div_mul_eq_mul_div,←sum_div]
 have hv (j:ℕ): ∑i∈range n,first m i (j+1)=m 0 (j+1):=by
  simpa[first,h] using bav (fun i=>m i (j+1)) 0 n
 unfold mean
 simp only[row, ←Finset.mul_sum,sum_add_distrib, ←sum_div]
 rw[hh,sum_comm (s:=range n) (t:=range 14447)]
 simp only[hv]
end ahk.Geo.ahm.Sea
end
end
section
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bbS:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem bbQ(x y a b:ℕ→ℕ)(j:ℕ):
  a9Q (a9R x y a b) 0 j =
   mass (⟨0,0,1,1,3120000,276800⟩:baG) 0 j:=by
 simp[a9Q,a9R,mass,bau]
theorem baV(x y a b v:ℕ→ℕ)(n M:ℕ)(t L W C:ℚ)
  (hl:0<L)(ht:0≤t)(hw:0<W)
  (h:(∑i∈range n,(v i:ℚ)*a9Q (a9R x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800))
  (h0:∀j,a9Q (a9R x y a b) n j=0)
  (hm:(M:ℚ)/100000000*L*(92151602049024*3120000*276800) ≤
   mean (a9Q (a9R x y a b))
    (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n):
  ((M:ℚ)-5469532)/100000000-C/88024/W≤t:=by
 rw[bbk _ _ _ _ _ _ h0 (fun _=>bba _ (Or.inr (Or.inl (by omega))))] at hm
 simp only[bbQ] at hm
 let q:baG:=⟨0,0,1,1,3120000,276800⟩
 have hv: ∑j∈range 14447,mass q 0 (j+1) =
   (443663901883923216*3120000*276800:ℚ):=by
  change aAd 14447 (mass q 0)=_
  rw[bbx]
  norm_num[q,column,bbT]
 have hx:mass q 0 0=(92138846177904*3120000*276800:ℚ):=by
  norm_num[q,mass,bau,baq,three]
 rw[hv,hx,mul_comm _ L,mul_assoc L] at hm
 have hb:=le_of_mul_le_mul_left hm hl
 have hp:(∑i∈range n,(v i:ℚ)*a9Q (a9R x y a b) (i+1) 0)/(88024*W) ≤
   C/88024/W*(92151602049024*3120000*276800):=
  (div_le_div_of_nonneg_right h (by positivity:(0:ℚ)≤88024*W)).trans_eq (by ring)
 linarith only[hb,hp,ht]
theorem baf(x y a b v:ℕ→ℕ)(n:ℕ)(t L W C:ℚ)
  (hl:0<L)(ht:0≤t)(hw:0<W)
  (h:(∑i∈range n,(v i:ℚ)*a9Q (a9R x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800))
  (h0:∀j,a9Q (a9R x y a b) n j=0)
  (hm:10786398/100000000*L*(92151602049024*3120000*276800) ≤
   mean (a9Q (a9R x y a b))
    (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n):
  53168/1000000-C/88024/W≤t:=by
 have hb:=baV x y a b v n 10786398 t L W C hl ht hw h h0 hm
 linarith only[hb]
theorem a9W(x y a b v:ℕ→ℕ)(n:ℕ)(C:ℚ)
  (h:(∑i∈range n,(v i:ℚ)*baq (88022-∑j∈range (i+1),x j)
   (28893-∑j∈range (i+1),y j))≤C*92151602049024):
  (∑i∈range n,(v i:ℚ)*a9Q (a9R x y a b) (i+1) 0) ≤
    C*(92151602049024*3120000*276800):=by
 have h':=mul_le_mul_of_nonneg_right h (by norm_num:(0:ℚ)≤3120000*276800)
 rw[sum_mul] at h'
 refine le_trans ?_ (h'.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[a9Q,a9R,mass,bau,Nat.mul_one,Nat.sub_zero,Nat.add_sub_cancel,
  Nat.cast_mul,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 exact mul_le_mul (by exact_mod_cast Nat.sub_le 3120000 _)
  (by exact_mod_cast Nat.sub_le 276800 _) (Nat.cast_nonneg _) (by norm_num)
theorem bbR(x y a b v:ℕ→ℕ)(n:ℕ)(t L W:ℚ)
  (hl:0<L)(ht:0≤t)(hw:0<W)(h:∀i,v i≤2*x i∧v i≤5*y i)
  (h0:∀j,a9Q (a9R x y a b) n j=0)
  (hm:10786398/100000000*L*(92151602049024*3120000*276800) ≤
   mean (a9Q (a9R x y a b))
    (fun i j=>L*(t+((∑k∈range i,(v k:ℚ))/(88024*W)+(j:ℚ)/88024))) n):
  53168/1000000-(43967/1000000)*10/W≤t:=by
 have hz:=(Nat.cast_le (α:=ℚ)).mpr (bbw n v x y h)
 rw[Nat.cast_sum] at hz
 simp only[Nat.cast_mul] at hz
 have hr:=baf x y a b v n t L W (43967/1000000*10*88024)
  hl ht hw (a9W _ _ _ _ _ _ _ (hz.trans (by norm_num))) h0 hm
 rwa[mul_div_cancel_right₀ _ (by norm_num:(88024:ℚ)≠0)] at hr
end ahk.Geo.ahm.Sea
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bat:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open Finset
private theorem bah(d w:ℕ):
  4*(3*((w+1)/2)*((w+2)/2)*(2*d+1-w))≤3*(w+1)*(w+2)*(2*d+1-w):=by
 calc
  _=3*(2*((w+1)/2))*(2*((w+2)/2))*(2*d+1-w):=by ring
  _≤_:=by gcongr<;>omega
private theorem bac(d w:ℕ)(h:w≤d):
  4*baq d w≤3*(w+2)^2*(2*(d+2)-(w+2)):=by
 rw[baq]
 split
 · have hd:d=0:=by omega
   subst d
   simp[three]
 rw[show w-d-1=0 by omega,show three 0=0 by rfl,add_zero]
 apply(bah d w).trans
 rw[sq, ←mul_assoc 3]
 exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
private theorem bab(d w:ℕ)(h:d<w):
  4*baq d w≤3*(d+2)^2*(w+2):=by
 rw[baq]
 split
 next htop=>
  refine le_trans ?_ (Nat.mul_le_mul_left (3*(d+2)^2) (show 2*d+2≤w+2 by omega))
  unfold three
  linarith only[Nat.zero_le (2*(d+6)*(d+1)*(d+2))]
 next htop=>
  rw[mul_add]
  apply le_trans (Nat.add_le_add_right (bah d w) _)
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
private theorem a9S(D W J:ℚ)(h:0≤W)(hd:W≤D)
  (hj:4*J≤3*W^2*(2*D-W)):
  9*27*275^2*J≤8*(27*D+124*W)^3:=by
 have hp:=mul_nonneg (sq_nonneg (2*(27*(2*D-W))-275*W))
  (show 0≤27*(2*D-W)+4*(275*W) by linarith)
 linarith only[hp,hj]
private theorem baa(d w:ℕ):
  9*27*275^2*(baq d w:ℚ)≤8*(27*((d:ℚ)+2)+124*((w:ℚ)+2))^3:=by
 rcases le_or_gt w d with h|h
 · have hl:=Nat.cast_le (α:=ℚ) |>.mpr (bac d w h)
   rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hl
   push_cast at hl
   exact a9S _ _ _ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2) hl
 have hl:=Nat.cast_le (α:=ℚ) |>.mpr (bab d w h)
 push_cast at hl
 have hh:(d:ℚ)≤w:=by exact_mod_cast h.le
 apply(a9S (((d:ℚ)+2+((w:ℚ)+2))/2) ((d:ℚ)+2) _ (by positivity) (by linarith)
  (by linarith only[hl])).trans
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 exact pow_le_pow_left₀ (by positivity) (by linarith) _
private theorem bap(coordX coordY:ℕ):
  9*27*275^2*(baq (88022-coordX) (28893-coordY):ℚ) ≤
   8*((5959628-(27*coordX+124*coordY):ℕ):ℚ)^3:=by
 by_cases hx:88022≤coordX
 · rw[Nat.sub_eq_zero_of_le hx,baq,if_pos (by omega),show three 0=0 by rfl]
   simp only[Nat.cast_zero,mul_zero]
   positivity
 by_cases hy:28893≤coordY
 · rw[Nat.sub_eq_zero_of_le hy,baq,if_neg (by omega)]
   simp only[Nat.zero_sub,show three 0=0 by rfl,show(0+1)/2=(0:ℕ) by rfl,
    Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.cast_zero,mul_zero]
   positivity
 have he:5959628-(27*coordX+124*coordY)=27*((88022-coordX)+2)+124*((28893-coordY)+2):=by omega
 rw[he]
 push_cast
 exact baa _ _
private theorem a9V(x v:ℕ):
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
private theorem bao(x y:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i:ℕ):ℚ)*baq (88022-∑j∈range (i+1),x j)
   (28893-∑j∈range (i+1),y j))≤1489907*92151602049024:=by
 let R (i:ℕ):=5959628-(27*(∑j∈range i,x j)+124*(∑j∈range i,y j))
 let v (i:ℕ):=27*x i+124*y i
 let M (i:ℕ):=baq (88022-∑j∈range i,x j) (28893-∑j∈range i,y j)
 have hstep (i:ℕ):
   (9*27*275^2:ℚ)*((v i:ℚ)*M (i+1)) ≤
    2*((R i:ℚ)^4-(R (i+1):ℚ)^4):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:9*27*275^2*(M (i+1):ℚ)≤8*(R (i+1):ℚ)^3:=bap _ _
  have hs:=a9V (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^4-(R (i+1):ℚ)^4)=5959628^4-(R n:ℚ)^4:=by
  have hr:R 0=5959628:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using bav (fun i=>(R i:ℚ)^4) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^4 by positivity]
theorem a9X(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i:ℕ):ℚ)*a9Q (a9R x y a b) (i+1) 0) ≤
   1489907*(92151602049024*3120000*276800):=
 a9W x y a b (fun i=>27*x i+124*y i) n 1489907 (bao x y n)
theorem bae(x y a b:ℕ→ℕ)(n:ℕ)(t L W:ℚ)
  (hl:0<L)(ht:0≤t)(hw:0<W)
  (h0:∀j,a9Q (a9R x y a b) n j=0)
  (hm:10786398/100000000*L*(92151602049024*3120000*276800) ≤
   mean (a9Q (a9R x y a b))
    (fun i j=>L*(t+((∑k∈range i,((27*x k+124*y k:ℕ):ℚ))/(88024*W)+(j:ℚ)/88024))) n):
  53168/1000000-1489907/88024/W≤t:=
 baf x y a b (fun i=>27*x i+124*y i) n t L W 1489907 hl ht hw
  (a9X x y a b n) h0 hm
private theorem a9T(x y:ℚ)(hx:0≤x)(hy:0≤y):
  256*x^3*y≤27*(x+y)^4:=by
 linarith only[mul_nonneg (sq_nonneg (x-3*y))
  (show 0≤27*x^2+14*x*y+3*y^2 by positivity)]
private theorem a9U(x v:ℕ):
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
private theorem bak(coordX coordY K:ℕ):
  256*3^3*2*(9*27*275^2)*((baq (88022-coordX) (28893-coordY):ℚ)
   * ((3120000-K:ℕ):ℚ))≤216*((24118884-(81*coordX+372*coordY+2*K):ℕ):ℚ)^4:=by
 by_cases hx:5959628≤27*coordX+124*coordY
 · have h:=bap coordX coordY
   rw[Nat.sub_eq_zero_of_le hx,Nat.cast_zero] at h
   have hz:(baq (88022-coordX) (28893-coordY):ℚ)=0:=by
    linarith only[h,Nat.cast_nonneg (α:=ℚ) (baq (88022-coordX) (28893-coordY))]
   rw[hz,zero_mul,mul_zero]
   positivity
 by_cases hk:3120000≤K
 · rw[Nat.sub_eq_zero_of_le hk,Nat.cast_zero,mul_zero,mul_zero];positivity
 let r:=5959628-(27*coordX+124*coordY)
 let u:=3120000-K
 have hq:=mul_le_mul_of_nonneg_right (bap coordX coordY) (Nat.cast_nonneg (α:=ℚ) u)
 have h:=a9T (3*(r:ℚ)) (2*(u:ℚ)) (by positivity) (by positivity)
 have he:24118884-(81*coordX+372*coordY+2*K)=3*r+2*u:=by unfold r u;omega
 rw[he]
 push_cast
 unfold r u at *
 linarith only[h,hq]
private theorem bai(x y k:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((81*x i+372*y i+2*k i:ℕ):ℚ) *
   ((baq (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((3120000-∑j∈range (i+1),k j:ℕ):ℚ)))≤4827330*92151602049024*3120000:=by
 let R (i:ℕ):=24118884-(81*(∑j∈range i,x j)+372*(∑j∈range i,y j)
  + 2*(∑j∈range i,k j))
 let v (i:ℕ):=81*x i+372*y i+2*k i
 let M (i:ℕ):=(baq (88022-∑j∈range i,x j) (28893-∑j∈range i,y j):ℚ) *
  ((3120000-∑j∈range i,k j:ℕ):ℚ)
 have hstep (i:ℕ):
   (5*256*3^3*2*(9*27*275^2):ℚ)*((v i:ℚ)*M (i+1)) ≤
    216*((R i:ℚ)^5-(R (i+1):ℚ)^5):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:256*3^3*2*(9*27*275^2)*M (i+1)≤216*(R (i+1):ℚ)^4:=
   bak _ _ _
  have hs:=a9U (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^5-(R (i+1):ℚ)^5)=24118884^5-(R n:ℚ)^5:=by
  have hr:R 0=24118884:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using bav (fun i=>(R i:ℚ)^5) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^5 by positivity]
theorem a9Y(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((81*x i+372*y i+2*a i:ℕ):ℚ)*a9Q (a9R x y a b) (i+1) 0) ≤
   4827330*(92151602049024*3120000*276800):=by
 have hh:=mul_le_mul_of_nonneg_right (bai x y a n)
  (by norm_num:(0:ℚ)≤276800)
 rw[sum_mul] at hh
 refine le_trans ?_ (hh.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[a9Q,a9R,mass,bau,Nat.mul_one,Nat.mul_zero,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_mul]
 have hc:((276800-∑j∈range (i+1),b j:ℕ):ℚ)≤276800:=by
  exact_mod_cast Nat.sub_le 276800 _
 have he:=mul_le_mul_of_nonneg_left hc
  (show 0≤(((81*x i+372*y i+2*a i:ℕ):ℚ) *
   ((baq (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((3120000-∑j∈range (i+1),a j:ℕ):ℚ))) by positivity)
 convert he using 1<;>push_cast<;>ring
private theorem bam(coordX coordY K:ℕ):
  256*1^3*7*(9*27*275^2)*((baq (88022-coordX) (28893-coordY):ℚ)
   * ((276800-K:ℕ):ℚ))≤216*((7897228-(27*coordX+124*coordY+7*K):ℕ):ℚ)^4:=by
 by_cases hx:5959628≤27*coordX+124*coordY
 · have h:=bap coordX coordY
   rw[Nat.sub_eq_zero_of_le hx,Nat.cast_zero] at h
   have hz:(baq (88022-coordX) (28893-coordY):ℚ)=0:=by
    linarith only[h,Nat.cast_nonneg (α:=ℚ) (baq (88022-coordX) (28893-coordY))]
   rw[hz,zero_mul,mul_zero]
   positivity
 by_cases hk:276800≤K
 · rw[Nat.sub_eq_zero_of_le hk,Nat.cast_zero,mul_zero,mul_zero];positivity
 let r:=5959628-(27*coordX+124*coordY)
 let u:=276800-K
 have hq:=mul_le_mul_of_nonneg_right (bap coordX coordY) (Nat.cast_nonneg (α:=ℚ) u)
 have h:=a9T (1*(r:ℚ)) (7*(u:ℚ)) (by positivity) (by positivity)
 have he:7897228-(27*coordX+124*coordY+7*K)=1*r+7*u:=by unfold r u;omega
 rw[he]
 push_cast
 unfold r u at *
 linarith only[h,hq]
private theorem baj(x y k:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i+7*k i:ℕ):ℚ) *
   ((baq (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((276800-∑j∈range (i+1),k j:ℕ):ℚ)))≤1579715*92151602049024*276800:=by
 let R (i:ℕ):=7897228-(27*(∑j∈range i,x j)+124*(∑j∈range i,y j)
  + 7*(∑j∈range i,k j))
 let v (i:ℕ):=27*x i+124*y i+7*k i
 let M (i:ℕ):=(baq (88022-∑j∈range i,x j) (28893-∑j∈range i,y j):ℚ) *
  ((276800-∑j∈range i,k j:ℕ):ℚ)
 have hstep (i:ℕ):
   (5*256*1^3*7*(9*27*275^2):ℚ)*((v i:ℚ)*M (i+1)) ≤
    216*((R i:ℚ)^5-(R (i+1):ℚ)^5):=by
  have he:R (i+1)=R i-v i:=by
   simp only[R,v,sum_range_succ]
   omega
  have hq:256*1^3*7*(9*27*275^2)*M (i+1)≤216*(R (i+1):ℚ)^4:=
   bam _ _ _
  have hs:=a9U (R i) (v i)
  rw[←he] at hs
  linarith only[mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) (v i)),hs]
 have ht:=sum_le_sum (s:=range n) fun i _=>hstep i
 rw[←mul_sum, ←mul_sum] at ht
 have he: ∑i∈range n,((R i:ℚ)^5-(R (i+1):ℚ)^5)=7897228^5-(R n:ℚ)^5:=by
  have hr:R 0=7897228:=by simp[R]
  simpa only[Nat.zero_add,hr,Nat.cast_ofNat] using bav (fun i=>(R i:ℚ)^5) 0 n
 rw[he] at ht
 change (∑i∈range n,(v i:ℚ)*M (i+1))≤_
 linarith only[ht,show 0≤(R n:ℚ)^5 by positivity]
theorem a9Z(x y a b:ℕ→ℕ)(n:ℕ):
  (∑i∈range n,((27*x i+124*y i+7*b i:ℕ):ℚ)*a9Q (a9R x y a b) (i+1) 0) ≤
   1579715*(92151602049024*3120000*276800):=by
 have hh:=mul_le_mul_of_nonneg_right (baj x y b n)
  (by norm_num:(0:ℚ)≤3120000)
 rw[sum_mul] at hh
 refine le_trans ?_ (hh.trans_eq (by ring))
 apply sum_le_sum
 intro i _
 simp only[a9Q,a9R,mass,bau,Nat.mul_one,Nat.mul_zero,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_mul]
 have hc:((3120000-∑j∈range (i+1),a j:ℕ):ℚ)≤3120000:=by
  exact_mod_cast Nat.sub_le 3120000 _
 have he:=mul_le_mul_of_nonneg_left hc
  (show 0≤(((27*x i+124*y i+7*b i:ℕ):ℚ) *
   ((baq (88022-∑j∈range (i+1),x j) (28893-∑j∈range (i+1),y j):ℚ) *
   ((276800-∑j∈range (i+1),b j:ℕ):ℚ))) by positivity)
 convert he using 1<;>push_cast<;>ring
end ahk.Geo.ahm.Sea
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bb7:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open baw baw.baA baw.avW abk.Geometry MvPolynomial
open scoped Classical
variable{F Q J N D:R}{G:Root F}{P:Ideal R}
variable{net:Net Ω (Fin 5)}{g c:ℕ}
/-- Discard all vertical terms above the degree in the residue field. -/
private theorem bbX(p:Law F J N D G)(Q:R):
  ∃H:R,degreeOf 2 H≤(vertical F Q).natDegree∧F∣Q-H:=by
 let j:=(vertical F Q).natDegree
 let H:R:= ∑i∈Finset.range (j+1),(unpack 2 Q).coeff i*MvPolynomial.X 2^i
 refine⟨H,?_,?_⟩
 · unfold H
   refine(degreeOf_sum_le ..).trans (Finset.sup_le fun i hi=> ?_)
   refine(degreeOf_mul_le ..).trans ?_
   rw[bcf,zero_add]
   apply(degreeOf_pow_le ..).trans
   simpa[degreeOf_X] using (Nat.le_of_lt_succ (Finset.mem_range.mp hi):i≤j)
 · apply bcl p.prime p.free p.balance.positive
   have hx:vertical F (MvPolynomial.X 2)=Polynomial.X:=by
    change (unpack 2 (MvPolynomial.X 2)).map (residue F)=_
    rw[unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X]
   rw[map_sub,sub_eq_zero]
   refine((vertical F Q).as_sum_range_C_mul_X_pow).trans ?_
   unfold H
   rw[map_sum]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[bck,map_mul,bcm _ (bcf ..),map_pow,hx]
private theorem bbZ(p:Law F J N D G)(l:baC P F 1)
  (q:bbV net g c)(hp:Parent P true)(hu:baF Q)(hn:¬F∣Q):
  van net P Q≤c*(vertical F Q).natDegree:=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hd:bb5.card=dim P:=by rw[hp.size];decide
 have hj:(vertical F Q).natDegree<bb9:=
  lt_of_le_of_lt (Polynomial.natDegree_map_le.trans (bcg 2 Q)) (bcc hu 2)
 by_contra! hv
 have hs:=bcb (j:=2) hp.prime (q.solves hp.prime hp.asH) hd q.aCv hQ hv
 obtain⟨H,hH,hf⟩:=bbX p Q
 have hf':baw.baA.Stable P 2 F (vertical F Q).natDegree:=by
  intro a ha
  cases a with
  | zero=>exact l.mem
  | succ a=>
   rw[Function.iterate_succ_apply,pderiv_eq_zero_of_notMem_vars
    (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h p.free)]
   exact baw.baA.Stable.zero P 2 a a le_rfl
 have hh:baw.baA.Stable P 2 (Q-H) (vertical F Q).natDegree:=by
  obtain⟨U,hu⟩:=hf
  rw[hu,mul_comm]
  exact hf'.mul U
 have ht:=hs.sub hh
 rw[sub_sub_cancel] at ht
 exact hn ((dvd_sub_left (l.polar.extract hH hj ht)).mp hf)
theorem Law.bbY(p:Law F J N D G)(l:baC P F 1)
  (q:bbV net g c)(hp:Parent P true)(i:ℕ)
  (hsm:baF (F^i*Q))(hn:¬F∣Q):
  van net P (F^i*Q)≤c*(i+(vertical F Q).natDegree):=by
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 induction i with
 | zero=>
  rw[pow_zero,one_mul] at hsm ⊢
  rw[zero_add]
  exact bbZ p l q hp hsm hn
 | succ i ih=>
  rw[pow_succ',mul_assoc] at hsm ⊢
  have hu:F^i*Q≠0:=mul_ne_zero (pow_ne_zero _ p.prime.ne_zero) hQ
  have hn':=mul_ne_zero p.prime.ne_zero hu
  have hs:baF F:=bb1 (dvd_mul_right _ _) hn' hsm
  have hrec:=ih (bb1 (dvd_mul_left _ _) hn' hsm)
  obtain⟨a,ha⟩:=bb2 hs p.prime
  have hd:bb5.card=dim P:=by rw[hp.size];decide
  have hf:=Polar.bound (p:=bb9) hp.prime (q.solves hp.prime hp.asH) hd q.aCv
   p.prime ha l.polar p.free p.prime.not_isUnit (bcc hs 2)
  rw[p.free,max_eq_right (Nat.zero_le 1),mul_one] at hf
  rw[bci net P p.prime.ne_zero hu,Nat.succ_add,Nat.mul_succ]
  omega
theorem Law.baX(p:Law F J N D G)(l:baC P F 1)
  (q:bbV net g c)(hp:Parent P true){otherProduct:R}(i:ℕ)
  (hsm:baF (otherProduct*(F^i*Q)))(hn:¬F∣Q)(hv:otherProduct∉P):
  van net P (otherProduct*(F^i*Q))≤c*(i+(vertical F Q).natDegree):=by
 have hZ:otherProduct≠0:=by rintro rfl;exact hv P.zero_mem
 have hQ:Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 have hU:=mul_ne_zero (pow_ne_zero i p.prime.ne_zero) hQ
 have hb:baF (F^i*Q):=bb1 (dvd_mul_left _ _) (mul_ne_zero hZ hU) hsm
 rw[bci net P hZ hU,Nat.eq_zero_of_not_pos (mt (bcj net hp.prime hZ).mp hv),zero_add]
 exact Law.bbY p l q hp i hb hn
section Graphs
open Flow baE
variable{P':Ideal R}{F' B:R}{H H':Raw}
private theorem bbW(v:Graph P H)(v':Graph P' H')
  (hb:Prime B)(hd:degreeOf 2 B=0)(h:B∈P)(h':B∈P'):P≤P':=by
 have h₁:B∣bb4 H:=
  ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
   (fun ht=>v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
 have h₂:B∣bb4 H':=
  ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
   (fun ht=>v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
 have hm:bb4 H∈P':=P'.mem_of_dvd h₁ h'
 have hl:bb4 (move H)∈P':=by
  have ht:=v'.tangent (f:=H) hm
  have hz:pderiv 2 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun hx=>mem_vars_iff_degreeOf_ne_zero.mp hx v.free)
  rw[bbU.aNz,hz,mul_zero,sub_zero] at ht
  change bb4 (Flow.slope H'*move H)∈P' at ht
  rw[map_mul] at ht
  exact(v'.prime.mem_or_mem ht).resolve_left v'.akE
 have hd':degreeOf 2 (bb4 (Flow.slope H))=0:=by
  rw[bca,Flow.slope,two_mul]
  have hz:degreeOf 2 (pderiv 1 H)≤0:=(bb0 _ _ H).trans v.free.le
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
 have hn':bb4 (Flow.slope H)∉P':=
  fun hs=>v.akE (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
 intro f hf
 obtain⟨n,a,b,hf'⟩:=v.ab6 hf
 have hs:f*bb4 (Flow.slope H)^n∈P':=by
  rw[←map_pow,hf']
  exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
 exact(v'.prime.mem_or_mem hs).resolve_right fun hs'=>hn' (v'.prime.mem_of_pow_mem n hs')
theorem baM(l:baC P F 1)(hp:Parent P true)(gr:bay P F H)
  (l':baC P' F' 1)(hp':Parent P' true)(gr':bay P' F' H')
  (hne:P≠P'):F∉P':=by
 intro he
 exact hne (le_antisymm (bbW gr.graph gr'.graph l.prime l.free l.mem he)
  (bbW gr'.graph gr.graph l.prime l.free he l.mem))
end Graphs
/-- A section's filtration index is bounded by the last surviving layer
at the generic point and its weighted order of vanishing there. -/
theorem ba6{D:Ideal R}{f:R}{j:ℕ}
  (hv:net.Valid bb9)(hp:D.IsPrime)(hj:j≤net.T)
  (hf:f∈net.V j)(hn:f≠0):
  j≤net.top D+van net D f:=by
 have h:j-net.top D≤van net D f:=by
  letI:=hp
  letI:=bcd Ω (FractionRing (R ⧸ D)) bb9
  rw[bch net hp,bb8 hn]
  have h':=net.order (bb3 D) hv hj hf
  rwa[bb6] at h'
 omega
open Finset in
theorem ba3{α:Type} [DecidableEq α](f:ℕ→α)(F:α→R)(i:ℕ)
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
end ahk.Geo.ahm.Sea
end
end
section
noncomputable section
namespace ahk
open Finset
/-- Choose an axis with minimum current time, increasing its next time by one tick. -/
theorem a9O{α:Type*} [DecidableEq α](I:Finset α)(w:α→ℕ)(t:α→ℚ)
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
 have hm:=a9P (w:=fun a=>(w a:ℚ)) (I:=I) (t:=time (C k))
  (fun _ _=>Nat.cast_nonneg _) (hmin (C k)) hw
 apply hm.trans
 simp only[mean,time,mul_add, ←mul_div_assoc,sum_add_distrib, ←Finset.sum_div]
 rw[hs,add_div,div_div]
end ahk
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.Sea
local instance bbd:Mode:=⟨1145,0,47226,by decide,by decide,by decide⟩
open baw baw.baA baw.avW abk.Geometry MvPolynomial Module Finset Flow baE
open scoped Classical Pointwise
variable{P:Ideal R}{F Q:R}{H:Raw}
variable{i j k n C G M:ℕ}{net:Net Ω (Fin 5)}
variable{E:ℚ}{tab:aeP (Dual.val M)}
local notation "unitC" => baw.avW.factor
local notation "axisCap" => (92151602049024*3120000*276800 : ℚ)
private theorem ba7(ss:baH net G C E tab)(hi:i<tab.n)(hr:0<tab.R i):
  ∃j:ℕ,j≤net.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i*axisCap≤6*finrank Ω (net.V j):=by
 obtain⟨j,he,hj⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.axa i hi hr
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 refine⟨j,hjk.symm ▸ hk,he,?_⟩
 apply(le_div_iff₀ (show 0<axisCap by norm_num)).mp
 convert hj using 2<;>norm_num[Fin.prod_univ_two,baw.avW.baD.aEO]
private theorem ba2(ss:baH net G C E tab)(hf:F∈net.V j):
  baF F:=by
 obtain⟨ha,hb,hc⟩:=(ba9 slots).mp (ss.box j hf)
 exact(ba9 slots).mpr ⟨ha,hb,fun i=>(hc i).trans (by fin_cases i<;>decide)⟩
private theorem baQ(ss:baH net G C E tab)(hp:Parent P true)
  {q t:ℚ}(ht:age net C P≤t)(lo:ℕ)(h:t+(lo:ℚ)/88024≤q)
  (hj:j≤net.T)(he:(j:ℚ)/unitC C=tab.level n)
  (hf:F∈net.V j)(hn:F≠0)(hv:van net P F≤C*(lo+i)):
  (n+1:ℚ)≤tab.scale*(q+(i:ℚ)/88024):=by
 have hw:=ba6 ss.weights.valid hp.prime hj hf hn
 have hr:(j:ℚ)≤(net.top P:ℚ)+C*((lo:ℚ)+i):=by
  exact_mod_cast hw.trans (Nat.add_le_add_left hv _)
 rw[mul_comm,←div_le_iff₀ tab.pos]
 change tab.level n≤_
 rw[←he]
 have hp':(0:ℚ)<C:=Nat.cast_pos.mpr ss.scale.pos
 unfold age at ht
 refine(div_le_div_of_nonneg_right hr ss.scale.fac.le).trans ?_
 rw[add_div,baw.avW.factor,
  show(C:ℚ)*((lo:ℚ)+i)/(C*88024)=(lo:ℚ)/88024+(i:ℚ)/88024 by field_simp]
 unfold baw.avW.factor at ht
 linarith only[ht,h]
private theorem baO(ss:baH net G C E tab)
  (x y a b:ℕ→ℕ):
  net.V j≤bin (a9R x y a b 0) 1 0:=by
 intro f hf
 refine bbc.mpr ?_
 intro e he
 have hs:=ss.box j hf
 rw[ba8,mem_restrictSupport_iff] at hs
 obtain⟨hx,hy,hz⟩:=hs he
 change e 0+e 1+e 2≤88021 at hx
 change e 1+2*e 2≤28892 at hy
 have ha:e 3≤3119999:=hz 0
 have hb:e 4≤276799:=hz 1
 simp only[allowed,a9R,range_zero,sum_empty]
 omega
structure bax(net:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (F:R) (t:ℚ):Prop where
 hp:Parent P true
 plane:baC P F 1
 graph:∃H,bay P F H
 pos:0<bbi F
 time:age net C P≤t
variable{α:Type} [DecidableEq α]
variable{I:Finset α}{A:α→Ideal R}{D:α→R}{t:α→ℚ}{w:α→ℕ}
private def used(f:ℕ→α)(i:ℕ):=
 ((range i).filter (fun j=>f j=f i)).card
private theorem bbe{U:System}{R₀:R}(h:Q∈bbj U R₀ 1):R₀*Q∈U:=by
 change R₀^1*Q∈U at h
 rwa[pow_one] at h
private theorem baP(ss:baH net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {q:ℕ→ baG}(hs:Units q)(he:∀i,baB (D (f i)) q i)
  {W:ahI}(hw:∀i,Monotone (W i))
  (ho:∀i j:ℕ,tab.scale*(t (f i)+(used f i:ℚ)/88024+(j:ℚ)/88024)≤W i j)
  (h0:a9Q q k 0=0)
  (hV:∀j,net.V j≤bin (q 0) 1 0)
  (hg:baz (a9Q q))(n:ℕ)(hnr:n<tab.n):
  tab.R n*axisCap≤ ∑i∈range k,aKV (a9Q q) W n i:=by
 by_cases hpos:0<tab.R n
 swap
 · exact(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) (by positivity)).trans
    (sum_nonneg fun _ _=>sum_nonneg fun _ _=>ite_nonneg (hg.1 ..) le_rfl)
 obtain⟨j,hj,hlev,ad3⟩:=ba7 ss hnr hpos
 let Z₀:ℕ→R:=fun i=> ∏r∈range i,D (f r)
 let V:ℕ→ System:=fun i=>aqm (net.V j) (Z₀ i)
 have hz:V 0=net.V j:=by
  ext Q
  change Z₀ 0*Q∈net.V j↔_
  simp[Z₀]
 have hv (i:ℕ):V (i+1)=bbj (V i) (D (f i)) 1:=by
  ext Q
  change Z₀ (i+1)*Q∈net.V j↔Z₀ i*(D (f i)^1*Q)∈net.V j
  simp only[Z₀,prod_range_succ,pow_one,mul_assoc]
 have hinc (i:ℕ):V i≤bin (q i) 1 0:=by
  induction i with
  | zero=>rw[hz];exact hV j
  | succ i ih=>
   rw[hv i]
   intro Q hQ
   exact(he i Q 0).mp (ih (bbe (U:=V i) (R₀:=D (f i)) hQ))
 let d (i:ℕ):=(finrank Ω (V i):ℚ)
 have hk:d k=0:=by
  have h₁:=ba1 hs k 0
  rw[h0] at h₁
  have h₂:=(Nat.cast_le (α:=ℚ)).mpr (Submodule.finrank_mono (hinc k))
  exact le_antisymm (by unfold d;linarith only[h₁,h₂]) (Nat.cast_nonneg _)
 have hstep (i:ℕ):6*(d i-d (i+1))≤aKV (a9Q q) W n i:=by
  have hi:=hc (f i) (hf i)
  obtain⟨H,hH⟩:=hi.graph
  obtain⟨r,hr⟩:=bbb hi.plane hH hi.pos
  unfold d
  rw[hv i]
  apply Law.ba4 hr hs (he i) (hinc i) hg (hw i)
  intro Q hQ hnd
  apply le_trans _ (ho i _)
  have hd (s:ℕ) (_:s< i) (hne:f s≠f i):D (f s)∉A (f i):=by
   have hs:=hc (f s) (hf s)
   exact baM hs.plane hs.hp (Classical.choose_spec hs.graph)
    hi.plane hi.hp hH (fun he=>hne (hn (hf s) (hf i) he))
  obtain⟨B₀,hB,hZ⟩:=ba3 f D i hi.hp.prime hd
  change Z₀ i*Q∈net.V j at hQ
  change Z₀ i=B₀*D (f i)^used f i at hZ
  have hvq:Z₀ i*Q≠0:=mul_ne_zero
   (Finset.prod_ne_zero_iff.mpr (fun s _=>(hc (f s) (hf s)).plane.prime.ne_zero))
   (by rintro rfl;exact hnd (dvd_zero _))
  rw[hZ,mul_assoc] at hQ hvq
  have hv':=Law.baX hr hi.plane ss.weights hi.hp (used f i)
   (ba2 ss hQ) hnd hB
  exact baQ ss hi.hp hi.time (used f i) le_rfl hj hlev hQ hvq hv'
 have hs':=sum_le_sum (s:=range k) (fun i _=>hstep i)
 rw[←Finset.mul_sum] at hs'
 have ht:=bav d 0 k
 simp only[zero_add,hk,sub_zero] at ht
 rw[ht,show d 0=(finrank Ω (net.V j):ℚ) by unfold d;rw[hz]] at hs'
 exact ad3.trans hs'
private theorem baL(x y a b:ℕ→ℕ)(h:∀i,0<y i)
  (n:ℕ)(hn:28893≤n)(j:ℕ):
  a9Q (a9R x y a b) n j=0:=by
 apply bba
 right;left
 have hy:n≤ ∑r∈range n,y r:=by
  simpa using (sum_le_sum (s:=range n) (f:=fun _=>1) (g:=y) (fun r _=>h r))
 change 28893≤(∑r∈range n,y r)*1+2*j
 omega
private theorem ba5(ss:baH net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (f:ℕ→α)(hf:∀k,f k∈I)
  {T B:ℚ}(ht:0≤T)(hb:0<B)
  (hs:∀i,t (f i)+(used f i:ℚ)/88024 ≤
   T+(∑j∈range i,(w (f j):ℚ))/(88024*B)):
  let x:=fun k=>bbh (D (f k))
  let y:=fun k=>bbi (D (f k))
  let a:=fun k=>bbf (D (f k))
  let b:=fun k=>bbg (D (f k))
  let q:=a9R x y a b
  let W:=fun i j:ℕ=>tab.scale*(T+((∑k∈range i,(w (f k):ℚ))/(88024*B)+(j:ℚ)/88024))
  (∀j,a9Q q 28893 j=0)∧Dual.val M*tab.scale*axisCap≤ mean (a9Q q) W 28893:=by
 intro x y a b q W
 have hu:Units q:=fun _=>⟨rfl,rfl⟩
 have he (i:ℕ):baB (D (f i)) q i:=
  baU (x:=x) (y:=y) (a:=a) (b:=b) (i:=i)
   (hc (f i) (hf i)).plane rfl rfl rfl rfl
 have hg:=baN hu (fun i=>⟨_,(hc (f i) (hf i)).plane.prime.ne_zero,he i⟩)
 have h0:∀j,a9Q q 28893 j=0:=
  baL x y a b (fun r=>(hc (f r) (hf r)).pos) 28893 le_rfl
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
  baP ss hc hn f hf hu he hw ho (h0 0) (fun _=>baO ss x y a b)
   hg i (mem_range.mp hi)
 apply(mul_le_mul_of_nonneg_right tab.total (show 0≤axisCap by norm_num)).trans
 rw[Finset.sum_mul]
 apply(sum_le_sum raw).trans
 exact baW hg (fun _ _ _=>
  mul_nonneg tab.pos.le (add_nonneg ht (by positivity)))
def baI(F:R):ℕ:=27*bbh F+124*bbi F
theorem baR(ss:baH net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(baI (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-1489907/88024/(∑u∈I,(baI (D u):ℚ)) ≤
   ahk.mean I (fun u=>(baI (D u):ℚ)) t:=by
 let w:=fun a=>baI (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=ahk.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=a9O I w t hw
 have ht:0≤T:=
  ahk.a9P (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age baw.avW.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=ba5 ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>bbh (D (f k))
 let y:=fun k=>bbi (D (f k))
 let a:=fun k=>bbf (D (f k))
 let b:=fun k=>bbg (D (f k))
 exact baV x y a b (fun i=>w (f i)) 28893 M T tab.scale B 1489907
  tab.pos ht hw (a9X x y a b 28893) h0 hm
theorem baY(ss:baH net G C E tab)
  (l:baC P F 1)(hp:Parent P true)(gr:bay P F H)
  (hy:0<bbi F):
  ((M:ℚ)-5469532)/100000000-1489907/88024/((27*bbh F+124*bbi F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(baI F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold baI;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   bax net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=baR (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,ahk.mean,sum_singleton,sum_singleton,
   mul_comm (baI F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
def baJ(F:R):ℕ:=81*bbh F+372*bbi F+2*bbf F
theorem baS(ss:baH net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(baJ (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-4827330/88024/(∑u∈I,(baJ (D u):ℚ)) ≤
   ahk.mean I (fun u=>(baJ (D u):ℚ)) t:=by
 let w:=fun a=>baJ (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=ahk.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=a9O I w t hw
 have ht:0≤T:=
  ahk.a9P (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age baw.avW.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=ba5 ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>bbh (D (f k))
 let y:=fun k=>bbi (D (f k))
 let a:=fun k=>bbf (D (f k))
 let b:=fun k=>bbg (D (f k))
 exact baV x y a b (fun i=>w (f i)) 28893 M T tab.scale B 4827330
  tab.pos ht hw (a9Y x y a b 28893) h0 hm
theorem baZ(ss:baH net G C E tab)
  (l:baC P F 1)(hp:Parent P true)(gr:bay P F H)
  (hy:0<bbi F):
  ((M:ℚ)-5469532)/100000000-4827330/88024/((81*bbh F+372*bbi F+2*bbf F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(baJ F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold baJ;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   bax net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=baS (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,ahk.mean,sum_singleton,sum_singleton,
   mul_comm (baJ F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
def baK(F:R):ℕ:=27*bbh F+124*bbi F+7*bbg F
theorem baT(ss:baH net G C E tab)
  (hc:∀a∈I,bax net C (A a) (D a) (t a))
  (hn:Set.InjOn A I)
  (hw:0 < ∑u∈I,(baK (D u):ℚ)):
  ((M:ℚ)-5469532)/100000000-1579715/88024/(∑u∈I,(baK (D u):ℚ)) ≤
   ahk.mean I (fun u=>(baK (D u):ℚ)) t:=by
 let w:=fun a=>baK (D a)
 let B:= ∑u∈I,(w u:ℚ)
 let T:=ahk.mean I (fun u=>(w u:ℚ)) t
 obtain⟨f,hf,hstep⟩:=a9O I w t hw
 have ht:0≤T:=
  ahk.a9P (fun _ _=>Nat.cast_nonneg _) (fun a h=>
   (show 0≤age net C (A a) by unfold age baw.avW.factor;positivity).trans
   (hc a h).time) hw
 obtain⟨h0,hm⟩:=ba5 ss hc hn f hf (w:=w) ht hw hstep
 let x:=fun k=>bbh (D (f k))
 let y:=fun k=>bbi (D (f k))
 let a:=fun k=>bbf (D (f k))
 let b:=fun k=>bbg (D (f k))
 exact baV x y a b (fun i=>w (f i)) 28893 M T tab.scale B 1579715
  tab.pos ht hw (a9Z x y a b 28893) h0 hm
theorem ba0(ss:baH net G C E tab)
  (l:baC P F 1)(hp:Parent P true)(gr:bay P F H)
  (hy:0<bbi F):
  ((M:ℚ)-5469532)/100000000-1579715/88024/((27*bbh F+124*bbi F+7*bbg F:ℕ):ℚ) ≤
   age net C P:=by
 have hw:0<(baK F:ℚ):=by
  exact Nat.cast_pos.mpr (by unfold baK;omega)
 have hc:∀a∈({P}:Finset (Ideal R)),
   bax net C (id a) F (age net C a):=by
  intro a ha
  obtain rfl:=mem_singleton.mp ha
  exact⟨hp,l,⟨H,gr⟩,hy,le_rfl⟩
 have h:=baT (A:=id) (D:=fun _=>F) (t:=age net C) ss hc
  (fun _ _ _ _ h=>h) (by simpa using hw)
 rw[sum_singleton,ahk.mean,sum_singleton,sum_singleton,
   mul_comm (baK F:ℚ),mul_div_cancel_right₀ _ hw.ne'] at h
 exact h
end ahk.Geo.ahm.Sea
end
end
