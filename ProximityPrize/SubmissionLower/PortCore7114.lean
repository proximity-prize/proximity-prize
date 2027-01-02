import ProximityPrize.SubmissionLower.LinesPhysical7112
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace ahk.Certificate.a9e.a9c.hDi
section
open ahk.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
def field:ℚ:=2130706433
def scale:ℚ:=1000000000000000
def A:ℚ:=3120000/88024
def B:ℚ:=276800/88024
def V:ℚ:=92151602049024/682029720077824
def gap:ℚ:=17/10000
def v:ℚ:=25063/1000000
def c:ℚ:=89/10*v
def rev(p:af2)(E:ℚ):=rat 200 p.hi*4*A*V*E^2/(gap*field)
def forward(E:ℚ):=gap*scale/(4*B*V*field*E^2)
def fuK(a:ℚ):=89/10*11/1158*a
def off(a:ℚ):=c*(v+1/1158)*a
def arZ(a u:ℚ):=max (fuK a/u) (c+off a/u)
def tax(u n n' H:ℚ):=35*n'+n+710000000*gap*u*H
def aav(a u n n' H:ℚ):=arZ a u*field*n+tax u n n' H
def dcu(p:af2)(E:ℚ):Prop:=
 0<E∧0<p.fuK∧0<p.goal ∧
 fuK (rev p E)*100000000≤p.fuK∧c*100000≤p.slope ∧
 off (rev p E)*100000000≤p.rel∧p.goal≤1000000*forward E∧rev p E≤1 ∧
 rat 200 p.hi*(4*B*V*E^2)≤8/1000*field*gap
instance (p:af2) (E:ℚ):Decidable (dcu p E):=by unfold dcu;infer_instance
theorem hGx:0<field:=by norm_num[field]
theorem gj8:0<scale:=by norm_num[scale]
theorem test:lMK.Test 11 3 v:=by constructor<;>norm_num[v]
theorem hGw:0<c:=by norm_num[c,v]
theorem nonneg(p:af2)(E:ℚ):0≤rev p E:=by
 unfold rev rat A V gap field
 positivity
theorem hGv(a u:ℚ)(ha:0≤a)(hu:0<u):c≤arZ a u:=
 le_trans (le_add_of_nonneg_right (div_nonneg
  (show 0≤off a by unfold off c v;positivity) hu.le)) (le_max_right ..)
variable{p:af2}{E a u n n' H N r y:ℚ}
theorem d5a(ha:0≤a)(hy:0<y)(hu:y≤u):arZ a u≤arZ a y:=by
 apply max_le_max
 · exact div_le_div_of_nonneg_left (by unfold fuK;positivity) hy hu
 exact add_le_add le_rfl (div_le_div_of_nonneg_left (by unfold off c v;positivity) hy hu)
theorem ajr(h:dcu p E)(hy:0<y):
  y^2*p.goal/max (p.fuK/100:ℚ) (10*p.slope*y+p.rel/100)*arZ (rev p E) y
   ≤ y*forward E:=by
 obtain⟨he,hp,hg,h₁,h₂,h₃,h₄,_⟩:=h
 have hp':0<(p.fuK:ℚ):=by exact_mod_cast hp
 let d:=max (p.fuK/100:ℚ) (10*p.slope*y+p.rel/100)
 have hd:0<d:=lt_of_lt_of_le (by positivity) (le_max_left ..)
 have hx:1000000*y*arZ (rev p E) y≤d:=by
  unfold arZ
  rw[mul_max_of_nonneg _ _ (by positivity:(0:ℚ)≤1000000*y)]
  apply max_le_max
  · field_simp
    linarith only[h₁]
  rw[mul_add,show(1000000*y)*(off (rev p E)/y)=1000000*off (rev p E) by field_simp]
  linarith only[h₃,mul_le_mul_of_nonneg_right h₂ hy.le]
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hf:0<forward E:=by unfold forward gap scale B V field;positivity
 have hb:=hGw.trans_le (hGv _ _ (nonneg p E) hy)
 linarith only[mul_le_mul_of_nonneg_left hx (mul_nonneg hy.le hf.le),
  mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg y) hb.le)]
theorem hGA(h:dcu p E)(hr:0<r)(hu:r+gap≤u)(hn:0≤n):
  p.limit r*(arZ (rev p E) u*field*n/scale)≤u*gap*n/(4*B*V*E^2):=by
 have hy:0<r+gap:=by unfold gap;positivity
 have he:=h.1
 have hf:0<forward E:=by unfold forward gap scale B V field;positivity
 have hz:0≤p.limit r:=by
  unfold af2.limit
  rw[show val 170000=gap by norm_num[val,rat,unit,gap]]
  have hm:0≤ max (p.fuK/100:ℚ) (10*p.slope*(r+gap)+p.rel/100):=
   le_trans (by positivity) (le_max_left _ _)
  exact div_nonneg (by positivity) hm
 have hs:p.limit r*arZ (rev p E) u≤u*forward E:=by
  apply le_trans (mul_le_mul_of_nonneg_left (d5a (nonneg p E) hy hu) hz)
  unfold af2.limit
  rw[show val 170000=gap by norm_num[val,rat,unit,gap]]
  exact(ajr h hy).trans (mul_le_mul_of_nonneg_right hu hf.le)
 have hb:0<4*B*V*E^2:=by unfold B V;positivity
 calc
  _=p.limit r*arZ (rev p E) u*(field*n/scale):=by ring
  _≤u*forward E*(field*n/scale):=mul_le_mul_of_nonneg_right hs
   (div_nonneg (mul_nonneg hGx.le hn) gj8.le)
  _=_:=by
   unfold forward
   have:=hGx
   have:=gj8
   have hB:0<B:=by norm_num[B]
   have hV:0<V:=by norm_num[V]
   field_simp
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 31000
structure hGu(a u n n' H:ℚ):Prop where
 pos:0≤a
 low:a≤1
 time:171/20000≤u
 degree:0<n
 reverse:0≤n'
 height:0≤H
 cap:u*n'≤a*field
variable{a u n n' H N m j δ:ℚ}
theorem hGu.akE(h:hGu a u n n' H):0<u:=by linarith only[h.time]
theorem hGu.ajE(h:hGu a u n n' H):(51531/5)*H≤710000000*gap*u*H:=by
 apply mul_le_mul_of_nonneg_right _ h.height
 unfold gap
 linarith only[h.time]
theorem hGu.main(h:hGu a u n n' H):0≤arZ a u*field*n:=
 mul_nonneg (mul_nonneg (hGw.le.trans (hGv _ _ h.pos h.akE)) hGx.le) h.degree.le
theorem hGu.value(h:hGu a u n n' H):(51531/5)*H≤aav a u n n' H:=by
 unfold aav tax
 linarith only[h.main,h.ajE,h.reverse,h.degree]
theorem hGu.seed(h:hGu a u n n' H):field*3*n/1158+n'≤aav a u n n' H:=by
 have hf:3/1158≤arZ a u:=le_trans (by norm_num[c,v]) (hGv _ _ h.pos h.akE)
 have hg:=mul_le_mul_of_nonneg_right hf (mul_nonneg hGx.le h.degree.le)
 unfold aav tax
 linarith only[hg,h.reverse,h.degree,h.ajE,h.height]
theorem hGu.small(h:hGu a u n n' H)(he:field*n≤n'):n≤1158:=by
 have hr:=(mul_le_mul_of_nonneg_left he h.akE.le).trans
  (h.cap.trans (mul_le_mul_of_nonneg_right h.low hGx.le))
 have hx:=mul_le_mul_of_nonneg_right h.time (mul_nonneg hGx.le h.degree.le)
 unfold field at hr hx
 linarith only[hr,hx]
theorem hGu.rectangle(h:hGu a u n n' H):
  89/10*(11*n*n'/1158+1158*H)≤aav a u n n' H:=by
 have h₀:89/10*11*n'/1158≤arZ a u*field:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hGx.le)
  rw[div_mul_eq_mul_div _ u field]
  apply(le_div_iff₀ h.akE).mpr
  unfold fuK
  linarith only[h.cap,mul_nonneg h.pos hGx.le]
 unfold aav tax
 linarith only[mul_le_mul_of_nonneg_right h₀ h.degree.le,h.ajE,h.reverse,h.height,h.degree]
theorem hGu.rUM(h:hGu a u n n' H)(ha:1≤ m)(hj:1≤j)
  (hn:lMK.atF 11 v 1158 n m j)
  (hd:δ*n≤(m*j+m+j)*(m*n'+j*H)):
  j*δ≤(v+1/1158)*v*n*n'+v*(1158/11)*n'+(5/2)*v*(1158/11)^2*H:=by
 have hv:=test.pos
 have h₀:0≤ m:=by linarith only[ha]
 have h₁:0≤j:=by linarith only[hj]
 have h₂:m*j+m≤(v+1/1158)*n:=by linarith only[hn.area,hn.horizontal]
 have h₃:j≤1158/11:=by linarith only[hn.vertical]
 have h₄:m*j+m+j≤(5/2)*v*n:=by
  have hx:=hn.horizontal
  have hu:=hn.area
  unfold v at hu ⊢
  linarith only[hx,hu,mul_le_mul_of_nonneg_right ha h₁,h.degree]
 have h₅:=mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
  (mul_nonneg (by positivity) h.degree.le)
 have h₆:=mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
 have h₇:=mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
  (mul_nonneg (by positivity) h.degree.le)
 apply le_of_mul_le_mul_right _ h.degree
 linarith only[mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
  mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]
theorem hGu.relation(h:hGu a u n n' H)(ha:1≤ m)(hj:1≤j)
  (hn:lMK.atF 11 v 1158 n m j)
  (hd:δ*n≤(m*j+m+j)*(m*n'+j*H)):
  89/10*j*(field*m+δ)+j≤aav a u n n' H:=by
 have h₀:=h.rUM ha hj hn hd
 have h₁:=mul_le_mul_of_nonneg_left hn.area hGx.le
 have h₂:off a/u*field≥c*(v+1/1158)*n':=by
  rw[ge_iff_le,div_mul_eq_mul_div]
  apply(le_div_iff₀ h.akE).mpr
  have hx:0≤c*(v+1/1158):=by norm_num[c,v]
  unfold off
  linarith only[mul_le_mul_of_nonneg_left h.cap hx]
 have h₃:j≤n:=by
  have h₄:=mul_le_mul_of_nonneg_right ha (show 0≤j by linarith only[hj])
  have h₅:=mul_le_mul_of_nonneg_right test.small.le h.degree.le
  linarith only[h₄,h₅,hn.area,h.degree]
 have h₄:=mul_le_mul_of_nonneg_right
  (show c+off a/u≤arZ a u from le_max_right ..) (mul_nonneg hGx.le h.degree.le)
 have h₅:=mul_le_mul_of_nonneg_right h₂ h.degree.le
 unfold c at h₄ h₅
 unfold v at h₀ h₁ h₄ h₅
 unfold aav tax
 linarith only[h₀,h₁,h₃,h₄,h₅,h.ajE,h.height,h.reverse]
theorem hGu.lift(h:hGu a u n n' H){n₁:ℚ}(hp:0<n₁)(hle:n₁≤n):
  hGu a u n₁ n' H∧aav a u n₁ n' H≤aav a u n n' H:=by
 refine⟨{h with degree:=hp},?_⟩
 have ht:=mul_le_mul_of_nonneg_left hle
  (mul_nonneg (hGw.le.trans (hGv _ _ h.pos h.akE)) hGx.le)
 unfold aav tax
 linarith only[ht,hle]
end
section
open ahk.Dual (val)
variable{p:af2}{E u n n' H N r:ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000
theorem dcu.hGy(h:dcu p E)(hu:171/20000≤u)
  (hn:0<n)(hr:0≤n')(hh:0≤H)
  (hq:u*gap*(n/(4*B*V*E^2))≤rat 200 p.hi)
  (hq':u*gap*(n'/(4*A*V*E^2))≤rat 200 p.hi):
  n<field∧hGu (rev p E) u n n' H:=by
 obtain⟨he,_,_,_,_,_,_,ha,hf⟩:=h
 have bg:0<4*B*V*E^2:=by unfold B V;positivity
 have ag:0<4*A*V*E^2:=by unfold A V;positivity
 rw[←mul_div_assoc,div_le_iff₀ bg] at hq
 rw[←mul_div_assoc,div_le_iff₀ ag] at hq'
 refine⟨?_,nonneg p E,ha,hu,hn,hr,hh,?_⟩
 · have hl:=hq.trans hf
   unfold gap at hl
   linarith only[hl,mul_le_mul_of_nonneg_right hu hn.le,hGx]
 have hg:0<gap:=by norm_num[gap]
 unfold rev
 rw[div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg hGx)]
 linarith only[mul_le_mul_of_nonneg_right hq' hGx.le]
theorem dcu.aQI(h:dcu p E)(hr:0<r)(hu:r+gap≤u)(hn:0≤n)
  (hb:N≤aav (rev p E) u n n' H):
  p.limit r*((N-tax u n n' H)/scale)≤u*gap*(n/(4*B*V*E^2)):=by
 have hz:0≤p.limit r:=by
  unfold af2.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 rw[←mul_div_assoc (u*gap) n]
 apply le_trans _ (hGA h hr hu hn)
 apply mul_le_mul_of_nonneg_left _ hz
 exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hb) gj8.le
end
section
open Polynomial Module lMK
open scoped Polynomial.Bivariate
variable(k:Type*){E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
set_option maxHeartbeats 2500000
structure dQH(α β:E) (n' H N:ℚ):Prop where
 generate:Algebra.adjoin k ({α,β}:Set E)= ⊤
 small:finrank k E≤1158→N≤(51531/5)*H
 value:∀F:k[X][Y],Prime F→aevalAeval α β F=0→horizontal F=0 →
  0<F.natDegree→F.natDegree≤1158→N≤(51531/5)*H
 span:let A:=dQP 11 (finrank k E) 1158
  support k α β A 1158= ⊤ → N≤89/10*(A*n'+1158*H)
 seed:∀F:k[X][Y],Prime F→aevalAeval α β F=0→F.natDegree=0 →
  N≤field*horizontal F+n'∨n'=field*finrank k E
 relation:∀F:k[X][Y],Prime F→aevalAeval α β F=0 →
  0<F.natDegree→0<horizontal F →
  atF 11 v 1158 (finrank k E) (horizontal F) F.natDegree →
  finrank k (qrl k α β (horizontal F) F.natDegree).range =
   horizontal F*F.natDegree+horizontal F+F.natDegree →
  ∃δ:ℚ,δ*finrank k E ≤
   ((horizontal F:ℚ)*F.natDegree+horizontal F+F.natDegree)*
    ((horizontal F:ℚ)*n'+(F.natDegree:ℚ)*H) ∧
   N≤89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable{k}{α β:E}{n' H N u a:ℚ}
theorem dQH.bound(h:dQH k α β n' H N)
  (hc:hGu a u (finrank k E) n' H):N≤aav a u (finrank k E) n' H:=by
 rcases test.alternative (by decide:(0:ℕ)<1158) h.generate with h₀|⟨F,hp,hf,h₀⟩
 · apply le_trans _ hc.rectangle
   have hh:=h.span h₀
   have hl:(dQP 11 (finrank k E) 1158:ℚ)≤11*finrank k E/1158:=by
    unfold dQP
    push_cast
    exact Nat.floor_le (by positivity)
   linarith only[hh,mul_le_mul_of_nonneg_right hl hc.reverse]
 rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
 · rcases h.seed F hp hf hz with he|he
   · apply le_trans _ hc.seed
     push_cast at ha
     linarith only[he,mul_le_mul_of_nonneg_left ha hGx.le]
   · apply le_trans _ hc.value
     exact h.small (by exact_mod_cast hc.small he.ge)
 rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
 · apply le_trans _ hc.value
   apply h.value F hp hf hz hj
   have hh:(F.natDegree:ℚ)≤1158:=by
    have hv:=hn.vertical
    push_cast at hv
    linarith only[hv]
   exact_mod_cast hh
 obtain⟨δ,hd,he⟩:=h.relation F hp hf hj ha hn hr
 exact he.trans (hc.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd)
end
end ahk.Certificate.a9e.a9c.hDi
end
namespace ahk.Certificate.a9e.a9c
def nbS(p:f8P)(i:Bin)(b:Scheme)(E:ℚ):Prop:=
 p.ag9.law.hi=i.hi∧p.ag9.rate=b∧p.stop=i.stop∧p.gak=true ∧
 aEj p.ag9.dQN∧p.indexed=true∧hDi.dcu p.ag9.law E∧dQJ p
end ahk.Certificate.a9e.a9c
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw.baA abk.Geometry ahk.avW
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.aae (Rectangle)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
structure hGC(J:Ideal R) (G:a5j) (w:K) (Γ:Finset K):Prop where
 prime:J.IsPrime
 size:dim J=1
 seed:gdy J 3
 value:gdy J 0
 reverse:gdy J 4
 small:gdJ J<bb9
 afs:On G w J Γ
 input:∃t h,gc8 G w t h∧1097≤h∧h≤5588∧Γ⊆t
theorem hGC.nonnegative(h:hGC J G w Γ):
  0≤hGH J∧0≤hGL J:=by
 constructor
 · exact div_nonneg (gdM (l:=[«Y»])
    (by simpa [hEW] using (show amg «Y» from fyC ..)) h.size.le) (by norm_num)
 · exact gdM (l:=[T]) (by simpa[hEW] using (show amg T from fyC ..)) h.size.le
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem hGC.nkG(h:hGC J G w Γ)(hf:Fibre J f)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1159):
  (Γ.card:ℚ)≤(51531/5)*hGH J:=by
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 exact hf.m6I h.size.le h.value h.afs p hl hh hΓ h.small hs
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
theorem hGC.d5m(h:hGC J G w Γ)(hf:Fibre J f)
  (hy:e y=f (MvPolynomial.X 0))(hs:finrank (Generic 1) F≤1158):
  (Γ.card:ℚ)≤(51531/5)*hGH J:=by
 apply h.nkG hf
 rw[←hy,minpoly.algHom_eq _ e.injective]
 exact(minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem hGC.qrr(h:hGC J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hs:lMK.support (Generic 1) x y (lMK.dQP 11 (finrank (Generic 1) F) 1158) 1158= ⊤):
  let b:=lMK.dQP 11 (finrank (Generic 1) F) 1158
  (Γ.card:ℚ)≤89/10*(b*hGL J+1158*hGH J):=by
 intro b
 obtain⟨h₀,h₁⟩:=h.nonnegative
 have hb:0≤(b:ℚ)*hGL J:=mul_nonneg (Nat.cast_nonneg _) h₁
 by_cases he:b=0
 · have hn:=Certificate.a9e.a9c.hDi.test.cap (J:=1158) (by decide) (finrank (Generic 1) F)
   change _≤((b:ℚ)+2)*_ at hn
   rw[he] at hn
   have hh:(finrank (Generic 1) F:ℚ)≤1158:=by norm_num at hn;linarith only[hn]
   linarith only[h.d5m hf hy (by exact_mod_cast hh),hb]
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have hh':=qrs e hs
 rw[hx,hy] at hh'
 have hh'':=hf.m6E h.size.le h.value h.reverse h.afs p hl hh hΓ h.small
  (Nat.pos_of_ne_zero he) hh'
 linarith only[hh'',qrz h.size.le,hb,h₀]
end
section
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
open scoped Polynomial.Bivariate
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem hGC.delta(h:hGC J G w Γ)(hf:Fibre J f)
  {P:Polynomial (Polynomial (Generic 1))}{a j:ℕ}(hP:P≠0)
  (hg:ahk.lMK.aAv P a j)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  (hr:finrank (Generic 1) (qrl (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
   a*j+a+j):
  ∃(t:Generic 1) (Q: ↥(shape a j)→ Polynomial Ω) (δ:ℕ),t≠0 ∧
   (∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample a j 0 0 P i) ∧
   (∀i,(Q i).natDegree≤δ) ∧
   (δ:ℚ)*finrank (Generic 1) E≤((a:ℚ)*j+a+j)*((a:ℚ)*hGL J+j*hGH J):=by
 let:CharP (Generic 1) bb9:=qro 1
 have hn:=h.small
 rw[hf.degree] at hn
 let:Algebra.IsSeparable (Generic 1) E:=qrn (p:=bb9) (by exact_mod_cast hn)
 have dIw:Descent.Fractions Ω (Generic 1) (parameter (label w)):=by
  exact kuE (E:=Generic 1) (label w)
 obtain⟨m,hm,hm'⟩:=hf.qrq h.size.le a j
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=hm.equation (trans (label w)) dIw hP hg hz hr
  (qrt f w a j)
 refine⟨t,Q,δ,ht,hQ,hb,?_⟩
 exact le_trans (by exact_mod_cast hh)
  (mul_le_mul_of_nonneg_left hm' (show 0≤(a:ℚ)*j+a+j by positivity))
end
section
open Module baw.baA abk.Geometry Polynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
open scoped Polynomial.Bivariate
open a6J.a6M (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
variable{a u:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem hGC.dHd(h:hGC J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hg:Algebra.adjoin (Generic 1) ({x,y}:Set F)= ⊤)
  (hd:hGL J<(bb9:ℚ)*gdJ J)
  (hr:qrj (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (hGL J) (hGH J) Γ.card):
  Certificate.a9e.a9c.hDi.dQH (Generic 1) x y (hGL J) (hGH J) Γ.card:=by
 refine⟨hg,h.d5m hf hy,?_,h.qrr hf hx hy,?_,?_⟩
 · intro P hp he hz _ hle
   apply h.nkG hf
   rw[←hy,minpoly.algHom_eq _ e.injective]
   exact(Pair.dOj hp.ne_zero he hz).trans (hle.trans (by decide))
 · intro P hp he hz
   left
   have hl:=(hf.qrw h.size.le h.afs).resolve_right (not_le.mpr hd)
   have ha:(minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree≤horizontal P:=by
    rw[←qrk f w,←hx,minpoly.algHom_eq _ e.injective]
    exact Pair.qrv hp.ne_zero he hz
   have ha':((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:ℚ)≤horizontal P:=
    Nat.cast_le.mpr ha
   change (Γ.card:ℚ)≤hGL J+aae.p*_ at hl
   change (Γ.card:ℚ)≤aae.p*horizontal P+hGL J
   linarith only[hl,mul_le_mul_of_nonneg_left ha' aae.p_pos.le]
 · intro P hp he hj ha hn hg
   have hj':P.natDegree≤111:=by
    have ht:=hn.vertical
    have hu:(P.natDegree:ℚ)<112:=by linarith only[ht]
    exact Nat.le_of_lt_succ (by exact_mod_cast hu)
   rw[←hx,←hy] at hr
   obtain⟨δ,hδ,h₁,h₂⟩:=hr P hp (by rw[←Pair.qrm e,he,map_zero]) hj hj' ha
    (by rw[Pair.qrp e];exact hg)
   have hm:finrank (Generic 1) F≤finrank (Generic 1) E:=
    LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
   exact⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem hGC.bound(h:hGC J G w Γ)(hf:Fibre J f)
  (hc:Certificate.a9e.a9c.hDi.hGu a u (gdJ J) (hGL J) (hGH J))
  (hr:qrj (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (hGL J) (hGH J) Γ.card):
  (Γ.card:ℚ)≤Certificate.a9e.a9c.hDi.aav a u (gdJ J) (hGL J) (hGH J):=by
 rcases lt_or_ge (hGL J) ((bb9:ℚ)*gdJ J) with hd|hd
 · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   intro F _ _ _ e x y hx hy hg
   have hm:(finrank (Generic 1) F:ℚ)≤gdJ J:=by
    rw[hf.degree]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
     (f:=e.toLinearMap) e.injective)
   obtain⟨hsmall,hbill⟩:=hc.lift (Nat.cast_pos.mpr finrank_pos) hm
   exact((h.dHd hf hx hy hg hd hr).bound hsmall).trans hbill
 · have hn:(finrank (Generic 1) E:ℚ)≤1158:=by
    rw[←hf.degree]
    exact hc.small hd
   exact(h.d5m hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
    (by exact_mod_cast hn)).trans hc.value
end
section
open Module baw.baA abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open lMK
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem hGC.relation(h:hGC J G w Γ)(hf:Fibre J f):
  qrj (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (hGL J) (hGH J) Γ.card:=by
 intro P hP hz hj hj' ha hr
 have hg:ahk.lMK.aAv P (horizontal P) P.natDegree:=⟨le_rfl,le_rfl⟩
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=h.delta hf hP.ne_zero hg hz hr
 refine⟨δ,Nat.cast_nonneg _,hh,?_⟩
 have hn:=qry bb9 hg hP hj ht hQ
 have hm:=hf.bk3 P hg hz hQ
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have he:1≤bb9*horizontal P+δ:=
  le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
 have hv:=p.m6U hl hh hΓ hn (qrx _ hb) he hj (hj'.trans (by decide))
  (fun z hz=>(qru w z Q G).symm.trans (h.afs z hz _ hm))
 rw[Nat.cast_add,Nat.cast_mul,show(bb9:ℚ)=aae.p by norm_num[bb9,aae.p]] at hv
 exact hv
theorem hGC.hGE(h:hGC J G w Γ){a u:ℚ}
  (hc:Certificate.a9e.a9c.hDi.hGu a u (gdJ J) (hGL J) (hGH J)):
  (Γ.card:ℚ)≤Certificate.a9e.a9c.hDi.aav a u (gdJ J) (hGL J) (hGH J):=by
 apply gd4 h.prime h.size h.seed
 intro E _ _ _ _ _ f hf
 exact h.bound hf hc (h.relation hf)
end
end ahk.Geo
end
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Geo baw.baA abk.Geometry Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{E:ℚ}
variable{M G C f:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ r:ℚ}
theorem Children.qqM{ls:List Bin}(c:Children N C i j)
  (s:idp N G C E L f ls i j):
  max (c.due hHf E) (c.due idy E)<rat 200 i.hi:=by
 apply max_lt
 · exact s.hFQ.cfa (Or.inl rfl) s.hFy.left s.hFy.weights s.hFy.scale
    c.separate c.valid c.d5e c.nonneg c.stop
 exact s.hFQ.cfa (Or.inr rfl) s.hFy.right s.hFy.weights s.hFy.scale
  c.separate c.valid c.d5e c.nonneg c.stop
namespace hDi
def due(P:Projection)(E τ:ℚ)(J:Ideal R):=
 P.cfa E (value 170000) τ J 0
def charge(J:Ideal R)(τ:ℚ):=tax (τ+gap) (gdJ J) (hGL J) (hGH J)
def gxr(J:Ideal R)(τ:ℚ)(Γ:Finset K):=
 max 0 (((Γ.card:ℚ)-charge J τ)/scale)
theorem hGB:value 170000=gap:=by norm_num[value,rat,gap]
theorem regular(hr:dcu p.ag9.law E)(hp:gc8 g w t h)
  (lo:1097≤h)(hi:h≤5588)(hg:Γ⊆t)
  (hl:Line J)(hon:On g w J Γ)(ht:value 900000≤τ+value 215000)
  (hf:due hHf E τ J≤rat 200 p.ag9.law.hi)
  (hb:due idy E τ J≤rat 200 p.ag9.law.hi)
  (hr₀:0<r)(hr₁:r≤τ):
  p.ag9.law.limit r*gxr J τ Γ≤due hHf E τ J:=by
 have hu:171/20000≤τ+gap:=by
  norm_num[value,rat] at ht
  unfold gap
  linarith only[ht]
 have hn:0<gdJ J:=lt_of_lt_of_le (by norm_num) (hGK hl.prime hl.size hl.seed)
 have hn':0≤hGL J:=gdM (l:=[T]) (by simpa[hEW] using hGD) hl.size.le
 unfold due at hf hb ⊢
 rw[hGB] at hf hb ⊢
 change (τ+gap)*gap*(gdJ J/(4*B*V*E^2))≤_ at hf
 change (τ+gap)*gap*(hGL J/(4*A*V*E^2))≤_ at hb
 change _≤(τ+gap)*gap*(gdJ J/(4*B*V*E^2))
 obtain⟨hs,hc⟩:=hr.hGy hu hn hn' (hGJ hl.size.le) hf hb
 have small:gdJ J<bb9:=by norm_num[bb9,field] at hs ⊢;exact hs
 have hmarked:hGC J g w Γ:=⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
  small,hon,t,h,hp,lo,hi,hg⟩
 have hbill:=hmarked.hGE hc
 unfold gxr charge
 rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (gdJ J) (hGL J) (hGH J))/scale) 0 with hz|hz
 · rw[max_eq_left hz,mul_zero]
   have hh:0<τ+gap:=hc.akE
   have he:=hr.1
   have hg':0<gap:=by norm_num[gap]
   have hd:0<4*B*V*E^2:=by unfold B V;positivity
   positivity
 rw[max_eq_right hz]
 exact hr.aQI hr₀ (add_le_add_left hr₁ _) hn.le hbill
def hD4(g:a5j)(w:K)(t:Finset K)(N:Net Ω (Fin 5))(C:ℕ)
  (i j:Bin)(E:ℚ)(p:f8P):Prop:=
 ∀(c:Children N C i j) (J:Ideal R),J∈c.nodes→c.dim J=0 →
  ∀Γ⊆t,On g w J Γ→value 900000≤c.hEc J+value 215000 →
  ∀r,0<r→ r≤c.hEc J →
  p.ag9.law.limit r*gxr J (c.hEc J) Γ≤due hHf E (c.hEc J) J
theorem hEe{ls:List Bin}(hp:gc8 g w t h)(lo:1097≤h)(hi:h≤5588)
  (s:idp N G C E L f ls i j)(hh:p.ag9.law.hi=i.hi)(hr:dcu p.ag9.law E):
  hD4 g w t N C i j E p:=by
 intro c J hj hd Γ hg hon ht r hr₀ hr₁
 have hc:=c.valid J hj
 rw[hd] at hc
 have hl:Line J:=(hc.resolve_right (by simp)).2
 have bound (P:Projection) (hq:c.due P E<rat 200 i.hi):
   due P E (c.hEc J) J≤rat 200 p.ag9.law.hi:=by
  rw[hh]
  unfold due
  apply le_trans _ hq.le
  unfold Children.due
  have hnn (a) (ha:a∈c.nodes):=
   P.hFR hr.1 (show 0≤value 170000 by norm_num[value,rat]) (c.nonneg a ha) (c.valid a ha)
  have hy:=single_le_sum hnn hj
  rw[hd] at hy
  exact hy
 obtain⟨hf,hb⟩:=max_lt_iff.mp (c.qqM s)
 exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁
theorem hEN(hp:gc8 g w t h)(lo:1097≤h)(hi:h≤5588)
  (s:idp N G C E L f (f8Q.aQ9 laneNo) i j)(fit:nbS p i base E):
  hD4 g w t N C i j E p:=by
 obtain⟨hh,_,_,_,_,_,hr,_⟩:=fit
 exact hEe hp lo hi s hh hr
end hDi
end ahk.Certificate.a9e.a9c
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
/-- A uniform jet bound on each of the two finite height bands. -/
def hEw(h:ℕ):ℕ:=if h≤1336 then 11186 else if h≤1861 then 11712 else 15488
theorem n9T{a b:ℕ}(h:a≤b):hEw a≤hEw b:=by
 unfold hEw
 split_ifs<;>omega
def hEy(h:ℕ):ℕ:=
 if h≤1336 then 30996 else if h≤1861 then 31618 else 35534
theorem n9U{a b:ℕ}(h:a≤b):hEy a≤hEy b:=by
 unfold hEy
 split_ifs<;>omega
theorem qqY(h:ℕ):hEw h≤hEy h:=by
 unfold hEw hEy
 split_ifs<;>omega
theorem qqX{h d w v:ℕ}(hh:h≤5588)
  (hv:647*v≤645*((9832+h)*d+121239*w+bd8.bd9.bec (d-w))+646)
  (he:18720360<v)(hx:hEw h*d+122185*w<v):
  v≤26000000∧v≤hEw h*d+122185*w+38000:=by
 unfold hEw at hx ⊢
 unfold bd8.bd9.bec at hv
 split_ifs at hx ⊢
 · have hu:=Nat.mul_le_mul_right d (show 9832+h≤11168 by omega)
   split at hv<;>omega
 · have hu:=Nat.mul_le_mul_right d (show 9832+h≤11693 by omega)
   split at hv<;>omega
 have hu:=Nat.mul_le_mul_right d (show 9832+h≤15420 by omega)
 split at hv<;>omega
noncomputable section
namespace ahk.Certificate.a9e.a9c.hEk
open ahk.Dual
open ahk.aae (p scale p_pos gj8)
set_option maxHeartbeats 2150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
def norm(E:ℚ):=4*hDi.B*hDi.V*E
theorem norm_pos{E:ℚ}(h:0<E):0<norm E:=by unfold norm hDi.B hDi.V;positivity
theorem hEi:0<hDi.B:=by norm_num[hDi.B]
structure Frame(P:Phase) (E:ℚ):Prop where
 positive:0<E
 ga9:val 101000000*(E+2)≤val P.C
 side:val P.s≤hDi.V*E
 base:P.base*p*norm E≤ scale
 axis:val P.axis*norm E≤1
 bound:P.L≤72936
 slope:E≤18
def poz(P:Phase)(E:ℚ):Prop:=
 0<E∧val 101000000*(E+2)≤val P.C∧val P.s≤hDi.V*E ∧
  P.base*p*norm E≤ scale∧val P.axis*norm E≤1∧P.L≤72936∧E≤18
instance (P:Phase) (E:ℚ):Decidable (poz P E):=by unfold poz;infer_instance
theorem frame{P:Phase}{E:ℚ}(h:poz P E):Frame P E:=by
 rcases h with ⟨a,b,c,d,e,f,g⟩;exact⟨a,b,c,d,e,f,g⟩
abbrev Card:=ahk.Dual.avX
def Card.mass(C:Card):=C.H+hDi.B*C.n
def Card.q(C:Card)(E t:ℚ):=(t-val 215000)*(Card.mass C)/norm E
def Card.Cartesian(C:Card)(P:Phase)(E t:ℚ):=
 C.Span P (val 101000000*((E+2)/(t-val 215000))) ∧
 ((E+2)/(t-val 215000)≤600→ C.Span P ((E+2)/(t-val 215000)))
def Card.qqK(C:Card)(P:Phase)(d cap:ℚ):=
 ∀x≥0,x*d≤a5d (P.L*d)→x*(8*cap)≤1→x*C.N*scale≤p*(Card.mass C)
variable{P:Phase}{C:Card}{E r d d' cap:ℚ}{z:Entry}
theorem aNJ(ha:gaV z r):0<z.t-val 215000:=ha.2.1.trans_le ha.2.2
theorem hEv(C:Card):C.H≤(Card.mass C):=
 le_add_of_nonneg_right (mul_nonneg hEi.le C.degree)
theorem hEC(C:Card):0≤(Card.mass C):=C.height.trans (hEv C)
theorem charge(h:C.Span P d)(hd:0<d):Card.qqK C P d cap:=by
 intro x _ hx _
 unfold ahk.Dual.avX.Span at h
 apply le_of_mul_le_mul_right _ hd
 linarith only[h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.afs gj8.le),
  mul_le_mul_of_nonneg_left (hEv C) (mul_nonneg hd.le p_pos.le)]
theorem Card.qqP(h:C.N*scale≤8*cap*p*(Card.mass C)):
  Card.qqK C P d cap:=by
 intro x hx _ hk
 linarith only[mul_le_mul_of_nonneg_left h hx,
  mul_le_mul_of_nonneg_right hk (mul_nonneg p_pos.le (hEC C))]
theorem rate{y:ℚ}(hf:Frame P E)(ha:gaV z r)
  (hy:y*C.N*scale≤P.base*r*p*(Card.mass C)):y*C.N≤Card.q C E z.t:=by
 apply(le_div_iff₀ (norm_pos hf.positive)).mpr
 apply le_of_mul_le_mul_right _ gj8
 have ht:=mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg (hEC C) gj8.le)
 have hb:=mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le (hEC C))
 linarith only[mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem hEz(hf:Frame P E)(ha:gaV z r)
  (hd:0<d)(h:C.Span P d):P.line r d*C.N≤Card.q C E z.t:=by
 apply rate hf ha
 unfold Phase.line
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hr:=mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
 linarith only[mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left (hEv C)
  (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.hEm(hf:Frame P E):0<val P.C:=by
 apply lt_of_lt_of_le _ hf.ga9
 exact mul_pos (val_pos (by decide)) (by linarith only[hf.positive])
theorem Card.Cartesian.bound(h:Card.Cartesian C P E z.t)(hf:Frame P E)
  (ha:gaV z r):P.ga9 r*C.N≤Card.q C E z.t:=by
 unfold Phase.ga9 Phase.hEl
 split
 · rename_i ht
   have h₀:=hf.ga9
   rw[show val 101000000=101/100 by norm_num[val,unit,Certificate.rat]] at h₀
   have h₁:100*P.C≤101*P.narrow:=by unfold Phase.narrow;omega
   have h₂:=val_le.mpr h₁
   rw[gcp,gcp] at h₂
   norm_num at h₂
   have hv:E+2≤val P.narrow:=by linarith only[h₀,h₂]
   have hpos:0<val P.narrow:=by linarith only[hv,hf.positive]
   have hc:(E+2)/(z.t-val 215000)≤600:=by
    apply(div_le_iff₀ (aNJ ha)).mpr
    norm_num at ht
    linarith only[hv,ht,ha.2.2]
   apply hEz hf ha (div_pos hpos ha.2.1)
   exact ahk.Dual.avX.Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
 · apply hEz hf ha (div_pos hf.hEm ha.2.1)
   apply ahk.Dual.avX.Span.mono h.1
   rw[←mul_div_assoc]
   exact div_le_div₀ hf.hEm.le hf.ga9 ha.2.1 ha.2.2
theorem Card.qqK.bound(h:Card.qqK C P d cap)(hf:Frame P E)
  (ha:gaV z r)(hd:0<d)(hc:0<cap):
  P.direct r d cap*C.N≤Card.q C E z.t:=by
 have hr:=ha.2.1
 have ht:=P.hEu hr.le hd.le hc.le
 have h₀:=(min_le_left (P.line r d) (P.base*r/(8*cap)))
 have h₁:=(min_le_right (P.line r d) (P.base*r/(8*cap)))
 change P.direct r d cap≤_ at h₀ h₁
 apply rate hf ha
 rcases Nat.eq_zero_or_pos P.base with hz|hp
 · have hy:P.direct r d cap≤0:=by simpa[hz] using h₁
   rw[le_antisymm hy ht,hz]
   simp
 have he:=mul_pos (Nat.cast_pos (α:=ℚ) |>.mpr hp) hr
 have hb:=h (P.direct r d cap/(P.base*r)) (div_nonneg ht he.le)
  (by
   rw[div_mul_eq_mul_div]
   apply(div_le_iff₀ he).mpr
   linarith only[(le_div_iff₀ hd).mp h₀])
  (by
   rw[div_mul_eq_mul_div]
   apply(div_le_iff₀ he).mpr
   linarith only[(le_div_iff₀ (by positivity:(0:ℚ)<8*cap)).mp h₁])
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
 linarith only[(div_le_iff₀ he).mp hb]
end ahk.Certificate.a9e.a9c.hEk
end
namespace ahk.Dual
/-- A short range beside the transition can use the ceiling before rounding up. -/
def qqJ(v x:ℚ):Prop:=
 v≤ max 18720360 x∨v≤26000000∧v≤x+38000
end ahk.Dual
namespace bd8.bd9
open bd8.dTf (dTg)
open ahk.Dual (qqJ)
theorem dTj{s:dTg}(hs:s.2.1≤ s.1){h:ℕ}(hl:1097≤h)(hh:h≤5588)
  {x:ℚ}(hx:(hEw h:ℚ)*s.1+122185*s.2.1≤x):
  qqJ (dTi 178276 (131071+h) s:ℚ) x:=by
 let v:=dTi 178276 (131071+h) s
 have heq:(131071+h-121239)*(s.1-s.2.1)+bec (s.1-s.2.1)+(131071+h)*s.2.1 =
   (9832+h)*s.1+121239*s.2.1+bec (s.1-s.2.1):=by
  rw[show 131071+h-121239=9832+h by omega]
  nlinarith only[congrArg (fun x=>(9832+h)*x) (Nat.sub_add_cancel hs)]
 have hz:=(qq7 (T:=178276) (k:=131071+h) (s:=s)).trans_eq heq
 have hv:647*v≤645*((9832+h)*s.1+121239*s.2.1+bec (s.1-s.2.1))+646:=by
  have:=qqO 178276 (131071+h) s
  unfold v
  omega
 rcases le_or_gt v 18720360 with he|he
 · exact Or.inl (le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360))
 rcases le_or_gt v (hEw h*s.1+122185*s.2.1) with hl'|hl'
 · have hq:(v:ℚ)≤(hEw h:ℚ)*s.1+122185*s.2.1:=by exact_mod_cast hl'
   exact Or.inl (le_max_of_le_right (hq.trans hx))
 obtain⟨hu,hk⟩:=qqX (d:=s.1) (w:=s.2.1) hh hv he hl'
 have hq:(v:ℚ)≤(hEw h:ℚ)*s.1+122185*s.2.1+38000:=by exact_mod_cast hk
 right
 change (v:ℚ)≤26000000∧(v:ℚ)≤x+38000
 exact⟨by exact_mod_cast hu,by linarith only[hq,hx]⟩
theorem qq0{d w h:ℕ}(hw:w≤d)(hh:h≤5588)
  {x:ℚ}(hx:((hEw h:ℚ)+513)*d+59370*w≤x):
  qqJ (dTi 178276 (131071+h) (d,w,0,w):ℚ) x:=by
 let v:=dTi 178276 (131071+h) (d,w,0,w)
 by_cases he:v≤18720360
 · exact Or.inl (le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360))
 left
 apply le_max_of_le_right
 have hv:(18720360:ℚ)<v:=by exact_mod_cast Nat.lt_of_not_le he
 have hc:gf4 178276 (131071+h) (d,w,0,w)≤(9832+h)*d+57037*w+(732062+h):=by
  refine(gg5 (T:=178276) (k:=131071+h) (s:=(d,w,0,w))).trans ?_
  dsimp only
  rw[Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,
   show 131071+h-121239=9832+h by omega,
   show 131071+h+178276-2*121239=66869+h by omega]
  nlinarith only[gg3 (d-w),congrArg (fun n=>(9832+h)*n) (Nat.sub_add_cancel hw)]
 have hv':647*v≤645*gf4 178276 (131071+h) (d,w,0,w)+646:=
  qqO 178276 (131071+h) (d,w,0,w)
 change (v:ℚ)≤x
 have hd:=Nat.cast_nonneg (α:=ℚ) d
 have hw':=Nat.cast_nonneg (α:=ℚ) w
 unfold hEw at hx
 split at hx
 · have hm:=Nat.mul_le_mul_right d (show 9832+h≤11168 by omega)
   have hq:647*(v:ℚ)≤645*(11168*d+57037*w+733398)+646:=by
    exact_mod_cast (show 647*v≤645*(11168*d+57037*w+733398)+646 by omega)
   push_cast at hx
   linarith only[hv,hq,hd,hw',hx]
 split at hx
 · have hm:=Nat.mul_le_mul_right d (show 9832+h≤11693 by omega)
   have hq:647*(v:ℚ)≤645*(11693*d+57037*w+733923)+646:=by
    exact_mod_cast (show 647*v≤645*(11693*d+57037*w+733923)+646 by omega)
   push_cast at hx
   linarith only[hv,hq,hd,hw',hx]
 have hm:=Nat.mul_le_mul_right d (show 9832+h≤15420 by omega)
 have hq:647*(v:ℚ)≤645*(15420*d+57037*w+737650)+646:=by
  exact_mod_cast (show 647*v≤645*(15420*d+57037*w+737650)+646 by omega)
 push_cast at hx
 linarith only[hv,hq,hd,hw',hx]
end bd8.bd9
noncomputable section
namespace ahk.Dual
set_option backward.isDefEq.respectTransparency false
open bd8.dTf (dTg)
open bd8.bd9 (dTi ge9)
open ahk.Geo (bb9)
variable{N D n h:ℕ}{x:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
private theorem qre{e:ℚ}(h:9/10≤e):
  (40000*(1+e)+1)*(e+139/1000000)^2 ≤
   40010*(1+(e+139/1000000))*e^2:=by
 let t:=e-9/10
 have ht:0≤t:=sub_nonneg.mpr h
 have he:e=t+9/10:=by unfold t;ring
 rw[he]
 linarith only[ht,sq_nonneg t,show(0:ℚ)≤t^3 by positivity]
private theorem qrg(hn:0<N)(hd:N≤D)
  (he:(9:ℚ)/10≤(N:ℚ)/D)
  (hx:(274860000:ℚ)*(1-((N:ℚ)/D+139/1000000))≤x):
  a5d x*((40000*D*(D+N)+N*N-1)/(N*N):ℕ)≤10000:=by
 let e:=(N:ℚ)/D
 let z:=e+139/1000000
 let m:=(40000*D*(D+N)+N*N-1)/(N*N)
 have hd₀:0<D:=hn.trans_le hd
 have pe:0<e:=by unfold e;positivity
 have hz:0<z:=by unfold z;positivity
 have h₁:a5d x≤z^2/(4001/1000*(1+z)):=by
  apply(m7e hx).trans
  unfold a5d
  dsimp only
  apply(min_le_right _ _).trans
  rw[show 1-274860000*(1-((N:ℚ)/D+139/1000000))/274860000=z by unfold z e;ring,
   max_eq_right hz.le]
 have hm:m*(N*N)≤40000*D*(D+N)+D*D:=by
  exact(Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans
   (Nat.add_le_add_left (Nat.mul_le_mul hd hd) _))
 have hm':(m:ℚ)*(N*N:ℚ)≤40000*D*((D:ℚ)+N)+D*D:=by exact_mod_cast hm
 have h₂:(m:ℚ)*e^2≤40000*(1+e)+1:=by
  unfold e
  field_simp
  linarith only[hm']
 have h₃:(40000*(1+e)+1)*z^2≤40010*(1+z)*e^2:=
  qre he
 apply(mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 apply le_of_mul_le_mul_right _ (sq_pos_of_pos pe)
 linarith only[h₃,mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)]
theorem qrf{T k:ℕ}{s:dTg}
  (hn:(dTi T k s:ℚ)≤26000000)
  (hz:(dTi T k s:ℚ)≤x+38000)(hx:0<a5d x):
  1000*dTi T k s<129*bb9∧a5d x*ge9 T k s≤10000:=by
 let l:=dTi T k s
 let D:=129*bb9
 let N:=D-1000*l
 have hl:l≤26000000:=by exact_mod_cast hn
 have hm:1000*l<D:=by unfold D bb9;omega
 have hd:N≤D:=Nat.sub_le _ _
 have hN:0<N:=Nat.sub_pos_of_lt hm
 have he:(9:ℚ)/10≤(N:ℚ)/D:=by
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,bb9]
  change (l:ℚ)≤26000000 at hn
  linarith only[hn]
 have hq:(274860000:ℚ)*(1-((N:ℚ)/D+139/1000000))≤x:=by
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,bb9]
  change (l:ℚ)≤x+38000 at hz
  linarith only[hz,Nat.cast_nonneg (α:=ℚ) l]
 refine⟨hm,?_⟩
 unfold ge9
 dsimp only
 rw[Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
 apply max_le
 · norm_num
   have h:a5d x≤10/89:=min_le_left _ _
   linarith only[h]
 exact qrg hN hd he hq
theorem qra{T k:ℕ}{s:dTg}
  (hn:(dTi T k s:ℚ)≤x)(hx:0<a5d x):
  a5d x*ge9 T k s≤10000:=by
 let l:=dTi T k s
 let D:=129*bb9
 let N:=D-1000*l
 have hm:1000*l<D:=qqL hn hx
 have hd:N≤D:=Nat.sub_le _ _
 have hN:0<N:=Nat.sub_pos_of_lt hm
 have hq:(274860000:ℚ)*(1-(N:ℚ)/D)≤x:=by
  apply le_trans _ hn
  change _≤(l:ℚ)
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,bb9]
  linarith only[Nat.cast_nonneg (α:=ℚ) l]
 unfold ge9
 dsimp only
 rw[Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
 apply max_le
 · norm_num
   have hh:a5d x≤10/89:=min_le_left _ _
   linarith only[hh]
 exact qrb hN hd hq
end ahk.Dual
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw baw.baA abk.Geometry ahk.avW ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (dTg geX)
open bd8.bd9 (dTi ge9)
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
structure gdb(P:Phase) (h:ℕ):Prop where
 low:1097≤h
 high:h≤5588
 value:(hEw h)≤P.L₀
 jet:hEy h≤P.L
 qqS:2*(59883+hEw h)≤P.L₂
variable{P:Phase}{h:ℕ}{d w:ℕ}{D x:ℚ}
theorem gdb.qqZ(ht:gdb P h){s:dTg}(hs:geX s)
  (hshape:s.2.2.2=s.2.1∧(s.2.2.1=0∨s.2.1≤2*s.2.2.1+1))
  (hd:(s.1:ℚ)≤D)(hw:88024*(s.2.2.2:ℚ)≤28896*D):
  qqJ (dTi 178276 (131071+h) s:ℚ) (P.L*D):=by
 let v:=dTi 178276 (131071+h) s
 by_cases he:v≤18720360
 · exact Or.inl (le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360))
 have hD:0≤D:=(Nat.cast_nonneg _).trans hd
 by_cases done:(v:ℚ)≤P.L*D
 · exact Or.inl (le_max_of_le_right done)
 have hbase:(hEy h:ℚ)*D≤P.L*D:=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.jet) hD
 right
 have hv:(18720360:ℚ)<v:=by exact_mod_cast Nat.lt_of_not_le he
 obtain⟨hu,htd,hw',_⟩:=hs
 have hw₀:=(max_le_iff.mp hw').2
 have hc:bd8.bd9.gf4 178276 (131071+h) s≤(9832+h)*s.1+57037*s.2.2.2+627822+bd8.bd9.bec (s.1-s.2.1):=by
  obtain⟨heq,hcase⟩:=hshape
  have hh₀:=congrArg (fun n=>(9832+h)*n) (Nat.sub_add_cancel htd)
  rcases hcase with hf|hf
  · refine(bd8.bd9.gg5
     (T:=178276) (k:=131071+h) (s:=s)).trans ?_
    rw[hf,Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,heq,
     show 131071+h-121239=9832+h by omega,
     show 131071+h+178276-2*121239=66869+h by omega]
    nlinarith only[hh₀,ht.high]
  have ht:2*s.2.2.1≤ s.2.1:=hw₀.trans_eq heq
  have hs':bd8.bd9.gf4 178276 (131071+h) s≤(9832+h)*s.1+57037*s.2.1+563620+bd8.bd9.bec (s.1-s.2.1)+64202*(s.2.1-2*s.2.2.1):=by
   refine(bd8.bd9.qq8
    (T:=178276) (k:=131071+h) (s:=s) ⟨heq,ht,hf⟩).trans ?_
   rw[show 131071+h-121239=9832+h by omega,
    show 131071+h+178276-2*121239=66869+h by omega]
   nlinarith only[hh₀,congrArg (fun n=>(66869+h)*n) (Nat.sub_add_cancel ht)]
  omega
 have hv':647*v≤645*bd8.bd9.gf4 178276 (131071+h) s+646:=
  bd8.bd9.qqO 178276 (131071+h) s
 have hb:=bd8.bd9.gg3 (s.1-s.2.1)
 have hh:=ht.high
 change (v:ℚ)≤26000000∧(v:ℚ)≤P.L*D+38000
 unfold hEy at hbase
 split at hbase
 · have hm:=Nat.mul_le_mul_right s.1 (show 9832+h≤11168 by omega)
   by_cases hz:10≤ s.1-s.2.1
   · have hdebt:bd8.bd9.bec (s.1-s.2.1)=121000:=by
      simp[bd8.bd9.bec,hz]
     have hq:647*(v:ℚ)≤645*(11168*s.1+57037*s.2.2.2+748822)+646:=by
      exact_mod_cast (show 647*v≤645*(11168*s.1+57037*s.2.2.2+748822)+646 by omega)
     push_cast at hbase
     constructor<;>linarith only[hv,hq,hd,hw,hD,hbase,done]
   have hq:647*(v:ℚ)≤645*(11168*s.1+57037*s.2.2.2+768727)+646:=by
    exact_mod_cast (show 647*v≤645*(11168*s.1+57037*s.2.2.2+768727)+646 by omega)
   push_cast at hbase
   have hshape':(s.1:ℚ)≤(s.2.2.2:ℚ)+9:=by
    have heq:=hshape.1
    exact_mod_cast (show s.1≤ s.2.2.2+9 by omega)
   exfalso
   linarith only[hv,hq,hshape',hw,hD,hbase,done]
 split at hbase
 · have hm:=Nat.mul_le_mul_right s.1 (show 9832+h≤11693 by omega)
   have hq:647*(v:ℚ)≤645*(11693*s.1+57037*s.2.2.2+768727)+646:=by
    exact_mod_cast (show 647*v≤645*(11693*s.1+57037*s.2.2.2+768727)+646 by omega)
   push_cast at hbase
   exfalso
   linarith only[hv,hq,hd,hw,hD,hbase,done]
 have hm:=Nat.mul_le_mul_right s.1 (show 9832+h≤15420 by omega)
 have hq:647*(v:ℚ)≤645*(15420*s.1+57037*s.2.2.2+768727)+646:=by
  exact_mod_cast (show 647*v≤645*(15420*s.1+57037*s.2.2.2+768727)+646 by omega)
 push_cast at hbase
 exfalso
 linarith only[hv,hq,hd,hw,hD,hbase,done]
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{b:K}{G:a5j}{Γ t:Finset K}
theorem Fibre.qri(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G b J Γ)(p:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){s:dTg}(hch:geX s)(hp:1≤ s.1)
  (hx:qqJ (dTi 178276 (131071+h) s:ℚ) x){W:System}(hW:amg W)
  (hw:∀m∈ghP.aae.Slice s,avW.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (ghP.aae.Slice s)):
  a5d x*Γ.card≤mixed J [W]:=by
 have h₀:=gdM (I:=J) (l:=[W]) (by simpa[hEW] using hW) hd
 rcases (m7S x).eq_or_lt with he|he
 · rw[←he,zero_mul];exact h₀
 rcases hx with hx | ⟨hs,hs'⟩
 case inr=>
  obtain⟨act,cost⟩:=qrf hs hs' he
  have hh:=hf.m6p hd hu hz p ht.low ht.high hΓ hn hch hp act hW hw hspan
  linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right cost h₀]
 rcases le_max_iff.mp hx with hx|hx
 · have hl:dTi 178276 (131071+h) s≤18720360:=by exact_mod_cast hx
   obtain⟨hl,hk⟩:=a6I.Curve.mWI hl
   have hh:=hf.m6p hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
   have hg:(ge9 178276 (131071+h) s:ℚ)≤89000:=by exact_mod_cast hk
   have hc:a5d x≤10/89:=min_le_left _ _
   linarith only[mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
    mul_le_mul_of_nonneg_right hc h₀]
 have hh:=hf.m6p hd hu hz p ht.low ht.high hΓ hn hch hp (qqL hx he) hW hw hspan
 have hc:=qra hx he
 linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.qqU(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G b J Γ)(p:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)(hp:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hspan:afd f d w= ⊤):
  a5d (P.L*D)*Γ.card≤D*hGH J:=by
 have h₀:=(Nat.cast_nonneg _).trans hD
 let n:=max d w
 have hx:(n:ℚ)≤D:=by
  rw[show n=max d w from rfl,Nat.cast_max]
  exact max_le hD (by linarith only[hw,h₀])
 have hs:afd f n w= ⊤ :=
  top_unique (hspan.ge.trans (qq2 (le_max_left _ _) le_rfl))
 apply le_trans _ (qq4 hd hx hw)
 have hh:geX (bio n w):=qqN (le_max_right _ _)
 apply hf.qri hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.qqZ hh ⟨rfl,Or.inr (by change w≤2*(w/2)+1;omega)⟩ hx hw) (gdo n w) (m6l f (bio n w))
 intro q
 exact qq1 f n w (hs.ge mem_top)
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
open MvPolynomial (aeval)
variable{C J:Ideal R}{P:Dual.Phase}{b:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem m7G(hz:On G b J Γ)(hu:¬ gdy J 0)
  (p:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t):
  (Γ.card:ℚ)≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=p.input ht.low ht.high
 obtain⟨c,hc⟩:=not_forall_not.mp hu
 have he (z:K) (hx:z∈Γ):point G b z 0=c:=by
  have hh:=hz z hx _ hc
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hh
 suffices Γ.card≤1 by exact_mod_cast this
 apply Finset.card_le_one.mpr
 intro x hx y hy
 apply a6I.Curve.qqQ hp a6I.Curve.value (hΓ hx) (hΓ hy)
 exact(algebraMap dVZ Ω).injective ((he x hx).trans (he y hy).symm)
end
section
variable{C J:Ideal R}{L:List (Ideal R)}{P:Dual.Phase}
variable{b:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem qqV(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (hn:hFx C<bb9)(hg:On G b C Γ)(p:gc8 G b t h)
  (ht:gdb P h)(hΓ:Γ⊆t)
  {x y z:ℚ}(hx:0≤x)(hy:7*x≤y)(hz:x≤z)
  (hm:∀J:Ideal R,J.IsPrime→dim J=1→ C≤J→ geN∈J →
   gdy J 3→ gdy J 0→ gdJ J<bb9 →
   ∀Γ'⊆Γ,On G b J Γ'→x*(Γ':Finset K).card≤y*hGH J+z*gdJ J):
  x*Γ.card≤y*(bb9*hFY C+hF3 C)+z*hFx C:=by
 obtain⟨L,hL⟩:=gds hp (ggA hi) (show dim C=1+1 from hd)
 have h₁:0≤y:=by linarith only[hx,hy]
 have h₂:=hx.trans hz
 apply le_trans _ (qqW hL hp hd hi h₁ h₂)
 apply ggx hL hp hd (ggA hi) hg (fun z _=>ggG G b z) hx
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=hGJ hj'.le
 have hs:=ggN hj'.le
 by_cases h₃:gdy J 3
 · by_cases h₀:gdy J 0
   · have hh:=qq3 (f:=gdJ) hj (fun i hi=>ggN (hL.has i hi).2.2.2.le)
     exact hm J hJ hj' hl hf h₃ h₀ (hh.trans_lt ((aCm hL hp hd hi).trans_lt hn)) Γ' hsub h'
   have hh:=m7G h' h₀ p ht (hsub.trans hΓ)
   linarith only[mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
    mul_le_mul_of_nonneg_left (hGK hJ hj' h₃) h₂]
 have hh:=vertical hJ hj' hf h₃ h'
 linarith only[mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end
end
section
open Module Submodule baw.baA
open abk.Geometry (dim)
open ahk.Dual ahk.aae
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C J:Ideal R}{P:Phase}{b:K}{G:a5j}{Γ t:Finset K}
variable{h d w:ℕ}{D x N:ℚ}
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem qqI.dRj(hf₀:qqI C f₀){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hC:C.IsPrime)(hd:dim C=2)
  (hi:lWr C= ⊥)(hz:span (Generic 2) (f₀ '' (frame d w:Set R))= ⊤)
  (h₁:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t):
  a5d (P.L*(δ*D))*Γ.card≤(δ*D)*(bb9*hFY C+hF3 C)+
   a5d (P.L*(δ*D))*hFx C:=by
 apply qqV hC hd hi hn hg pk ht hΓ (m7S _) _ le_rfl
 · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
   apply gd4 hj hdJ hs
   intro E _ _ _ _ _ f hf
   rw[hf.acv,geN,map_sub,map_pow,sub_eq_zero] at hm
   obtain⟨d',w',he,hd',hw',hz'⟩:=hf₀.mMF hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
   exact(hf.qqU hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
    (le_add_of_nonneg_right (mul_nonneg (m7S _) (ggN hdJ.le)))
 have he:(1:ℚ)≤d:=by exact_mod_cast h₁
 have hv:a5d (P.L*(δ*D))≤10/89:=min_le_left _ _
 rcases hδ with rfl|⟨rfl,_⟩<;>linarith only[hv,he,hD]
end
section
open Module Submodule baw.baA ahk.Dual
open abk.Geometry (dim)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{P:Phase}{b:K}{G:a5j}{Γ t:Finset K}
variable{h d w:ℕ}{η τ D:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem hHs.qq6(q:hHs C D){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:δ*D≤3252):
  (hF6 C hd.le Γ.card).Span P (δ*D):=by
 apply qrh hp hd hi
 intro E _ _ _ _ _ f hf
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E f hf
 have hδ₀:0≤δ:=by rcases hδ with rfl|⟨rfl,_⟩<;>norm_num
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply qrd hd.le hL (by positivity) hu
 exact hf.dRj hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem hHs.qq5(q:hHs C D)(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (hF6 C hd.le Γ.card).Span P (val 101000000*D):=by
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 exact q.qq6 (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def hHu(η τ:ℚ):=(η+2)/(τ-val 215000)
theorem hHO(hη:η≤18)(hτ:val 900000<τ):
  101/100*hHu η τ≤3252:=by
 have hp:0<τ-val 215000:=by
  norm_num[val,Certificate.rat,unit] at hτ ⊢
  linarith only[hτ]
 rw[hHu,←mul_div_assoc]
 apply(div_le_iff₀ hp).mpr
 norm_num[val,Certificate.rat,unit] at hτ hη ⊢
 linarith only[hτ,hη]
theorem hEX.hFN(s:hEX C)(q:hHs C (hHu η τ))
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:gc8 G b t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤18)(hτ:val 900000<τ):
  ahk.Certificate.a9e.a9c.hEk.Card.Cartesian (hF6 C s.size.le Γ.card) P η τ:=
 by
  refine⟨q.qq5 s.prime s.size s.dGM hH hn hg pk ht hΓ hL (hHO hη hτ),?_⟩
  intro he
  have h₀:=q.qq6 (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.dGM hH hn hg pk ht hΓ hL
   (by change 1*hHu η τ≤3252;linarith only[show hHu η τ≤600 from he])
  simpa[hHu] using h₀
end
section
open baw baw.baA baw.avW abk.Geometry Finset Module
section
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{J:Ideal R}{N:Net Ω (Fin 5)}{G C d w j:ℕ}
variable{g:a5j}{b:K}{Γ:Finset K}{h a e:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
variable{f:R →ₐ[Ω] E}
variable{D:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem hEX.qrc(hJ:hEX J)(q:bbV N G C)(ht:j≤N.T)
  (hs:N.V j≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hα:(G+2*C)*88021<(j-N.top J)*(d+1))
  (hβ:(G+2*C)*28892<(j-N.top J)*(w+1)):
  ∀x:hHq,covered (fsQ fzd) (fsP fzd) d w (J.map (dIt slots Ω)) x:=by
 let:=hJ.prime
 obtain⟨u,hu,hd,hc⟩:=hJ.hHG q
 have de:(instDecidableEqFin 5)=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[de] at hc
 obtain⟨hp,he⟩:=hFc slots hJ.prime (hFg hJ.dGM)
 have h₀:=Height.hHE slots hJ.prime (hFg hJ.dGM) (by simp[hJ.size])
 have hδ:RingHom.ker (bb3 J)=(J.map (dIt slots Ω)).comap (dIt slots Ω):=by
  rw[bb6,he]
 refine N.hHx q.valid ht (bcs fzd) (bcr fzd) (D:=88021) (W:=28892)
  ?_ hp h₀ hδ hu hd ?_ ?_ ?_
 · intro f hf
   have hz:=(ba9 fzd).mp (fyw.fto hs (fyF (Generic 2) (dIt slots Ω) hf))
   exact⟨hz.1,hz.2.1⟩
 · rwa[bb6]
 · rw[bb6]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hα
 · rw[bb6]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem hEX.qq9(hJ:hEX J)(q:bbV N G C)(ht:j≤N.T)
  (hs:N.V j≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hD:1≤D)(hc:((G+2*C:ℕ):ℚ)*88024≤((j-N.top J:ℕ):ℚ)*D):
  hHs J D:=by
 have hB:0<G+2*C:=by have:=q.pos;omega
 obtain⟨d,w,h₁,hd,hw,hα,hβ⟩:=hHv hB hD hc
 exact⟨fun _ _ _ _ _ _ _ hf=>
  ⟨d,w,h₁,hd,hw,hf.hHC (hJ.qrc q ht hs hi hα hβ)⟩⟩
end
section
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate.a9e (value)
variable{J P:Ideal R}{G C M:ℕ}{N:Net Ω (Fin 5)}{E τ s:ℚ}
variable{tab:aeP (value M)}
local notation "unitC" => baw.avW.factor
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem baH.qqT (ss : baH N G C E tab) : value M ≤ age N C ⊥ := by
  have hh : tab.hHt (aha 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [aha,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.axa i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.acv ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show fyZ Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [fyZ]]
    exact bot_unique (fyN (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem baH.qqR(ss:baH N G C E tab)
  (hp:hEX J)(hl:hHr N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:P.IsPrime)(hj:P<J):
  τ≤age N C P:=by
 by_cases hb:P= ⊥
 · rw[hb]
   exact hm.trans ss.qqT
 have h₀:=hHF hu hb
 have h₁:=hHz hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤value 215000+(τ-value 215000)) (hl.2.2.1 P hu hj he)
 exact hc.trans (hl.2.1 P hu hj he)
theorem baH.qq9(ss:baH N G C E tab)
  (hp:hEX J)(hl:hHr N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:τ≤value 5411000)
  (hn:value 900000<τ):hHs J (hHu E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.qqR hp hl hm hc hM hlt
 have hb:τ-value 215000≤((j-N.top J:ℕ):ℚ)/unitC C:=
  hHA ss.scale.fac ha (show age N C J≤value 215000 from hl.1)
 have hu₀:=hu
 have hu:0<τ-value 215000:=sub_pos.mpr (lt_trans (show value 215000<value 900000 by norm_num[value,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤hHu E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:value 5411000<1:=by norm_num[value,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤value 215000:=Dual.gcn _
  linarith only[hu₀,hh,hz,ss.scale.aaS]
 apply hp.qq9 ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,baw.avW.factor]
  ring
 rw[heq,hHu,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.aaS
 change (E+2)*unitC C*(τ-value 215000)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end
end
end ahk.Geo
end
noncomputable section
namespace ahk.Certificate.a9e.a9c.hEk
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{ls:List Bin}
theorem sizes(s:idp N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hp:hEX J)(hm:i.hi≤8420)(he:E≤18)
  (ht:value 900000<τ)(hh:c.hEc J=τ-value 215000):
  hF3 J≤3490000∧hFx J<bb9:=by
 have hnn (a) (ha:a∈c.nodes):=
  idy.hFR s.hFy.scale.aaS (show 0≤value 170000 by norm_num[value,rat])
   (c.nonneg a ha) (c.valid a ha)
 have h:=(single_le_sum hnn hj).trans ((max_lt_iff.mp (c.qqM s)).2.le.trans
  (show rat 200 i.hi≤8420/200 by unfold rat;norm_num;linarith only[show(i.hi:ℚ)≤8420 by exact_mod_cast hm]))
 rw[hd,hh] at h
 change (τ-value 215000)*((hF3 J+hDi.A*hFx J)/(4*hDi.A*hDi.V*E))≤(8420/200) at h
 have ha:0<hDi.A:=by norm_num[hDi.A]
 have hv:0<hDi.V:=by norm_num[hDi.V]
 have he':=s.hFy.scale.aaS
 rw[←mul_div_assoc,div_le_iff₀ (by positivity)] at h
 have h₁:0≤hF3 J:=idy.hFW hp
 have h₂:0≤hFx J:=hF5 hp.size.le
 have hw:685/100000≤τ-value 215000:=by
  norm_num[value,rat] at ht ⊢
  linarith only[ht]
 have h':=(mul_le_mul_of_nonneg_right hw (add_nonneg h₁ (mul_nonneg ha.le h₂))).trans h
 norm_num[hDi.A,hDi.V,bb9] at h' ⊢
 constructor<;>linarith only[h₁,h₂,h',he]
theorem hFM(s:idp N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hp:hEX J)(hm:i.hi≤8420)
  (hM:5411000≤M)(ht:value 900000<τ)(hh:c.hEc J=τ-value 215000)
  (pk:gc8 g w t h)(arY:gdb p.ag9.law.phase h)
  (hf:Frame p.ag9.law.phase E)(hg:Γ⊆t)(hon:On g w J Γ):
  Card.Cartesian (hF6 J hp.size.le Γ.card) p.ag9.law.phase E τ:=by
 obtain⟨hH,hn⟩:=sizes s c hj hd hp hm hf.slope ht hh
 have hlate:=c.d5e J hj
 rw[hd,hh] at hlate
 have hstop:=c.stop J hj
 rw[hh] at hstop
 have hc:=hstop.trans (hFO s.hFQ.valid).2.2.1
 have hu:τ≤value 5411000:=by norm_num[value,rat] at hc ⊢;linarith only[hc]
 have hgap:τ≤value 215000+value j.gap:=by
  have hs:=hc.trans (hFO s.hFQ.valid').2.2.2
  linarith only[hs]
 have hread:=s.hFy.qq9 hp hlate (hu.trans (Dual.val_le.mpr hM)) hgap hu ht
 exact hp.hFN hread hH hn hon pk arY hg hf.bound hf.slope ht
theorem hEh(s:idp N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hm:i.hi≤8420)
  (hM:5411000≤M){e:Dual.Entry}(hr:gaV e r)(hh:c.hEc J=e.t-value 215000)
  (pk:gc8 g w t h)(arY:gdb p.ag9.law.phase h)
  (hf:Frame p.ag9.law.phase E)(hg:Γ⊆t)(hon:On g w J Γ):
  p.ag9.law.phase.ga9 r*max 0 (((Γ.card:ℚ)-hF4 J)/hDi.scale)
   ≤ hHf.cfa E (value 170000) (c.hEc J) J (c.dim J):=by
 have q:=c.valid J hj
 rw[hd] at q
 have hp:hEX J:=(q.resolve_left (by simp)).2
 have hcart:=hFM s c hj hd hp hm hM hr.1 hh pk arY hf hg hon
 have hbound:=hcart.bound hf hr
 unfold Card.q at hbound
 rw[hd,hh]
 change _≤(e.t-value 215000)*((hFY J+hDi.B*hFx J)/norm E)
 rw[←mul_div_assoc]
 exact hbound
end ahk.Certificate.a9e.a9c.hEk
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c
section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
/-- For a common parent, debit exactly one surface or line error per child. -/
def Children.ajE(c:Children N C i j)(J:Ideal R):=
 if c.dim J=1 then hF4 J else hDi.charge J (c.hEc J)
def Children.afs(c:Children N C i j)(J:Ideal R)(Γ:Finset K):=
 max 0 (((Γ.card:ℚ)-c.ajE J)/hDi.scale)
def Children.pay(c:Children N C i j)(E:ℚ)(J:Ideal R):=
 hHf.cfa E (value 170000) (c.hEc J) J (c.dim J)
structure Batch(c:Children N C i j) (g:a5j) (w:K) (t:Finset K)
  (E:ℚ)(e:Dual.Entry) where
 nodes:Finset (Ideal R)
 some:nodes⊆c.nodes
 fibre:Ideal R→Finset K
 subset:∀J∈nodes,fibre J⊆t
 afe:∀J∈nodes,On g w J (fibre J)
 time:∀J∈nodes,c.hEc J=e.t-value 215000
 count:value 900000<e.t→e.N≤ ∑J∈nodes,c.afs J (fibre J)
 agx:(∑J∈nodes,c.pay E J)≤e.Q
structure oAm(g:a5j) (w:K) (t:Finset K) (N:Net Ω (Fin 5))
  (C:ℕ)(i j:Bin)(E:ℚ)(p:f8P):Prop where
 lines:hDi.hD4 g w t N C i j E p
 face:∀(c:Children N C i j) (J:Ideal R),J∈c.nodes→c.dim J=1 →
  ∀Γ⊆t,On g w J Γ→ ∀(e:Dual.Entry) r,gaV e r→c.hEc J=e.t-value 215000 →
  p.ag9.law.phase.ga9 r*c.afs J Γ≤c.pay E J
theorem service(pk:gc8 g w t h)(arY:gdb p.ag9.law.phase h)
  (frame:hEk.Frame p.ag9.law.phase E)(hM:5411000≤M)(hm:i.hi≤8100)
  (s:idp N G C E L f (f8Q.aQ9 laneNo) i j)(fit:nbS p i base E):
  oAm g w t N C i j E p:=by
 refine⟨hDi.hEN pk arY.low arY.high s fit,?_⟩
 intro c J hj hd Γ hg hon e r hr hh
 unfold Children.afs Children.ajE
 rw[if_pos hd]
 exact hEk.hEh s c hj hd (hm.trans (by decide)) hM hr hh pk arY frame hg hon
theorem Batch.aKV(u:Batch c g w t E e)(q:oAm g w t N C i j E p)
  {d:ℚ→ℚ}(hx:∀J∈u.nodes,c.dim J=1→ ∀r,gaV e r →
   d r*c.afs J (u.fibre J)≤c.pay E J):
  p.ag9.law.gaW e d:=by
 intro r hr
 have hl:0≤p.ag9.law.limit r:=by
  unfold af2.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.ag9.law.dHd (d r) r:=
  le_min hl (le_max_of_le_left (p.ag9.law.phase.hEa hr.2.1.le))
 apply(mul_le_mul_of_nonneg_left (u.count hr.1) hp).trans
 apply le_trans _ u.agx
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.afs J (u.fibre J):=le_max_left ..
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hEc J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hEc J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) hh r hr.2.1 hh'
   simpa only[Children.afs,Children.ajE,Children.pay,hd,zero_ne_one,if_false,
    hDi.gxr,hDi.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
   rw[max_mul_of_nonneg _ _ hn]
   exact max_le (q.face c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) e r hr
    (u.time J hj)) (hx J hj hd r hr)
theorem Batch.plain(u:Batch c g w t E e)(q:oAm g w t N C i j E p):
  p.ag9.law.gaW e (fun _=>0):=by
 apply u.aKV q
 intro J hj hd r hr
 exact(mul_le_mul_of_nonneg_right (p.ag9.law.phase.hEa hr.2.1.le)
  (show 0≤c.afs J (u.fibre J) by exact le_max_left ..)).trans
  (q.face c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) e r hr (u.time J hj))
end
section
open ahk.Geo ahk.Dual
open baw.baA abk.Geometry Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{E:ℚ}{g:a5j}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}
def rNW(p:f8P)(E:ℚ)(height:ℕ):Prop:=
 let P:=p.ag9.law.phase
 hEk.poz P E∧p.ag9.law.hi≤8100 ∧
 (hEw height)≤P.L₀∧hEy height≤P.L ∧
 2*(59883+hEw height)≤P.L₂
instance (p:f8P) (E:ℚ) (height:ℕ):Decidable (rNW p E height):=by
 unfold rNW;dsimp only;infer_instance
theorem rNW.service(u:rNW p E height)(lo:1097≤h)
  (hi:h≤5588)(hh:h≤height)(pk:gc8 g w t h)
  (s:idp N G C E L f (f8Q.aQ9 laneNo) i j)(fit:nbS p i base E)
  (hM:5411000≤M):oAm g w t N C i j E p:=by
 obtain⟨hf,hm,ha,hb,hc⟩:=u
 have hjc:=n9T hh
 have hjFrame:=n9U hh
 have ht:gdb p.ag9.law.phase h:=⟨lo,hi,by omega,by omega,by omega⟩
 exact a9c.service pk ht (hEk.frame hf) hM (fit.1.symm.trans_le hm) s fit
end
end ahk.Certificate.a9e.a9c
end
end
section
set_option linter.all false
set_option Elab.async false
namespace pJz
def read(bits aqR i:Nat):Nat:=
 (aqR >>> (i*bits))%(1 <<< bits)
private def a9n(x:Nat):Nat:=
 let a:=x-((x >>> 1) &&& 0x5555555555555555)
 let b:=(a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
 let c:=(b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
 ((c*0x0101010101010101) >>> 56)%256
def a1o(n default slope offset down width reg flags a9o data i:Nat):Nat:=
 if i<n then
  let block:=i/64
  let j:=i%64
  let mask:=read 64 flags block
  if mask.testBit j then
   let rank:=read reg a9o block+a9n (mask%(1 <<< j))
   slope*i+offset+read width data rank-down
  else default
 else 0
def a9k(n default slope offset down flags i:Nat):Nat:=
 if i<n then
  if flags.testBit i then slope*i+offset-down else default
 else 0
def a9p(n width reg flags a9o data i:Nat):Nat:=
 if i<n then
  let block:=i/64
  let j:=i%64
  let mask:=read 64 flags block
  let rank:=read reg a9o block+a9n (mask%(1 <<< (j+1)))
  read width data (rank-1)
 else 0
def a9r(n width reg tags a9o data:Nat)(a b c:Nat→Nat)(i:Nat):Nat:=
 if i<n then
  let group:=i/32
  let j:=i%32
  let bits:=read 64 tags group
  let tag:=read 2 bits j
  if tag=0 then a i else if tag=1 then b i else if tag=2 then c i else
   let extras:=(bits &&& (bits >>> 1)) &&& 0x5555555555555555
   let rank:=read reg a9o group+a9n (extras%(1 <<< (2*j)))
   read width data rank
 else 0
end pJz
namespace pJx
def p0:Nat:=0xec0d80c80c80c80c80c80b40a40a40a40900800800800800
def p1:Nat:=0xffffffffffffffe0c000000000000000fffffffffffffff0
def p2:Nat:=0x14429000510a400005e74000109d00004274000109d000042740001e8f0898423c226108f0898423c226108f00147a04005108100144204005108100144204001567b000541ec001507b000541ec001507b000055d80001076000041d80001076000041d80001076000075a40bb9c5d00e171440051a47000f5508003d042000c10f8002543a000710d80015333000540cc001033000030cb4000c02d000200b4000432a000088a000020280000449c0001e19089840642261019089840640051e0b0014402c005100b0014402c00156050005401400150050005401400015000000400000010000000400000010000
def p3:Nat:=0xa142850a142850000000000000000000000000000000000000000000000000000022608982260898226088422108842210884221088422108842210884221088400000000000f3cf3cf3cf3cf3cf3cf3c000a5294a5294a5294a52800000002ee1770bb85dc2ee1770bb85dc2ee1770bb85dc2ee1770bb8bb8bb8bb8bb8000000000000000000000000000000000834834834834834834834834000000000000000000000000cd334cd334cd334cd334cd334cd0000000000000a5294a5294a5294a5000dd00000000000000bbbbbb00000000009999999999000000ffffffffffc0b40000000000924924800000924920000000aaaaaaa0f8000000000000000000000000000000000000000000008982260898226088422108842210884221088422108842210884221088400000000000f3cf3cf3cf3cf3cf3cf3c000a5294a5294a5294a5280
def p4:Nat:=0x898031822600c600143ae000500b8001402e000500b8001402e00050eaa0abe02a82af80aa0abe02a82af80aa08983278226009e08980278226009e089802780050e9000140240005009000140240005009000051a28001408a00050228001408a00050228001408a000539f01770d6f02ee318c0384c5700142934005004d000f1520002f44400091100001b43c0006c0f000143390003ccd8000f0360002c0d800073330000ccc00003030000048b80001e200abe00802af80200abe00802260c14089800502260014089800500050e060014001800500060014001800146000005000000140000005000000140000
def p5:Nat:=0x88422108842210884221088422100000000000000000000000000000000000000000000000000000000000000000002aa8aaa2aa8aaa2aa889889889889889889889889889889889889889800000000088422108842210884221088422108842210884221088422100000000f3cf3cf3cf3cf3cf3cf3cf000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae49c44e227113889c4000000000000000000000000000000000000bb8bb8bb8bb8bb8bb8bb8bb8000000000000000000000000834834834834834834834834834834834000000000000000cd334cd334cd334cd334cd334cd334cd33400000a5000000000000000000dddddd0000000000bbbbbbbbbb0000009999999999999900fc0000000000b6db6da00000924920000000924924924900aa800000000000000000000000000000000000000000000000abdeaf7abdeaf789889889889889889889889889889889889889800000000088422108842210884221088422108842210884221088422100000000f3cf3cf3cf3cf3cf3cf3cf00
def p6:Nat:=0x2380a280010c051400000a67800090413c00025e19d80011f04ec000878276000005332000e346960002291ca40008f02520004381290000029900103a93468001158e2e00047c11700021e08b8000014c380c3d61a100008b45060002400830001100418011d225fa0a26d4cf700046627a80012303d40008981ea00040c0f50000029760000014b8c00000a5b40000052d100000296402098fb30800000a5720000052b00000029538000014a78104c7d93000000548e000002a4201889eb1f81438ad8f000000546e000002a3202031eb17800000a8a800000544a051d4a72180022719000008c8c7a00000543305132e71600022918a40008e845000000541e06154060c00022b18540008f802a00000540b08237a60280022d100c0009000060008166000
def p7:Nat:=0x502410070300c0200cdd4226e15c258f45f800006830160a048200e060180401ddc6d2a24e4ee250900524d45565d865aaf0012492494e50602c14090401c0c050200c0401006b6bf1f78c0000423d9867aedb6b9e200024924929c06830160a048200e06028100602008035b5f89118014a39da30d77db2ae10015555bfc753618cb451240fc6c2d1206c2409001ea8d014000219061daf3db4b6190005555008035b5f8fbad809d3b19072180802c12060200c0401006b6bf1f75b013a76320e43010058240c04018080200d6d7e3eeb60274ec641c860200b0481808030100401adafc7dd6c04e9d8c8390c0401609030100602008035b5f48d35135a2802d5762922712008035b5f8fbad809d3b19072180802c1006028100602008035b5f8fbad809d3b19072180802c1006028100602008035b5f8fbad809d3b19072180802c1006028100602008035b5f48d35135a2802d5762922712004009de3d7758d52912390bd27476190390601002c08018050100300801002778f5dd6354a448e465b4dd2c02d6828bb1c6ea1f5ea4850011cf65795529369e018050100300801002778f5dd6354a448e42f49d1d8640e4180400b020060140400c02004009de3dad628518a44d68a00b55d8a40100300801002778f5dd6354a448e42f49d1d8640e4180400b020060140400c0200400b7e9c8b1cf4464b17003ce265aea14586f592200924924a72e924924924918050110380c02808018050100300801002dfa722c6688c962e0079c4cb5d428b0deb20012492494e5fffe060140440e0300a020060140400c0200400b7e9cb5a40d3d40117e9bfaffedeb00024924929c07018050110380c02808018050100300801002df5c60011d06896e8bf0d309100015555bda220000a72e
def p8:Nat:=0x47016900043016900000575e00090435d0004bc55b00047c15b00043c15b0000057500212d0d4a0008a874700047814700043814700000573c031eacd360008b053400047c13400043c134000005729042abcd230008b852100048012100044012100000571606375cb110008d050f00048c30e00044c10e00040c10e0000057030000056f80000056ed0000056e20000056d7053200ad20000056c70000056bc0000056b10000056a6053200aa100000569600000568b031a7ac8500002d67a00000566f000005664050c92c5e000005653000005648052658e410008a063e00047023d000005632062a7cc2c0008a862900047802900000561e0846f0c180008b041600047c01600000560b083324c050008b84030004800030008126000
def p9:Nat:=0x140240400700c01401000f9e668a79121c02dc4a8797fff9000000001a0300580a0120200380600a008007cf3b8630a491168b04000031572192592171600024924929c01802c0500901001c0300500800c01001001f3cd615e89118014a39da30d77db2ae10015555b01a0300580a0120200380600a01001802002003e79ac8901810094579f2e7cef6b600005555601c0340600b0140240400700c01402003004004007cf1e9630046674e9dfee21e40015558000002003e79ac2bc478750bf1381d43183802e03c0500800a00c01001001f3cd615e23c3a85f89c0ea18c1c01701e0280400500600800800f9e6b0af11e1d42fc4e0750c60e00b80f01402002803004004007cf3585788f0ea17e2703a86307005c0780a01001401802002003e79ac300267378d1b6bade203002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac300267378d1b6bade203002003e7a76478770c614922238c5e09c0ea18c1c01701e0280380500800c01001001f3d3b23c3b8630a491185e7d67cc00a51d929aea99ff8a9b1191d23044fc838d91642483585905c0340280000e01402003004004007cf4ec8f0ee18c292444718bc1381d43183802e03c0500700a01001802002003e7a769d010008949d72b712724a6a00800c01001001f3d3b23c3b8630a49111c62f04e0750c60e00b80f01401c0280400600800800f9eb794da2b6688c962e0079c4cb5d428b0deb20012492494e5fffe02e04c0800d0160240380500800c01001001f3d6f29bb5a40d3d40117e9bfaffedeb00024924929c03605c0981001a02c0480700a01001802002003e7ade5c60011d06896e8bf0d309100015555b03a06c0b8130200340580900e01402003004004007cf0a33c610735400f65d6dc54600055556bb44400014e5
def p10:Nat:=0x83e073c071c063a061a061a061a061a061a061a061a05380518051805180518051805180436041604160416048e0c4a0a4609240904082207200700070007000
def p11:Nat:=0xff000000fffffffefffffff0fffe0000ffffffe000000000000000ccccccccbbbbbbbbaaaaa9555555500000aa95555555400000fffffff080000000c0000000
def p12:Nat:=0x818081808180818081807360716071607160716071606340614061406140614061406140614061406140532038a0c460b240a220920090009000900090009000
def p13:Nat:=0xff000000fffffe00ffffffe0221111111110000000000000bbbbbbbbaaaa955555555550fffffc00fffff000ffffff00
def p14:Nat:=0x5100288015b41258082b039501c280e14070a038501c280e14070a0385018a40c1206090304818240c1206090304818240c12060902940121016460a2204908208010000
def p15:Nat:=0x5b6db6db6db6db6db6db6dffe00000ff800000ffffffe0ffffffc0fffffffc10000888888888888888888888888888f8000000c0000000e0000000ff800000
def p16:Nat:=0x5ff400156f7000057c800017eb001443ac00156e50000578000017d90014436400510d90014436400510d900055b4c00150d30005434c00150d30005434c00015ce0000433800010ce0000433800010ce00005f1c00510c70014431c00510c70014431c00156c10005430400150c10005430400150c1000056f000010bc000042f000010bc000042f00001eae089842b80051ea000144280001569a00054268000109a00005e4c000178c000079f8000177700005dc00001e62000079500001e46001478e000017310000788c000171c00007838226100e08984038226100e089840380051e000014400000510000
def p17:Nat:=0xa142850a142850f3cf3cf3cf3cf3cf00000000a5294a5294a5294a00000000000000000000000000000050f3c000000000000000000000a5294a52800000000000000000000000000000000a142850f3cf3cf3cf3cf3cf3cf00000a5294a5294a5294a50000000000000000000000000000050f3cf3cf3cf3cf3cf3cf00000a5294a5294a5294000000000000000000000000000000000000000000022608982260898226088422108842210884221000000000000000000000000000000000000f3cf000000000000000000000000000000000000000000002850a1400000002850a140000000285001400500000000000000000022608982260898226001400500140050a0000000002850a142850a00000000000000142850a142850a00000000000000000000000226089822608982260898226089822608982260898226001400500140050014005001400500140050014005001400000000000000000000000000000000000000000000008982260898226088422108842210884221088422100000000000000000000000000000a14285000000000000000000000000022608982260898226089822608982260898226001400500140050a142850a142800000000000000000000000898226089822608982260898226089822608982260898226088422108842210884000000000000000000000000000000000000000
def p18:Nat:=0x1442b00156a600542980150a600542980015a100042840010a100042840010a10005e6805109a014426805109a0055a500150940054250015094005425000158f000423c00108f000423c001a850c842143210850c8421432108501469ec05107b01441ec05107b01441ec01567500541d401507500541d401507500055c000107000041c000107000041c000107000041c0001e620007950001e4600078e0001e2a0005c8c001e150005c38001707014401c051007014401c051007014401c001700000400000100000040000010000
def p19:Nat:=0xf3c000000000000000000000a5294a5294a5294a000000000000000000a142850a142850f3cf3cf3cf3cf3cf3cf00000a500000000000000000000000000000000000320c8320c8320c8320c8320b42d0b42d0b42d0b42d0b4000000000000000000f3cf3cf3cf3cf3cf00000000a5294a5294a5294a00000000000000000000000000000000898226089822608982260898005001400500140050000000000000000002260898226089822608980050014005001400500140050000000000000000000000000000089822608982260898226089800500140050014005001400500140000000000000000000000000000000089822608982260898226089822608982260a142850a142850a140000000000000000000000000898226089822608982260898226089822600140050a142850a142850a142800000000000000000000000a142850a142850a000000000000000000000000000
def p20:Nat:=0x438000010e00000438000010e000005f6400017d200005f2c00017c400005ef400156b7000056c80001ea40898429022610a40898429022610a400147a58005109600144258005109600055a40001509000054240001509000054240000158b0000422c000108b0000422c0001e7d089841f4226107d089841f40321d7000c841c0032107000c841c0032107000146998005106600144198005106600144198001566000054180001506000054180000155b0000416c000105b0000416c000105b000079340001746000078e000017310000788c000171c00007838000170700005c0000510000014400000510000
def p21:Nat:=0x50a142850a142850a142850a1428142850a142850a142850a00000000000000000000050a142850a142850a142850a1400000000000000000000000000142850a142850f3cf3cf3cf3cf00000000000a5294a5294a5000000000000000000000000000000000000000000000022608982260898226088400000000000000000000000000000000000000000000000000000f3cf3cf3cf3c000000000000a000000000000000000000000000000000000000000000000000000898226089822608982260fa07d03e81f40fa07d03e81f40fa07d03e81f40fa07d00000000b42d0b42d0b42d0b42d000000000000000000000f3c000000000000000000000a5294a5294000000000000000000000000000226089822608982260898226089822608980050a142850a142850a140000000000000000000000000000226089822608982260898226089822600140050a142850a1428500000000000000000000008982260898226089822608982260898226001400500140050a142850a1400000000000000000000000000002260898226089822608982260898226089822608980050a142850a142850a1428500000000000000000000000142850a142850
def p22:Nat:=0x44c21f80051ee0000ab6a000057280003d5c00510ae000085700007a4800a3cec001566a0000ab0000041800003c8822610441130822089841100643a54032102a019081500c840a806420540051a16002880b0014405800a202c001560a000a80500054028002a014001500a0000a800
def p23:Nat:=0x88422108842210884221088400000000000000000000000000000000f3cf3cf3c000000000000000a5294000000000000000000000089822608982260898226089822608982260898226001400500002260898226089822608982260898226089822608982260898226088422100000000000000000000000000000000000000000000000000f3cf3cf3cf00000000000000a5294a5294a52940000000022608982260898226089822608982260898226089822608982260fa07d03e81f40fa07d03e81f40fa07d000000000000000000000b42d0b4000000000000000000000000000000000f3cf3cf3cf3cf3cf3c000000a5294a52940000000000
def p24:Nat:=0x143ac40028755000146a700029d400abe0280002874c8001469600029d1e0abe023c157c04782af808f055f011e00143a20002804400050088000a011000140220000a342800140850002810a00050214000a04280014e7e055f00fc0abe01f8157c03f02af807e000a1cee001401dc002803b80050077000a00ee000519d0000a03a00014074000280e8000501d0000a73682af806d044c18ce0898019c002873000050060000280c000053964002872900050e4b000a1c88001438f4002871b00050e2f000a1c5008983088002870d80050e14000a1c1a00143818157c00302af8006055f000c0abe0018113060002260000044c00000
def p25:Nat:=0xaaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa000000000000000000f3cf3cf3cf3cf3cf3cf0000000000000000000000000000000000000000000000000000000002ae4aaa2aa80000000000000000000000000000000000000000000000000f3cf3cf3cf00000000000000000000000000000000000000000000000000000000ab92ae4ab92ae4aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa00000000000f3cf3cf3cf3cf3cf3cf3c00000000000000000000000000000000000000000000000000000002ae4aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa00000000000f3cf3cf3cf3cf3cf3c000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4898898898898898898000000000000000000000000000000884221088400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab92ae4aaa2aa800000000000000aaa2aa8aaa2aa800000000000000aaa2aa8aaa2aa8000000000000000002aa8aaa2aa8aaa2aa888422108842210884000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa00000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8aaa00000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa88842210884221088422108842210884221088422108840000000000000000000000000000000000000000000000aaa2aa8aaa2aa8898898898898898898898898000000000000000000000000884221088422100000000000000000000000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa888422108842210884221088422108842210884000000000000000000000000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8898898898898898000000000000000000000000000000000
def p26:Nat:=0xabe03e80050eec001403b000500ec001403b000146e60005039800140e60005039800140e600053b602af80d80abe03602af80d800143b2800500ca0014032800500ca0014032800146c40005031000140c4000503100014eb60abe02d82af80b60abe02d82af80b600c83aa003200a800c802a003200a800c802a00050a9e00140278005009e00140278005009e00051a600014098000502600014098000502600014e8a0abe02282260c7e001439c00050e62001439500050e46001438e00050e2a001438700050e0e0abe00382af800e0abe00382af800e0abe00380050e000014000000500000014000000500000
def p27:Nat:=0xaaa2aa80000000000000000000000000000000000000000000000000f3cf3cf3cf3cf3cf3cf000000000000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa00000000000f3c0000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae49f627d89f627d89f627d89f627d89f60000000000000000000000000b42d0b42d0b42d0b42d0b42d0b40000000000000f3cf3cf3cf3cf3cf3cf00000000000000000000000000000000000000000002ae4ab92ae4ab92ae489889889889889889889889889889889889889889889800088422108842210000000000000000002aa8aaa2aa8aaa2aa8aaa22108842210884221088422100000000000000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa221088422108842210884221088400000000000000000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa88842210884221088422108842210884221000000000000000000000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa88842210884221088422108842210884221088422108840000000000000000000000000000000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa00000000000000000000000000000000000000000000000000000
def p28:Nat:=0x50292000a052400140a48002814900053a76000a74b40014e8f800a1d1100143a06002873d4001467780029ce10abe01c2157c03842af8070855f00e1089831aa11300354226006a844c00d50014398e0028031c0050063800a00c70014018e000a33040014060800280c100050182000a72cc2af8059855f00b30abe01661130629c2260053844c00a70898014e1130029c0320d4d0064009a00c8013401900268032004d000a14900014012000280240005004800028c8a00050114000a0228001404500029c7c089830e0002871880050e2a000a1c4600143870002870a80050e0e000a1c0e00143800157c00002af8000055f00000
def p29:Nat:=0x2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f0000000000000000000000000000000000000000002ae4ab92ae4ab92ae4aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa800000000000000000000000000000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa0000000000000000000000000f3cf3cf3cf3cf3c000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae489800000000000000000000000000000000000000000000088422108842210884221088422100000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000ab92ae4ab92ae4ab92ae4898898898898898898898898898898898898898898000000fa07d03e81f40fa07d03e81f4000000000000000000000000000b42d000000000000000000000000000000000000f3cf3cf3cf3c0000000000000000000000000000000000000000000000000000000000000ab92ae489889889889889889889889889889889889889889889800088422108842210884221088422108842210000000000000000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa88842210884221088422108842210884221000000000000000000000000000000000000aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8884221088422108842210884221088422100000000000000000000000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa22108842210884221088422108842210884221088422100000000000000000000000000000000000000000000002aa8aaa2aa8aaa2aa8aaa2aa8
def p30:Nat:=0x2af80930898321c0050e79000519cc0014e650898019400500650014395c2260c4b001438f40014637000500dc0014e290abe00a42af80290abe00a42260c1d08980074226001d08980074226001d00c83440032001000c8004003200100014281800500060014001800500060014001800146000
def p31:Nat:=0x89889889889889889889800000000000000000000000000088422108842210884221000000000000000000000000000000000000f3cf3c0000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c0002aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa8aaa2aa889889800000000000000000000000000000000000000000088422108842210884221088400000000000000000000000000000000f3cf3cf3cf3cf3cf3c0000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4898898898898898898898898898898000000000000000000fa07d03e80000000000000000000000000000000000000000000b42d0b42d0b42d0b42d0b42d0b42d00000000000f3cf3cf3cf3c000000000000
def p32:Nat:=0x144d40000512d00001449401e2111d04008ac60170351100039c442001e75100003500400008bc4fe0012103f8004440fe00ca543d8014dcaf1002310bc0004880f00011203c003a750e80062f3388008cc4e00012303800044c0e0000014b5c22ab0cd10022d133c004800cf00110033c000052c6044a53300008a46bd0011e02f4004380bd000014ad008094cae002271aac004740ab0010d02ac000052a2023012278000052950238422440000528800206aa0c20e2cc7d0018339d80000506e0000141980000525d0000141540000524c00001490c0000523a0000148c40000522800001487c00005216000014834008d460a0012900280046400a001090028000052010023b0800004b00000
def p33:Nat:=0xa09080706050200f7e0ba9a806a584739312a241f1b170d060200f7e0ba9a806a584739312a241f170d060200f7e0bafcdbbea58d78695b4e423322140900fb694200846a8573cbd20c1302f6be906a4b321c0c05010002070f29231910090400ffd0a9886c543d2a1e7e7063574c4137291c110800ffcca07a000555569f9285786b5e5144372a1b0d00fac291a80443214c74254b635c81ffc6b7a8998a7b6c5d4e3f301f0f00f8beb5400318930f49561b7a192790005555088401e0e06830160a048200e0601804017974d100002159a33ebdf37ba10015555b07034180b050241007030100401005e6ad18ad934500e662a6ec72c6eaa40012492494e50602c14090401c0c05018080200bacda04d695524025059b7e292596592200924924a72e058281208038180a0301004019eac479dcc6e310013579b9888803010060200802ed327d3314e883b198b04c3579bdbaabbb9740010040176993e998a7441d8cc582610872319bd861000000443214c774c0c0044254764a6cb298da588ce17284470c14203040403fa60700802807006a210600581b06005e160500a64e1605008c3e1504008c3e110400230641102001627a2088818030042d627a41220c0300db975a2f170a0300db975a1785c140300501e2c853228c44f1e0982e0a018029af1642991462278f04c170500c014078b214c8a3113c78260b8280600a2b81749a2d91c5c1a0701c0400a2b81749a2d91c5c1a0701c0400a2b81749a4016c8e2e0d0380e020046d86862f8f04c170601804008db0d0c5f1e0982e0c03008011b61a18be3c1305c1806010037b729a401aa933d17cbc5c2d160ac5400000000029c0381806010066ea11370ae12c7a2f978b85a0001
def p34:Nat:=0x2082e700028df02624db02420db02220db00028d3085c5ce02583cb02380cb02180cb00028c304622c102420c102220c100028b9084e6b3024c3b0022c0b002082ae00028a602564a202360a202160a2000289a047c298025829602380960218096000288e048438b025c388023c088021c0880002880048c37d026037a024007a022007a00028720a4a66c025c369023c069021c06900028610002958000285000027490002742000283a0002832000282a0002822000281a0002812028a40e026a00e024a00e022a00e020620c0002804047c2020258200023800002180000
def p35:Nat:=0x1362718092078804501c402080e2000136e00009b580004f9e00027c800013e080009ee80004f6600027ac0233155009202a8045015402042a800013d080950e78046813c021409e00013cb8099924c048c126022609301020c900009e2c04b07100238088010c0440000a20008c44fc024207e011103f04489ddc0d008e6025446f011a037808501bc00050ce046e3640124131008a0188040c2c20002859012a22a808d015404280aa000284d022f1258090012c04400960002843000141d800098d40004e5c0002628000139080009c680005024000270b0001401811b88040498200022c0000
def p36:Nat:=0xedcba9877654321080000810329df6564cf30a20718408102e8d63cc2881850c102e465878c142030506040496694d96243c60a1018202020242d426cb121e305080e10101012dba8426cb121e30406080c1010149eb25284d96243c60a0e14182020304b64a509b2c3c60a1018283040406fb96ec5591555555aaaaaa9001aee5bb15694f992e4c78b0e0bfb1a200000000101c3040608080edc735cb762ad2eccba98765432100fff801db8e6b96ec55a53e64b931e2c3fac6880000000a09080706050302010086796d5a5754e4000155efbb2dca72a0b85e98e121203f70800000000000012387655432100000000807060403020100868074696663605dd63440000009e4000000fff801008c86796d5a5754514e4b48464442876554321000000008070605030201008c86796d5a575451900005550e0d0c0b0a090807060503020100cd6200fdbe55003726160f0c0a080602003789648f30a204040be25923cc1420201011141b243038302022286d648c1c3040de885b48c1c30202e3e526c90a0c0c08096cd0961e28303020304b7ccd4a1363c50603010079604d3e281a110b0603010080d5359202a3c5890c0c080f3826b2281a110b0906030100938d7561605d5ae45555558000
def p37:Nat:=0x2c49f40002db8000b680002d88000b5c020f9600c46d30002f30000bc50002ef8000bb7020bac8000bab015889c04e027011809c000ba0016887005201c012807004201c0002e54056992013a0480468120002e2c09e109015241c04c807011201c000b800
def p38:Nat:=0x8042471440810319df65440d2881840c2040ba67d940d2881840c2040ba67d940d2881840c2040c686d230a206102040dedfa63100012345678c414618400004432190a0129f2d426cb121e305070a10182020274378c5421365890f18284070c14203040405892f18a8426cb121e305080e182840608080b125e3182ce41040000443214c7018b0deb762ad4a54274c9522345987765432100000014244070c101820202fdbb156950b998766543210000040405fb762ad2a1365498f161c2b1a20000000016284880e182840608080cd8b0de91555555e90000000e182840608080cd8b0deb762ad4
def p39:Nat:=0x4bc2800025de800012ede00009764043296af000015d4c0000ae900000573d0056c59c001300cdc0050826e0024413700002b960032e349800990a480028812400124092000015c6408911a26004d0511001461880009304400000ae0a111d4cff0025c27e800a003f4004801fa000056f2067ca6760012a1ba4004f01d2002380e900002b6f022ef336000940daa002740d50011a06a800015b280944558a000056ba0228245b000015aac0920914e000a969c00002b48800065a1800022cf60000d67000006b328000359680001ac9e0000d64400004b1c8000258b800012c460000961800004b0680136102c005480160026400b00112005800015800009e0000002b00000
def p40:Nat:=0x120200380600a01001800f9c3d46f0b81301f83405608a0dc178280440740c815016010007ce1ea3785c0980fc1a02b04506e0bc1402203a05405804001f387a8de1702603f0680ac1141b82f0500880e815016010007ce5ca0c00020c63956e092079b004003e79011aa2c44987a0ca144208380600a41181e0340580980c00c008007cf202354588930f4194288410700c01482303c0680b01301801801000f9e4146c8b4a80443214c74254b635c81ff01e0380680c0160280480800e01802802001f3c828d9b5400318930f49561b7a19279000555502003c0700d01802c0500901001c03005004003e7905c5c3002936e2a2dc74db7df6e400155580000220400780e01a0300580a0120200380600a008007cf6254c80800014e0a6ebec95a0005555601c0340600b0140240400700c01401801001f3cbc1558511c20004a0af3e3ae75ba500024924929c01802c0500901001c0300500800800800f9e5d09a90181328400d5df969aeba658190012492494e50160280480800e01802804004004007cf33a55c8e8edd2c20004664b1f28c65300e01401802002003e79752623e4658a610e1d43285702468aca99aaa863004004007cf2ea4c47c8cb14c21c3a8650ae12c20838369cbbcefffec950f4c5d0970f41882703d05e0980f01702203003c038000460780b0100180280400600a01001802002003e787f044007e507a044007e5064036003e505202a003e5058024007e60a209404800fcc1100e808800f982201d00d003f344482f01c007e68ae0ee0f80f809001f34840ae0ee0f80f809001f346c0940ae0b00a007001f346c0940ae0b00a007001f349e8ee18a28c4385f0980e41181400e003e694a1dc314518870be1301c82302801c007cd27a3b8628a310e17c2603904605003800f9a5086e8b71301642282c03003002800f9c50c6f0b81301642282c03003002800f9c50c6f0b81301f82c84505806006005001f388c8c11081741d02402a02802000f9c464608840ba0e812015014010007ce2323044205d0740900a80a008003e71bb2e04c87f0d31221e02e85c0b41602b0540000001b00e01802802001f3ccd14f2243805b8950f21782e85b
def p41:Nat:=0x10604840005716022f145004841140111045000057090ab72c100894701011c0404043010100015bd808c86f301210bc804440f200015b9c2060ce101261b7804580de0106037800056d302261b40046c0d0010b034000056c5023f130c04b04c1011c030404300c100015ad8090c6b3012e1ac004780b0010e02c000056a5033f2a8004c069d01200274044009d00015a48208cc8c02271a240478089010e0224000567e004959cc000d6680002597400096520001591c000563c000158c400056260002586c00096100244083c04d400f0125003c045400f0105003c0009604023f100804b0400011c000004300000
def p42:Nat:=0x4d8349029054702501470210147000573c00057310005726000571b0005710000570500056fa00056ef04d04ed02900ed02500ed02084eb00056e002a86dd02680dd02280dd00056d204c84d0028c0d0024c0d002082cf00056c404946c102700c102300c100056b604c86b302842b202440b200056a708d48a304906a002680a002280a0000569504e0692029068f025008f020c28e0005683049068002680800228080000567504c0473028007302400730005668000965d00056520005647000563c00056310005626000561b0005610000560504e0602029840002580000
def p43:Nat:=0x7f90000000004004007cf0620980f01802a0480700b01201c03005006004007cf05a0880a80e01602403805008008007cf05a0880a80e01602403805008008007cf0900c81201a02a0440700b01201c02803002003e78470580800d0150220380580900e01801801001f3c2503604e0800d0150220380580700a00c01001001f3c2883c0620a01001a02a0440700b01201802002002003e785f0940c4140200340540700b01201c02804004004007cf0dc16c2d057e4555555aaaaaaa4001f3c3505b0b415c2a05109c12c2504808c11021040d6344000000001001c0300500600800800f9e1d4380650b61682b85491555555fffc001f3c3a8700ca16c2d0570a81442704b094120230440000000539770140240400700c01402002002003e78850f01b02c8568d1000000249800001e0380680c0160280480800e01802803002003e7885f70123456789abdf00004924a72e01001c0300500600800800f9e2143f8730d01943105ffac6880000018d1000000000fffc002003e788b10a1e0360590ac14c2804d09411c2284300004924a72e01001c0300500800800800f9e22c428780d81642b053e400015501c0340600b0140240400700c01402002002003e78cc0c1f387d8bc0a7f381a8240280340500800c010007ce06c0840a81101c02c04807006003e782e0420540880e01602403803001f3c2182703404405806004003e784304e0680a81101601801000f9e0d81382003404405806004003e785b07a0a00d01101201401000f9e1281902002a03804805004003e785f0940f4190280400680700900a008007cf0f017c2603d04e0640800a00a008007cf0fe1a42603103e0500700a01001401000f9e1e02f84c06209c0c81001402002802001f3c4908c0e81802f85c8d104924924990000000
def p44:Nat:=0x26bb2000ae9c002b9c000ae44002b860835604004b76000adac002b60000ad54002b4a0c65514002b3a0938cdc13803704600dc002b2c0980ca414802904a00a4108029000ac7815a31b04e806c11a01b000ac4027a20e0548c2c13200b044802c002b000
def p45:Nat:=0xf7a0680580001602003004006004007cf0600980f01802603c0600900e01401802002003e782d04a0780c00f0180240380500600800800f9e0b41281e03003c0600900e01401802002003e783004e0680880b01201c02803002003e7836abd461840000443214c7f9c0e81782603e0640a01001a0280400600800800800001f3c2483d0580800d0150220380580900c01001802002003e784d0840ec180270400680a81101c02c0480700c01402003004004007cf0ae1201d83004e0800d0150220380580900e0180280400600800800f9e15c2403b828c308000088864298e001f3c308600ba1682b8540a61442784d096124238450002492494e50140240400700c01401802002003e785e0b415c2a05144124a49249c004004007cf0bc1682b8540a213c2604909011822042d634400000000160280480800e0180280400600800800f9e19430860e45555558d220000000000e0180280400600800800f9e194308600ba1682b854
end pJx
namespace pJy
def read(b p i:Nat):Nat:=
 (p >>> (i*b))%(1 <<< b)
def a1o(n block ob rb pb sb tb header data i:Nat):Nat:=
 if i<n then
  let h:=read (ob+rb+pb+sb+tb) header (i/block)
  let r:=read rb (h >>> ob) 0
  let j:=i%block
  let y:=(data >>> ((h%(1 <<< ob))+j*r))%(1 <<< r)
  let v:=read pb (h >>> (ob+rb)) 0
  if sb=0 then v+y else
   let s:=read sb (h >>> (ob+rb+pb)) 0
   let t:=read tb (h >>> (ob+rb+pb+sb)) 0
   let aaK:=y+(if v%2=0 then v/2 else 0) +
    (if s%2=0 then s/2*j else 0) +
    (if t%2=0 then t/2*(j*(j-1)/2) else 0)
   let ajE:=(if v%2=1 then v/2 else 0) +
    (if s%2=1 then s/2*j else 0) +
    (if t%2=1 then t/2*(j*(j-1)/2) else 0)
   aaK-ajE
 else 0
def rows(n block ob rb pb sb tb header data:Nat):List Nat:=
 (List.range n).map (a1o n block ob rb pb sb tb header data)
end pJy
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 64000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.Port
open ahk.Geo ahk.Geo.ahm ahk.Dual
section
variable{b:Bounds}{u:atH}{n x y a k:ℕ}{N E:ℚ}{w:ℕ→Bounds}
def height(E:ℚ)(x y i:ℕ)(s:ℚ):=
 n9P E x y/2+E*Plane.a θ*i/(2*s)
structure Bid(r:Bounds) (E:ℚ) (x y a k:ℕ) (N:ℚ):Prop where
 cls:r.family=family x y k
 limit:N≤val r.fee
 G:val r.G≤n9P E x y
 H:val r.H≤height E x y k hDi.B
 J:val r.J≤height E x y a hDi.A
 g:val r.g*N≤n9P E x y
 h:val r.h*N≤height E x y k hDi.B
 j:val r.j*N≤height E x y a hDi.A
 aKV:r.z=0∨(Plane.fee θ x y/θ+1≤r.tick∧val r.z*N≤hDi.B*Plane.fee θ x y)
def test(r:Bounds)(u:atH)(n:ℕ):=
 decide (r.family=family u.x u.y u.bl∧family u.x u.y u.bl=family u.x u.y u.bh ∧
  u.rate≤r.fee) &&
 pJC r.G r.g u.rate (n*n99 u.x u.y) (1000*88024) &&
 pJC r.H r.h u.rate (n*pJI u.x u.y 276800 u.bl) (1000*pJA 276800) &&
 pJC r.J r.j u.rate (n*pJI u.x u.y 3120000 u.al) (1000*pJA 3120000) &&
 (decide (r.z=0) ||
  (decide (n99 u.x u.y+28896≤r.tick*28896) &&
   pJC 0 r.z u.rate (276800*n99 u.x u.y) (88024*88024)))
theorem pJE(n d x y k:ℕ):
  height ((n:ℚ)/d) x y k hDi.B =
   (↑(n*pJI x y 276800 k):ℚ)/↑(d*pJA 276800):=by
 unfold height n9P Plane.fee Plane.a θ hDi.B pJI n99 pJA
 push_cast
 ring
theorem aHG(n d x y a:ℕ):
  height ((n:ℚ)/d) x y a hDi.A =
   (↑(n*pJI x y 3120000 a):ℚ)/↑(d*pJA 3120000):=by
 unfold height n9P Plane.fee Plane.a θ hDi.A pJI n99 pJA
 push_cast
 ring
theorem test.sound(h:test b u n=true):
  Bid b (↑n/1000) u.x u.y u.al u.bl (val u.rate) ∧
  family u.x u.y u.bl=family u.x u.y u.bh:=by
 simp only[test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨hc,hf,hn⟩,hg⟩,hh⟩,hj⟩,hz⟩:=h
 have hg':=pJD hg (by decide)
 have hh':=pJD hh (by decide)
 have hj':=pJD hj (by decide)
 rw[←pJF] at hg'
 rw[←pJE] at hh'
 rw[←aHG] at hj'
 norm_num only[Nat.cast_ofNat] at hg' hh' hj'
 refine⟨⟨hc,val_le.mpr hn,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
 rcases hz with hz|⟨hz,hk⟩
 · exact .inl hz
 refine .inr ⟨?_,?_⟩
 · rw[n9N]
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hz
   norm_num[θ] at h₀ ⊢
   linarith only[h₀]
 have he:=(pJD hk (by decide)).2
 rw[n9N,hDi.B,div_mul_div_comm]
 push_cast at he
 norm_num
 exact he
variable{x' y' a' k':ℕ}{N':ℚ}
theorem Bid.bld(h:Bid b E x' y' a' k' N')(he:0≤E)
  (hp:b.family=family x y k)
  (hf:Plane.fee θ x' y'≤Plane.fee θ x y)(ha:a'≤a)(hk:k'≤k)(hn:N≤N')
  (hz:b.z=0∨Plane.fee θ x y≤Plane.fee θ x' y'∨Plane.fee θ x y/θ+1≤b.tick):
  Bid b E x y a k N:=by
 have hg:n9P E x' y'≤n9P E x y:=mul_le_mul_of_nonneg_left hf he
 have hq:=div_le_div_of_nonneg_right hg (by norm_num:(0:ℚ)≤2)
 have hu:=mul_nonneg he Dual.slope.ap.le
 have hh:height E x' y' k' hDi.B≤height E x y k hDi.B:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu) (by norm_num[hDi.B]))
 have hj:height E x' y' a' hDi.A≤height E x y a hDi.A:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu) (by norm_num[hDi.A]))
 refine⟨hp,hn.trans h.limit,h.G.trans hg,h.H.trans hh,h.J.trans hj,
  (mul_le_mul_of_nonneg_left hn (gcn _)).trans (h.g.trans hg),
  (mul_le_mul_of_nonneg_left hn (gcn _)).trans (h.h.trans hh),
  (mul_le_mul_of_nonneg_left hn (gcn _)).trans (h.j.trans hj),?_⟩
 rcases h.aKV with hz'|⟨h₁,h₂⟩
 · exact .inl hz'
 rcases hz with hz'|hz'
 · exact .inl hz'
 have hb:Plane.fee θ x y/θ+1≤b.tick:=by
  rcases hz' with hz'|hz'
  · exact(add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
  exact hz'
 exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (gcn _)).trans
  (h₂.trans (mul_le_mul_of_nonneg_left hf (by norm_num[hDi.B])))⟩
def trace(w:ℕ→Bounds)(accept:Bounds→Bool):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | d+1,j,m=>
  let u:=w j
  if u.l=0 then accept u else
  trace w accept d (if m%2=0 then u.l else u.r) (m/2)
theorem trace.sound{accept:Bounds→Bool}{d j m:ℕ}
  (q:trace w accept d j m=true):
  ∃i,Path w i j∧accept (w i)=true:=by
 induction d generalizing j m with
 | zero=>contradiction
 | succ d ih=>
  simp only[trace] at q
  split at q
  · exact⟨j,Path.leaf (by assumption),q⟩
  rename_i h
  split at q
  · obtain⟨i,p,he⟩:=ih q
    exact⟨i,.left h p,he⟩
  obtain⟨i,p,he⟩:=ih q
  exact⟨i,.right h p,he⟩
def accepts(w:ℕ→Bounds)(n:ℕ)(u:atH)(z:ℕ):=
 trace w (fun r=>test r u n) 16 (gbh (4+z%4)) (z/4)
def anK(w:ℕ→Bounds)(E:ℚ)(x y a k:ℕ)(N:ℚ):=
 ∃j i,4≤j∧j≤7∧Path w i (gbh j)∧Bid (w i) E x y a k N
theorem accepts.sound{z:ℕ}
  (h:accepts w n u z=true)(hu:u.covers x y a k)(hn:N≤val u.rate):
  anK w (↑n/1000) x y a k N:=by
 obtain⟨i,hp,ht⟩:=trace.sound h
 obtain⟨b,he⟩:=test.sound ht
 have hc:=hu.cls he
 obtain⟨rfl,rfl,ha,_,hk,_⟩:=hu
 exact⟨4+z%4,i,by omega,by omega,hp,
  b.bld (by positivity) (b.cls.trans hc.symm) le_rfl ha hk hn (.inr (.inl le_rfl))⟩
end
section
variable{w:ℕ→Bounds}{n x y a k:ℕ}{N:ℚ}
structure Panel where
 dQN:a9d
 select:ℕ→ℕ
 edge:ℕ
 guard:ℕ
def pJB:atH:=⟨6,6,1,1,1,1,26500000000⟩
def pJG(wide:Bool):atH:=⟨if wide then 21 else 17,1,1,1,1,1,26500000000⟩
def Panel.kDh(s:Panel)(w:ℕ→Bounds)(n:ℕ):=
 trace w (fun b=>test b pJB n && decide (25≤b.tick)) 16
  (gbh (4+s.edge%4)) (s.edge/4) &&
 trace w (fun b=>test b (pJG true) n && decide (b.z=0)) 16
  (gbh (4+s.guard%4)) (s.guard/4)
def Panel.ok(s:Panel)(w:ℕ→Bounds)(n:ℕ):=
 s.dQN.linked && s.kDh w n &&
 hJ8 s.dQN.size fun j=>accepts w n (s.dQN.row j) (s.select j)
variable{s:Panel}
theorem Panel.kDh.aCv(h:s.kDh w n=true)(hy:1≤y)(hx:y≤x)
  (ha:1≤a)(hb:1≤k)(hn:N≤265)
  (hout:¬(x+2*y≤18∧y≤5)):anK w (↑n/1000) x y a k N:=by
 obtain⟨he,hg⟩:=Bool.and_eq_true_iff.mp h
 have hf:family x y k=Family.full:=by
  unfold family
  rw[ite_eq_left (by omega:y≥2∨x≥6)]
 by_cases ht:x+2*y≤22
 · obtain⟨i,hp,hc⟩:=trace.sound he
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   have b:=(test.sound hc).1
   refine⟨4+s.edge%4,i,by omega,by omega,hp,
    b.bld (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_))⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(6:ℕ)) (↑(6:ℕ))≤Plane.fee θ x y
     rw[n9N,n9N]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show n99 6 6≤n99 x y by unfold n99;omega)
   · exact hn.trans (by norm_num[pJB,val,rat,unit])
   apply le_trans _ (Nat.cast_le.mpr (of_decide_eq_true hh))
   rw[n9N]
   have hv:n99 x y≤24*28896:=by unfold n99;omega
   have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
   norm_num[θ]
   change (n99 x y:ℚ)≤ ↑(24*28896:ℕ) at hq
   norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
   linarith only[hq]
 obtain⟨i,hp,hc⟩:=trace.sound hg
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
 have b:=(test.sound hc).1
 refine⟨4+s.guard%4,i,by omega,by omega,hp,
  b.bld (by positivity) ?_ ?_ ha hb ?_ (.inl (of_decide_eq_true hh))⟩
 · rw[hf]
   exact b.cls
 · change Plane.fee θ (↑(21:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
   rw[n9N,n9N]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   exact_mod_cast (show n99 21 1≤n99 x y by unfold n99;omega)
 exact hn.trans (by norm_num[pJG,val,rat,unit])
theorem Panel.n9Y(h:s.ok w n=true)(hy:1≤y)(hx:y≤x)
  (h₄:y≤2→4≤x)(ha:1≤a)(ha':a≤11000)
  (hb:1≤k)(hb':k≤2000)(hn:N≤265)
  (bound:∀j<s.dQN.size,(s.dQN.row j).covers x y a k→N≤val (s.dQN.row j).rate):
  anK w (↑n/1000) x y a k N:=by
 simp only[ok,Bool.and_eq_true,hJ9] at h
 by_cases ht:x+2*y≤18∧y≤5
 · have site:boa x y a k:=
    ⟨by unfold n9O;split<;>omega,ht.1,hy,ht.2,ha,ha',hb,hb'⟩
   obtain⟨j,hj,hc⟩:=a9d.cover h.1.1 site
   exact accepts.sound (h.2 j hj) hc (bound j hj hc)
 exact Panel.kDh.aCv h.1.2 hy hx ha hb hn ht
end
end ahk.Certificate.a9e.a9c.Port
end
end
