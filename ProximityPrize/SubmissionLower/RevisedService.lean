import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.LinesPhysical7112
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
section
open Iris71.Dual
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
def rev(p:Tariff)(E:ℚ):=rat 200 p.hi*4*A*V*E^2/(gap*field)
def forward(E:ℚ):=gap*scale/(4*B*V*field*E^2)
def rect(a:ℚ):=89/10*11/1158*a
def off(a:ℚ):=c*(v+1/1158)*a
def unitFee(a u:ℚ):=max (rect a/u) (c+off a/u)
def tax(u n n' H:ℚ):=35*n'+n+710000000*gap*u*H
def bill(a u n n' H:ℚ):=unitFee a u*field*n+tax u n n' H

def Ready(p:Tariff)(E:ℚ):Prop:=
 0<E∧0<p.rect∧0<p.goal ∧
 rect (rev p E)*100000000≤p.rect∧c*100000≤p.slope ∧
 off (rev p E)*100000000≤p.rel∧p.goal≤1000000*forward E∧rev p E≤1 ∧
 rat 200 p.hi*(4*B*V*E^2)≤8/1000*field*gap
instance (p:Tariff) (E:ℚ):Decidable (Ready p E):=by unfold Ready;infer_instance

theorem field_pos:0<field:=by norm_num[field]
theorem scale_pos:0<scale:=by norm_num[scale]
theorem test:Rect.Test 11 3 v:=by constructor<;>norm_num[v]
theorem c_pos:0<c:=by norm_num[c,v]
theorem nonneg(p:Tariff)(E:ℚ):0≤rev p E:=by
 unfold rev rat A V gap field
 positivity
theorem baseFee(a u:ℚ)(ha:0≤a)(hu:0<u):c≤unitFee a u:=
 le_trans (le_add_of_nonneg_right (div_nonneg
  (show 0≤off a by unfold off c v;positivity) hu.le)) (le_max_right ..)

variable{p:Tariff}{E a u n n' H N r y:ℚ}
theorem fee_step(ha:0≤a)(hy:0<y)(hu:y≤u):unitFee a u≤unitFee a y:=by
 apply max_le_max
 · exact div_le_div_of_nonneg_left (by unfold rect;positivity) hy hu
 exact add_le_add le_rfl (div_le_div_of_nonneg_left (by unfold off c v;positivity) hy hu)

theorem limitAt(h:Ready p E)(hy:0<y):
  y^2*p.goal/max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)*unitFee (rev p E) y
   ≤ y*forward E:=by
 obtain⟨he,hp,hg,h₁,h₂,h₃,h₄,_⟩:=h
 have hp':0<(p.rect:ℚ):=by exact_mod_cast hp
 let d:=max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)
 have hd:0<d:=lt_of_lt_of_le (by positivity) (le_max_left ..)
 have hx:1000000*y*unitFee (rev p E) y≤d:=by
  unfold unitFee
  rw[mul_max_of_nonneg _ _ (by positivity:(0:ℚ)≤1000000*y)]
  apply max_le_max
  · field_simp
    linarith only[h₁]
  rw[mul_add,show(1000000*y)*(off (rev p E)/y)=1000000*off (rev p E) by field_simp]
  linarith only[h₃,mul_le_mul_of_nonneg_right h₂ hy.le]
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hf:0<forward E:=by unfold forward gap scale B V field;positivity
 have hb:=c_pos.trans_le (baseFee _ _ (nonneg p E) hy)
 linarith only[mul_le_mul_of_nonneg_left hx (mul_nonneg hy.le hf.le),
  mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg y) hb.le)]

theorem payLine(h:Ready p E)(hr:0<r)(hu:r+gap≤u)(hn:0≤n):
  p.limit r*(unitFee (rev p E) u*field*n/scale)≤u*gap*n/(4*B*V*E^2):=by
 have hy:0<r+gap:=by unfold gap;positivity
 have he:=h.1
 have hf:0<forward E:=by unfold forward gap scale B V field;positivity
 have hz:0≤p.limit r:=by
  unfold Tariff.limit
  rw[show val 170000=gap by norm_num[val,rat,unit,gap]]
  have hm:0≤ max (p.rect/100:ℚ) (10*p.slope*(r+gap)+p.rel/100):=
   le_trans (by positivity) (le_max_left _ _)
  exact div_nonneg (by positivity) hm
 have hs:p.limit r*unitFee (rev p E) u≤u*forward E:=by
  apply le_trans (mul_le_mul_of_nonneg_left (fee_step (nonneg p E) hy hu) hz)
  unfold Tariff.limit
  rw[show val 170000=gap by norm_num[val,rat,unit,gap]]
  exact(limitAt h hy).trans (mul_le_mul_of_nonneg_right hu hf.le)
 have hb:0<4*B*V*E^2:=by unfold B V;positivity
 calc
  _=p.limit r*unitFee (rev p E) u*(field*n/scale):=by ring
  _≤u*forward E*(field*n/scale):=mul_le_mul_of_nonneg_right hs
   (div_nonneg (mul_nonneg field_pos.le hn) scale_pos.le)
  _=_:=by
   unfold forward
   have:=field_pos
   have:=scale_pos
   have hB:0<B:=by norm_num[B]
   have hV:0<V:=by norm_num[V]
   field_simp
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 31000
structure Caps(a u n n' H:ℚ):Prop where
 pos:0≤a
 low:a≤1
 time:171/20000≤u
 degree:0<n
 reverse:0≤n'
 height:0≤H
 cap:u*n'≤a*field

variable{a u n n' H N m j δ:ℚ}

theorem Caps.live(h:Caps a u n n' H):0<u:=by linarith only[h.time]
theorem Caps.loss(h:Caps a u n n' H):(51531/5)*H≤710000000*gap*u*H:=by
 apply mul_le_mul_of_nonneg_right _ h.height
 unfold gap
 linarith only[h.time]
theorem Caps.main(h:Caps a u n n' H):0≤unitFee a u*field*n:=
 mul_nonneg (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le) h.degree.le
theorem Caps.value(h:Caps a u n n' H):(51531/5)*H≤bill a u n n' H:=by
 unfold bill tax
 linarith only[h.main,h.loss,h.reverse,h.degree]
theorem Caps.seed(h:Caps a u n n' H):field*3*n/1158+n'≤bill a u n n' H:=by
 have hf:3/1158≤unitFee a u:=le_trans (by norm_num[c,v]) (baseFee _ _ h.pos h.live)
 have hg:=mul_le_mul_of_nonneg_right hf (mul_nonneg field_pos.le h.degree.le)
 unfold bill tax
 linarith only[hg,h.reverse,h.degree,h.loss,h.height]

theorem Caps.small(h:Caps a u n n' H)(he:field*n≤n'):n≤1158:=by
 have hr:=(mul_le_mul_of_nonneg_left he h.live.le).trans
  (h.cap.trans (mul_le_mul_of_nonneg_right h.low field_pos.le))
 have hx:=mul_le_mul_of_nonneg_right h.time (mul_nonneg field_pos.le h.degree.le)
 unfold field at hr hx
 linarith only[hr,hx]

theorem Caps.rectangle(h:Caps a u n n' H):
  89/10*(11*n*n'/1158+1158*H)≤bill a u n n' H:=by
 have h₀:89/10*11*n'/1158≤unitFee a u*field:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) field_pos.le)
  rw[div_mul_eq_mul_div _ u field]
  apply(le_div_iff₀ h.live).mpr
  unfold rect
  linarith only[h.cap,mul_nonneg h.pos field_pos.le]
 unfold bill tax
 linarith only[mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]

theorem Caps.relation_height(h:Caps a u n n' H)(ha:1≤ m)(hj:1≤j)
  (hn:Rect.Narrow 11 v 1158 n m j)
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

theorem Caps.relation(h:Caps a u n n' H)(ha:1≤ m)(hj:1≤j)
  (hn:Rect.Narrow 11 v 1158 n m j)
  (hd:δ*n≤(m*j+m+j)*(m*n'+j*H)):
  89/10*j*(field*m+δ)+j≤bill a u n n' H:=by
 have h₀:=h.relation_height ha hj hn hd
 have h₁:=mul_le_mul_of_nonneg_left hn.area field_pos.le
 have h₂:off a/u*field≥c*(v+1/1158)*n':=by
  rw[ge_iff_le,div_mul_eq_mul_div]
  apply(le_div_iff₀ h.live).mpr
  have hx:0≤c*(v+1/1158):=by norm_num[c,v]
  unfold off
  linarith only[mul_le_mul_of_nonneg_left h.cap hx]
 have h₃:j≤n:=by
  have h₄:=mul_le_mul_of_nonneg_right ha (show 0≤j by linarith only[hj])
  have h₅:=mul_le_mul_of_nonneg_right test.small.le h.degree.le
  linarith only[h₄,h₅,hn.area,h.degree]
 have h₄:=mul_le_mul_of_nonneg_right
  (show c+off a/u≤unitFee a u from le_max_right ..) (mul_nonneg field_pos.le h.degree.le)
 have h₅:=mul_le_mul_of_nonneg_right h₂ h.degree.le
 unfold c at h₄ h₅
 unfold v at h₀ h₁ h₄ h₅
 unfold bill tax
 linarith only[h₀,h₁,h₃,h₄,h₅,h.loss,h.height,h.reverse]

theorem Caps.lift(h:Caps a u n n' H){n₁:ℚ}(hp:0<n₁)(hle:n₁≤n):
  Caps a u n₁ n' H∧bill a u n₁ n' H≤bill a u n n' H:=by
 refine⟨{h with degree:=hp},?_⟩
 have ht:=mul_le_mul_of_nonneg_left hle
  (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le)
 unfold bill tax
 linarith only[ht,hle]
end
section
open Iris71.Dual (val)
variable{p:Tariff}{E u n n' H N r:ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

theorem Ready.financed(h:Ready p E)(hu:171/20000≤u)
  (hn:0<n)(hr:0≤n')(hh:0≤H)
  (hq:u*gap*(n/(4*B*V*E^2))≤rat 200 p.hi)
  (hq':u*gap*(n'/(4*A*V*E^2))≤rat 200 p.hi):
  n<field∧Caps (rev p E) u n n' H:=by
 obtain⟨he,_,_,_,_,_,_,ha,hf⟩:=h
 have bg:0<4*B*V*E^2:=by unfold B V;positivity
 have ag:0<4*A*V*E^2:=by unfold A V;positivity
 rw[←mul_div_assoc,div_le_iff₀ bg] at hq
 rw[←mul_div_assoc,div_le_iff₀ ag] at hq'
 refine⟨?_,nonneg p E,ha,hu,hn,hr,hh,?_⟩
 · have hl:=hq.trans hf
   unfold gap at hl
   linarith only[hl,mul_le_mul_of_nonneg_right hu hn.le,field_pos]
 have hg:0<gap:=by norm_num[gap]
 unfold rev
 rw[div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg field_pos)]
 linarith only[mul_le_mul_of_nonneg_right hq' field_pos.le]

theorem Ready.adjust(h:Ready p E)(hr:0<r)(hu:r+gap≤u)(hn:0≤n)
  (hb:N≤bill (rev p E) u n n' H):
  p.limit r*((N-tax u n n' H)/scale)≤u*gap*(n/(4*B*V*E^2)):=by
 have hz:0≤p.limit r:=by
  unfold Tariff.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 rw[←mul_div_assoc (u*gap) n]
 apply le_trans _ (payLine h hr hu hn)
 apply mul_le_mul_of_nonneg_left _ hz
 exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hb) scale_pos.le
end
section
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable(k:Type*){E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
set_option maxHeartbeats 2500000
structure Receipt(α β:E) (n' H N:ℚ):Prop where
 generate:Algebra.adjoin k ({α,β}:Set E)= ⊤
 small:finrank k E≤1158→N≤(51531/5)*H
 value:∀F:k[X][Y],Prime F→aevalAeval α β F=0→horizontal F=0 →
  0<F.natDegree→F.natDegree≤1158→N≤(51531/5)*H
 span:let A:=breadth 11 (finrank k E) 1158
  support k α β A 1158= ⊤ → N≤89/10*(A*n'+1158*H)
 seed:∀F:k[X][Y],Prime F→aevalAeval α β F=0→F.natDegree=0 →
  N≤field*horizontal F+n'∨n'=field*finrank k E
 relation:∀F:k[X][Y],Prime F→aevalAeval α β F=0 →
  0<F.natDegree→0<horizontal F →
  Narrow 11 v 1158 (finrank k E) (horizontal F) F.natDegree →
  finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
   horizontal F*F.natDegree+horizontal F+F.natDegree →
  ∃δ:ℚ,δ*finrank k E ≤
   ((horizontal F:ℚ)*F.natDegree+horizontal F+F.natDegree)*
    ((horizontal F:ℚ)*n'+(F.natDegree:ℚ)*H) ∧
   N≤89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable{k}{α β:E}{n' H N u a:ℚ}
theorem Receipt.bound(h:Receipt k α β n' H N)
  (hc:Caps a u (finrank k E) n' H):N≤bill a u (finrank k E) n' H:=by
 rcases test.alternative (by decide:(0:ℕ)<1158) h.generate with h₀|⟨F,hp,hf,h₀⟩
 · apply le_trans _ hc.rectangle
   have hh:=h.span h₀
   have hl:(breadth 11 (finrank k E) 1158:ℚ)≤11*finrank k E/1158:=by
    unfold breadth
    push_cast
    exact Nat.floor_le (by positivity)
   linarith only[hh,mul_le_mul_of_nonneg_right hl hc.reverse]
 rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
 · rcases h.seed F hp hf hz with he|he
   · apply le_trans _ hc.seed
     push_cast at ha
     linarith only[he,mul_le_mul_of_nonneg_left ha field_pos.le]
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
end Iris71.Certificate.Corridor.Auction.Lines
end
namespace Iris71.Certificate.Corridor.Auction
def Fitted(p:QuotePanel)(i:Bin)(b:Scheme)(E:ℚ):Prop:=
 p.sheet.law.hi=i.hi∧p.sheet.rate=b∧p.stop=i.stop∧p.well=true ∧
 Licensed p.sheet.book∧p.indexed=true∧Lines.Ready p.sheet.law E∧Verified p

end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
structure Marked72(J:Ideal R) (G:Decoders) (w:K) (Γ:Finset K):Prop where
 prime:J.IsPrime
 size:dim J=1
 seed:Nonconstant J 3
 value:Nonconstant J 0
 reverse:Nonconstant J 4
 small:lineN J<p7000
 samples:On G w J Γ
 input:∃t h,n0aC G w t h∧968≤h∧h≤5526∧Γ⊆t
theorem Marked72.nonnegative(h:Marked72 J G w Γ):
  0≤lineH J∧0≤lineR J:=by
 constructor
 · exact div_nonneg (mixed_nonneg (l:=[«Y»])
    (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
 · exact mixed_nonneg (l:=[T]) (by simpa[ProperList] using (show Good T from box_good ..)) h.size.le
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Marked72.scalar_price(h:Marked72 J G w Γ)(hf:Fibre J f)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1159):
  (Γ.card:ℚ)≤(51531/5)*lineH J:=by
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 exact hf.n4PI h.size.le h.value h.samples p hl hh hΓ h.small hs
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
theorem Marked72.small_price(h:Marked72 J G w Γ)(hf:Fibre J f)
  (hy:e y=f (MvPolynomial.X 0))(hs:finrank (Generic 1) F≤1158):
  (Γ.card:ℚ)≤(51531/5)*lineH J:=by
 apply h.scalar_price hf
 rw[←hy,minpoly.algHom_eq _ e.injective]
 exact(minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked72.rect_price(h:Marked72 J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hs:Rect.support (Generic 1) x y (Rect.breadth 11 (finrank (Generic 1) F) 1158) 1158= ⊤):
  let b:=Rect.breadth 11 (finrank (Generic 1) F) 1158
  (Γ.card:ℚ)≤89/10*(b*lineR J+1158*lineH J):=by
 intro b
 obtain⟨h₀,h₁⟩:=h.nonnegative
 have hb:0≤(b:ℚ)*lineR J:=mul_nonneg (Nat.cast_nonneg _) h₁
 by_cases he:b=0
 · have hn:=Certificate.Corridor.Auction.Lines.test.cap (J:=1158) (by decide) (finrank (Generic 1) F)
   change _≤((b:ℚ)+2)*_ at hn
   rw[he] at hn
   have hh:(finrank (Generic 1) F:ℚ)≤1158:=by norm_num at hn;linarith only[hn]
   linarith only[h.small_price hf hy (by exact_mod_cast hh),hb]
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have hh':=rectangle_span1158 e hs
 rw[hx,hy] at hh'
 have hh'':=hf.n4d1 h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
  (Nat.pos_of_ne_zero he) hh'
 linarith only[hh'',value_le h.size.le,hb,h₀]
end
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Marked72.delta(h:Marked72 J G w Γ)(hf:Fibre J f)
  {P:Polynomial (Polynomial (Generic 1))}{a j:ℕ}(hP:P≠0)
  (hg:Iris71.Rect.Grid P a j)(hz:Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P=0)
  (hr:finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
   a*j+a+j):
  ∃(t:Generic 1) (Q: ↥(shape a j)→ Polynomial Ω) (δ:ℕ),t≠0 ∧
   (∀i,Polynomial.aeval (parameter (label w)) (Q i)=t*sample a j 0 0 P i) ∧
   (∀i,(Q i).natDegree≤δ) ∧
   (δ:ℚ)*finrank (Generic 1) E≤((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J):=by
 let:CharP (Generic 1) p7000:=generic_char 1
 have hn:=h.small
 rw[hf.degree] at hn
 let:Algebra.IsSeparable (Generic 1) E:=finite_separable (p:=p7000) (by exact_mod_cast hn)
 have hfrac:Descent.Fractions Ω (Generic 1) (parameter (label w)):=by
  exact fractions (E:=Generic 1) (label w)
 obtain⟨m,hm,hm'⟩:=hf.rect_growth h.size.le a j
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=hm.equation (trans (label w)) hfrac hP hg hz hr
  (rectangular_mem f w a j)
 refine⟨t,Q,δ,ht,hQ,hb,?_⟩
 exact le_trans (by exact_mod_cast hh)
  (mul_le_mul_of_nonneg_left hm' (show 0≤(a:ℚ)*j+a+j by positivity))
end
section
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{F:Type} [Field F][Algebra (Generic 1) F][Module.Finite (Generic 1) F]
variable{x y:F}{e:F →ₐ[Generic 1] E}
variable{a u:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Marked72.receipt(h:Marked72 J G w Γ)(hf:Fibre J f)
  (hx:e x=conjugate f w)(hy:e y=f (MvPolynomial.X 0))
  (hg:Algebra.adjoin (Generic 1) ({x,y}:Set F)= ⊤)
  (hd:lineR J<(p7000:ℚ)*lineN J)
  (hr:RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card):
  Certificate.Corridor.Auction.Lines.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card:=by
 refine⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
 · intro P hp he hz _ hle
   apply h.scalar_price hf
   rw[←hy,minpoly.algHom_eq _ e.injective]
   exact(Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
 · intro P hp he hz
   left
   have hl:=(hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
   have ha:(minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree≤horizontal P:=by
    rw[←conjugate_degree f w,←hx,minpoly.algHom_eq _ e.injective]
    exact Pair.seed_degree hp.ne_zero he hz
   have ha':((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:ℚ)≤horizontal P:=
    Nat.cast_le.mpr ha
   change (Γ.card:ℚ)≤lineR J+Census.p*_ at hl
   change (Γ.card:ℚ)≤Census.p*horizontal P+lineR J
   linarith only[hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
 · intro P hp he hj ha hn hg
   have hj':P.natDegree≤111:=by
    have ht:=hn.vertical
    have hu:(P.natDegree:ℚ)<112:=by linarith only[ht]
    exact Nat.le_of_lt_succ (by exact_mod_cast hu)
   rw[←hx,←hy] at hr
   obtain⟨δ,hδ,h₁,h₂⟩:=hr P hp (by rw[←Pair.eval_pair e,he,map_zero]) hj hj' ha
    (by rw[Pair.rank_grid e];exact hg)
   have hm:finrank (Generic 1) F≤finrank (Generic 1) E:=
    LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
   exact⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked72.bound(h:Marked72 J G w Γ)(hf:Fibre J f)
  (hc:Certificate.Corridor.Auction.Lines.Caps a u (lineN J) (lineR J) (lineH J))
  (hr:RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card):
  (Γ.card:ℚ)≤Certificate.Corridor.Auction.Lines.bill a u (lineN J) (lineR J) (lineH J):=by
 rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
 · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   intro F _ _ _ e x y hx hy hg
   have hm:(finrank (Generic 1) F:ℚ)≤lineN J:=by
    rw[hf.degree]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
     (f:=e.toLinearMap) e.injective)
   obtain⟨hsmall,hbill⟩:=hc.lift (Nat.cast_pos.mpr finrank_pos) hm
   exact((h.receipt hf hx hy hg hd hr).bound hsmall).trans hbill
 · have hn:(finrank (Generic 1) E:ℚ)≤1158:=by
    rw[←hf.degree]
    exact hc.small hd
   exact(h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
    (by exact_mod_cast hn)).trans hc.value
end
section
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Marked72.relation(h:Marked72 J G w Γ)(hf:Fibre J f):
  RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
   (lineR J) (lineH J) Γ.card:=by
 intro P hP hz hj hj' ha hr
 have hg:Iris71.Rect.Grid P (horizontal P) P.natDegree:=⟨le_rfl,le_rfl⟩
 obtain⟨t,Q,δ,ht,hQ,hb,hh⟩:=h.delta hf hP.ne_zero hg hz hr
 refine⟨δ,Nat.cast_nonneg _,hh,?_⟩
 have hn:=specialize_ne_zero p7000 hg hP hj ht hQ
 have hm:=hf.member P hg hz hQ
 obtain⟨_,_,p,hl,hh,hΓ⟩:=h.input
 have he:1≤p7000*horizontal P+δ:=
  le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
 have hv:=p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
  (fun z hz=>(sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
 rw[Nat.cast_add,Nat.cast_mul,show(p7000:ℚ)=Census.p by norm_num[p7000,Census.p]] at hv
 exact hv
theorem Marked72.census(h:Marked72 J G w Γ){a u:ℚ}
  (hc:Certificate.Corridor.Auction.Lines.Caps a u (lineN J) (lineR J) (lineH J)):
  (Γ.card:ℚ)≤Certificate.Corridor.Auction.Lines.bill a u (lineN J) (lineR J) (lineH J):=by
 apply via_line h.prime h.size h.seed
 intro E _ _ _ _ _ f hf
 exact h.bound hf hc (h.relation hf)
end
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{E:ℚ}
variable{M G C f:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{J:Ideal R}{τ r:ℚ}
theorem Children.bothList{ls:List Bin}(c:Children N C i j)
  (s:Selection N G C E L f ls i j):
  max (c.due firstProjection E) (c.due secondProjection E)<rat 200 i.hi:=by
 apply max_lt
 · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop
 exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
  c.separate c.valid c.later c.nonneg c.stop

namespace Lines
def due(P:Projection)(E τ:ℚ)(J:Ideal R):=
 P.payment E (value 170000) τ J 0
def charge(J:Ideal R)(τ:ℚ):=tax (τ+gap) (lineN J) (lineR J) (lineH J)
def adjusted(J:Ideal R)(τ:ℚ)(Γ:Finset K):=
 max 0 (((Γ.card:ℚ)-charge J τ)/scale)
theorem value_eq:value 170000=gap:=by norm_num[value,rat,gap]
theorem regular(hr:Ready p.sheet.law E)(hp:n0aC g w t h)
  (lo:968≤h)(hi:h≤5526)(hg:Γ⊆t)
  (hl:Line J)(hon:On g w J Γ)(ht:value 900000≤τ+value 215000)
  (hf:due firstProjection E τ J≤rat 200 p.sheet.law.hi)
  (hb:due secondProjection E τ J≤rat 200 p.sheet.law.hi)
  (hr₀:0<r)(hr₁:r≤τ):
  p.sheet.law.limit r*adjusted J τ Γ≤due firstProjection E τ J:=by
 have hu:171/20000≤τ+gap:=by
  norm_num[value,rat] at ht
  unfold gap
  linarith only[ht]
 have hn:0<lineN J:=lt_of_lt_of_le (by norm_num) (lineN_pos hl.prime hl.size hl.seed)
 have hn':0≤lineR J:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hl.size.le
 unfold due at hf hb ⊢
 rw[value_eq] at hf hb ⊢
 change (τ+gap)*gap*(lineN J/(4*B*V*E^2))≤_ at hf
 change (τ+gap)*gap*(lineR J/(4*A*V*E^2))≤_ at hb
 change _≤(τ+gap)*gap*(lineN J/(4*B*V*E^2))
 obtain⟨hs,hc⟩:=hr.financed hu hn hn' (lineH_nn hl.size.le) hf hb
 have small:lineN J<p7000:=by norm_num[p7000,field] at hs ⊢;exact hs
 have hmarked:Marked72 J g w Γ:=⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
  small,hon,t,h,hp,lo,hi,hg⟩
 have hbill:=hmarked.census hc
 unfold adjusted charge
 rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (lineN J) (lineR J) (lineH J))/scale) 0 with hz|hz
 · rw[max_eq_left hz,mul_zero]
   have hh:0<τ+gap:=hc.live
   have he:=hr.1
   have hg':0<gap:=by norm_num[gap]
   have hd:0<4*B*V*E^2:=by unfold B V;positivity
   positivity
 rw[max_eq_right hz]
 exact hr.adjust hr₀ (add_le_add_left hr₁ _) hn.le hbill

def LinePaid(g:Decoders)(w:K)(t:Finset K)(N:Net Ω (Fin 5))(C:ℕ)
  (i j:Bin)(E:ℚ)(p:QuotePanel):Prop:=
 ∀(c:Children N C i j) (J:Ideal R),J∈c.nodes→c.dim J=0 →
  ∀Γ⊆t,On g w J Γ→value 900000≤c.hours J+value 215000 →
  ∀r,0<r→ r≤c.hours J →
  p.sheet.law.limit r*adjusted J (c.hours J) Γ≤due firstProjection E (c.hours J) J

theorem pricedList{ls:List Bin}(hp:n0aC g w t h)(lo:968≤h)(hi:h≤5526)
  (s:Selection N G C E L f ls i j)(hh:p.sheet.law.hi=i.hi)(hr:Ready p.sheet.law E):
  LinePaid g w t N C i j E p:=by
 intro c J hj hd Γ hg hon ht r hr₀ hr₁
 have hc:=c.valid J hj
 rw[hd] at hc
 have hl:Line J:=(hc.resolve_right (by simp)).2
 have bound (P:Projection) (hq:c.due P E<rat 200 i.hi):
   due P E (c.hours J) J≤rat 200 p.sheet.law.hi:=by
  rw[hh]
  unfold due
  apply le_trans _ hq.le
  unfold Children.due
  have hnn (a) (ha:a∈c.nodes):=
   P.pay_nn hr.1 (show 0≤value 170000 by norm_num[value,rat]) (c.nonneg a ha) (c.valid a ha)
  have hy:=single_le_sum hnn hj
  rw[hd] at hy
  exact hy
 obtain⟨hf,hb⟩:=max_lt_iff.mp (c.bothList s)
 exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁

theorem priced(hp:n0aC g w t h)(lo:968≤h)(hi:h≤5526)
  (s:Selection N G C E L f (Settlement.lane laneNo) i j)(fit:Fitted p i base E):
  LinePaid g w t N C i j E p:=by
 obtain⟨hh,_,_,_,_,_,hr,_⟩:=fit
 exact pricedList hp lo hi s hh hr
end Lines
end Iris71.Certificate.Corridor.Auction
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- A uniform jet bound on each of the two finite height bands. -/
def n2yY(h:ℕ):ℕ:=if h≤1211 then 11087 else if h≤1686 then 11566 else 15435
theorem n2y1{a b:ℕ}(h:a≤b):n2yY a≤n2yY b:=by
 unfold n2yY
 split_ifs<;>omega

def n2y2(h:ℕ):ℕ:=
 if h≤1211 then 30996 else if h≤1686 then 31492 else 35496

theorem n2y3{a b:ℕ}(h:a≤b):n2y2 a≤n2y2 b:=by
 unfold n2y2
 split_ifs<;>omega

theorem n2y0(h:ℕ):n2yY h≤n2y2 h:=by
 unfold n2yY n2y2
 split_ifs<;>omega

theorem n2yZ{h d w:ℕ}(hh:h≤5526)
  (he:18720360<(9792+h)*d+121279*w+140865):
  (9792+h)*d+121279*w+140865≤n2yY h*d+122199*w:=by
 unfold n2yY
 split
 · have hu:=Nat.mul_le_mul_right d (show 9792+h≤11003 by omega)
   omega
 split
 · have hu:=Nat.mul_le_mul_right d (show 9792+h≤11478 by omega)
   omega
 have hu:=Nat.mul_le_mul_right d (show 9792+h≤15318 by omega)
 omega

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Sheets
open Iris71.Dual
open Iris71.Census (p scale p_pos scale_pos)

set_option maxHeartbeats 2150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
def norm(E:ℚ):=4*Lines.B*Lines.V*E
theorem norm_pos{E:ℚ}(h:0<E):0<norm E:=by unfold norm Lines.B Lines.V;positivity
theorem B_pos:0<Lines.B:=by norm_num[Lines.B]
structure Frame(P:Phase) (E:ℚ):Prop where
 positive:0<E
 cart:val 101000000*(E+2)≤val P.C
 side:val P.s≤Lines.V*E
 base:P.base*p*norm E≤ scale
 axis:val P.axis*norm E≤1
 bound:P.L≤72936
 slope:E≤18
def GoodFrame(P:Phase)(E:ℚ):Prop:=
 0<E∧val 101000000*(E+2)≤val P.C∧val P.s≤Lines.V*E ∧
  P.base*p*norm E≤ scale∧val P.axis*norm E≤1∧P.L≤72936∧E≤18
instance (P:Phase) (E:ℚ):Decidable (GoodFrame P E):=by unfold GoodFrame;infer_instance
theorem frame{P:Phase}{E:ℚ}(h:GoodFrame P E):Frame P E:=by
 rcases h with ⟨a,b,c,d,e,f,g⟩;exact⟨a,b,c,d,e,f,g⟩
abbrev Card:=Iris71.Dual.Sheet
def Card.mass(C:Card):=C.H+Lines.B*C.n
def Card.q(C:Card)(E t:ℚ):=(t-val 215000)*(Card.mass C)/norm E
def Card.Cartesian(C:Card)(P:Phase)(E t:ℚ):=
 C.Span P (val 101000000*((E+2)/(t-val 215000))) ∧
 ((E+2)/(t-val 215000)≤600→ C.Span P ((E+2)/(t-val 215000)))
def Card.PlaneCharge(C:Card)(P:Phase)(d cap:ℚ):=
 ∀x≥0,x*d≤reciprocal (P.L*d)→x*(8*cap)≤1→x*C.N*scale≤p*(Card.mass C)
variable{P:Phase}{C:Card}{E r d d' cap:ℚ}{z:Entry}
theorem available(ha:OpenAt z r):0<z.t-val 215000:=ha.2.1.trans_le ha.2.2
theorem height_mass(C:Card):C.H≤(Card.mass C):=
 le_add_of_nonneg_right (mul_nonneg B_pos.le C.degree)
theorem mass_nn(C:Card):0≤(Card.mass C):=C.height.trans (height_mass C)
theorem charge(h:C.Span P d)(hd:0<d):Card.PlaneCharge C P d cap:=by
 intro x _ hx _
 unfold Iris71.Dual.Sheet.Span at h
 apply le_of_mul_le_mul_right _ hd
 linarith only[h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.samples scale_pos.le),
  mul_le_mul_of_nonneg_left (height_mass C) (mul_nonneg hd.le p_pos.le)]
theorem rate{y:ℚ}(hf:Frame P E)(ha:OpenAt z r)
  (hy:y*C.N*scale≤P.base*r*p*(Card.mass C)):y*C.N≤Card.q C E z.t:=by
 apply(le_div_iff₀ (norm_pos hf.positive)).mpr
 apply le_of_mul_le_mul_right _ scale_pos
 have ht:=mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg (mass_nn C) scale_pos.le)
 have hb:=mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le (mass_nn C))
 linarith only[mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem line_charge(hf:Frame P E)(ha:OpenAt z r)
  (hd:0<d)(h:C.Span P d):P.line r d*C.N≤Card.q C E z.t:=by
 apply rate hf ha
 unfold Phase.line
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hr:=mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
 linarith only[mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left (height_mass C)
  (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.cart_pos(hf:Frame P E):0<val P.C:=by
 apply lt_of_lt_of_le _ hf.cart
 exact mul_pos (val_pos (by decide)) (by linarith only[hf.positive])
theorem Card.Cartesian.bound(h:Card.Cartesian C P E z.t)(hf:Frame P E)
  (ha:OpenAt z r):P.cart r*C.N≤Card.q C E z.t:=by
 unfold Phase.cart Phase.cartSize
 split
 · rename_i ht
   have h₀:=hf.cart
   rw[show val 101000000=101/100 by norm_num[val,unit,Certificate.rat]] at h₀
   have h₁:100*P.C≤101*P.narrow:=by unfold Phase.narrow;omega
   have h₂:=val_le.mpr h₁
   rw[val_scale,val_scale] at h₂
   norm_num at h₂
   have hv:E+2≤val P.narrow:=by linarith only[h₀,h₂]
   have hpos:0<val P.narrow:=by linarith only[hv,hf.positive]
   have hc:(E+2)/(z.t-val 215000)≤600:=by
    apply(div_le_iff₀ (available ha)).mpr
    have hu:=val_le.mpr ht.2
    have hl:=ht.1.trans ha.2.2
    rw[show val 2000000000=20 by norm_num[val,unit,Certificate.rat]] at hu
    rw[show val 4000000=4/100 by norm_num[val,unit,Certificate.rat]] at hl
    linarith only[h₀,hu,hl]
   apply line_charge hf ha (div_pos hpos ha.2.1)
   exact Iris71.Dual.Sheet.Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
 · apply line_charge hf ha (div_pos hf.cart_pos ha.2.1)
   apply Iris71.Dual.Sheet.Span.mono h.1
   rw[←mul_div_assoc]
   exact div_le_div₀ hf.cart_pos.le hf.cart ha.2.1 ha.2.2
theorem Card.PlaneCharge.bound(h:Card.PlaneCharge C P d cap)(hf:Frame P E)
  (ha:OpenAt z r)(hd:0<d)(hc:0<cap):
  P.direct r d cap*C.N≤Card.q C E z.t:=by
 have hr:=ha.2.1
 have ht:=P.direct_nn hr.le hd.le hc.le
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

end Iris71.Certificate.Corridor.Auction.Sheets
end
namespace Koala7014.RevisedJet22J

open Koala7014.Bezout4Cap (Cap4)

/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem lam_upper{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:968≤h)(hh:h≤5526):
  lamMode1 178305 (131071+h) s≤ max 18720360 (((n2yY h))*s.1+122199*s.2.1):=by
 have hx:(131071+h-121279)*(s.1-s.2.1)+140865+(131071+h)*s.2.1 =
   (9792+h)*s.1+121279*s.2.1+140865:=by
  rw[show 131071+h-121279=9792+h by omega]
  nlinarith only[congrArg (fun x=>(9792+h)*x) (Nat.sub_add_cancel hs)]
 apply le_trans (lamMode1_intersection (T:=178305) (k:=131071+h) (s:=s))
 rw[hx]
 rcases le_or_gt ((9792+h)*s.1+121279*s.2.1+140865) 18720360 with he|he
 · exact le_max_of_le_left he
 exact le_max_of_le_right (n2yZ hh he)

theorem lam_scale{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:968≤h)(hh:h≤5526):
  (lamMode1 178305 (131071+h) s:ℚ)≤ max 18720360 (((((n2yY h):ℕ):ℚ))*s.1+122199*s.2.1):=by
 exact_mod_cast lam_upper hs hl hh

theorem n2FA{d w h:ℕ}(hw:w≤d)(hh:h≤5526):
  (lamMode1 178305 (131071+h) (d,w,0,w):ℚ) ≤
   max 18720360 (((n2yY h:ℚ)+512)*d+59365*w):=by
 let v:=lamMode1 178305 (131071+h) (d,w,0,w)
 by_cases he:v≤18720360
 · exact le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360)
 apply le_max_of_le_right
 have hv:(18720360:ℚ)<v:=by exact_mod_cast Nat.lt_of_not_le he
 have hc:v≤(9792+h)*d+57026*w+(731971+h):=by
  refine(lamMode1_binary (T:=178305) (k:=131071+h) (s:=(d,w,0,w))).trans ?_
  dsimp only
  rw[Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,
   show 131071+h-121279=9792+h by omega,
   show 131071+h+178305-2*121279=66818+h by omega]
  nlinarith only[congrArg (fun n=>(9792+h)*n) (Nat.sub_add_cancel hw)]
 change (v:ℚ)≤((n2yY h:ℚ)+512)*d+59365*w
 have hd:=Nat.cast_nonneg (α:=ℚ) d
 have hw':=Nat.cast_nonneg (α:=ℚ) w
 unfold n2yY
 split
 · have hm:=Nat.mul_le_mul_right d (show 9792+h≤11003 by omega)
   have hq:(v:ℚ)≤11003*d+57026*w+733182:=by
    exact_mod_cast (show v≤11003*d+57026*w+733182 by omega)
   push_cast
   linarith only[hv,hq,hd,hw']
 split
 · have hm:=Nat.mul_le_mul_right d (show 9792+h≤11478 by omega)
   have hq:(v:ℚ)≤11478*d+57026*w+733657:=by
    exact_mod_cast (show v≤11478*d+57026*w+733657 by omega)
   push_cast
   linarith only[hv,hq,hd,hw']
 have hm:=Nat.mul_le_mul_right d (show 9792+h≤15318 by omega)
 have hq:(v:ℚ)≤15318*d+57026*w+737497:=by
  exact_mod_cast (show v≤15318*d+57026*w+737497 by omega)
 push_cast
 linarith only[hv,hq,hd,hw']

end Koala7014.RevisedJet22J
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Dual
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Iris71.Geo (p7000)
variable{N D n h:ℕ}{x:ℚ}
theorem n4dt{T k:ℕ}{s:Cap4}
  (hn:(lamMode1 T k s:ℚ)≤x)(hx:0<reciprocal x):
  reciprocal x*Kcost1 T k s≤10000:=by
 let l:=lamMode1 T k s
 let D:=129*p7000
 let N:=D-1000*l
 have hm:1000*l<D:=active_lam hn hx
 have hd:N≤D:=Nat.sub_le _ _
 have hN:0<N:=Nat.sub_pos_of_lt hm
 have hq:(274860000:ℚ)*(1-(N:ℚ)/D)≤x:=by
  apply le_trans _ hn
  change _≤(l:ℚ)
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,p7000]
  linarith only[Nat.cast_nonneg (α:=ℚ) l]
 unfold Kcost1
 dsimp only
 rw[Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
 apply max_le
 · norm_num
   have hh:reciprocal x≤10/89:=min_le_left _ _
   linarith only[hh]
 exact reciprocal_scaled hN hd hq
end Iris71.Dual
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
structure Tuning72(P:Phase) (h:ℕ):Prop where
 low:968≤h
 high:h≤5526
 value:(n2yY h)≤P.L₀
 jet:n2y2 h≤P.L
 doubled:2*(59877+n2yY h)≤P.L₂
variable{P:Phase}{h:ℕ}{d w:ℕ}{D x:ℚ}
theorem Tuning72.jet_lam(ht:Tuning72 P h){s:Cap4}(hs:Chamber4 s)
  (hshape:s.2.2.2=s.2.1∧(s.2.2.1=0∨s.2.1≤2*s.2.2.1+1))
  (hd:(s.1:ℚ)≤D)(hw:88024*(s.2.2.2:ℚ)≤28896*D):
  (lamMode1 178305 (131071+h) s:ℚ)≤ max 18720360 (P.L*D):=by
 let v:=lamMode1 178305 (131071+h) s
 by_cases he:v≤18720360
 · exact le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360)
 apply le_max_of_le_right
 have hD:0≤D:=(Nat.cast_nonneg _).trans hd
 refine le_trans (b:=(n2y2 h:ℚ)*D) ?_
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.jet) hD)
 have hv:(18720360:ℚ)<v:=by exact_mod_cast Nat.lt_of_not_le he
 obtain⟨hu,htd,hw',_⟩:=hs
 have hw₀:=(max_le_iff.mp hw').2
 have hc:v≤(9792+h)*s.1+57026*s.2.2.2+768578:=by
  obtain⟨heq,hcase⟩:=hshape
  have hh₀:=congrArg (fun n=>(9792+h)*n) (Nat.sub_add_cancel htd)
  rcases hcase with hf|hf
  · refine(Koala7014.RevisedJet22J.lamMode1_binary
     (T:=178305) (k:=131071+h) (s:=s)).trans ?_
    rw[hf,Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,heq,
     show 131071+h-121279=9792+h by omega,
     show 131071+h+178305-2*121279=66818+h by omega]
    nlinarith only[hh₀,ht.high]
  have ht:2*s.2.2.1≤ s.2.1:=hw₀.trans_eq heq
  have hs':v≤(9792+h)*s.1+57026*s.2.1+704325+64253*(s.2.1-2*s.2.2.1):=by
   refine(Koala7014.RevisedJet22J.lamMode1_pair
    (T:=178305) (k:=131071+h) (s:=s) ⟨heq,ht,hf⟩).trans ?_
   rw[show 131071+h-121279=9792+h by omega,
    show 131071+h+178305-2*121279=66818+h by omega]
   nlinarith only[hh₀,congrArg (fun n=>(66818+h)*n) (Nat.sub_add_cancel ht)]
  omega
 have hh:=ht.high
 change (v:ℚ)≤(n2y2 h:ℚ)*D
 unfold n2y2
 split
 · have hm:=Nat.mul_le_mul_right s.1 (show 9792+h≤11003 by omega)
   have hq:(v:ℚ)≤11003*s.1+57026*s.2.2.2+768578:=by
    exact_mod_cast (show v≤11003*s.1+57026*s.2.2.2+768578 by omega)
   push_cast
   linarith only[hv,hq,hd,hw,hD]
 split
 · have hm:=Nat.mul_le_mul_right s.1 (show 9792+h≤11478 by omega)
   have hq:(v:ℚ)≤11478*s.1+57026*s.2.2.2+768578:=by
    exact_mod_cast (show v≤11478*s.1+57026*s.2.2.2+768578 by omega)
   push_cast
   linarith only[hv,hq,hd,hw,hD]
 have hm:=Nat.mul_le_mul_right s.1 (show 9792+h≤15318 by omega)
 have hq:(v:ℚ)≤15318*s.1+57026*s.2.2.2+768578:=by
  exact_mod_cast (show v≤15318*s.1+57026*s.2.2.2+768578 by omega)
 push_cast
 linarith only[hv,hq,hd,hw,hD]
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{b:K}{G:Decoders}{Γ t:Finset K}
theorem Fibre.n5Au(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(p:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (hx:(lamMode1 178305 (131071+h) s:ℚ)≤ max 18720360 x){W:System}(hW:Good W)
  (hw:∀m∈Quartz71.Census.Slice s,Physical.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  reciprocal x*Γ.card≤ mixed J [W]:=by
 have h₀:=mixed_nonneg (I:=J) (l:=[W]) (by simpa[ProperList] using hW) hd
 rcases (reciprocal_nn x).eq_or_lt with he|he
 · rw[←he,zero_mul];exact h₀
 rcases le_max_iff.mp hx with hx|hx
 · have hl:lamMode1 178305 (131071+h) s≤18720360:=by exact_mod_cast hx
   obtain⟨hl,hk⟩:=Quartz72.Curve.cost_low hl
   have hh:=hf.n2zC hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
   have hg:(Kcost1 178305 (131071+h) s:ℚ)≤89000:=by exact_mod_cast hk
   have hc:reciprocal x≤10/89:=min_le_left _ _
   linarith only[mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
    mul_le_mul_of_nonneg_right hc h₀]
 have hh:=hf.n2zC hd hu hz p ht.low ht.high hΓ hn hch hp (active_lam hx he) hW hw hspan
 have hc:=n4dt hx he
 linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.n2i5(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(p:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)(hp:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hspan:lifted f d w= ⊤):
  reciprocal (P.L*D)*Γ.card≤D*lineH J:=by
 have h₀:=(Nat.cast_nonneg _).trans hD
 let n:=max d w
 have hx:(n:ℚ)≤D:=by
  rw[show n=max d w from rfl,Nat.cast_max]
  exact max_le hD (by linarith only[hw,h₀])
 have hs:lifted f n w= ⊤ :=
  top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
 apply le_trans _ (mixed_frame_line hd hx hw)
 have hh:Chamber4 (caps n w):=caps_chamber (le_max_right _ _)
 apply hf.n5Au hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.jet_lam hh ⟨rfl,Or.inr (by change w≤2*(w/2)+1;omega)⟩ hx hw) (frame_good n w) (frame_value f (caps n w))
 intro q
 exact lifted_le f n w (hs.ge mem_top)
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable{C J:Ideal R}{P:Dual.Phase}{b:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
theorem n0KV(hz:On G b J Γ)(hu:¬ Nonconstant J 0)
  (p:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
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
 apply Quartz72.Curve.decoder_inj hp Quartz72.Curve.value (hΓ hx) (hΓ hy)
 exact(algebraMap BaseField Ω).injective ((he x hx).trans (he y hy).symm)
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C J:Ideal R}{L:List (Ideal R)}{P:Dual.Phase}
variable{b:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
theorem n2rv(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hn:surfaceN C<p7000)(hg:On G b C Γ)(p:n0aC G b t h)
  (ht:Tuning72 P h)(hΓ:Γ⊆t)
  {x y z:ℚ}(hx:0≤x)(hy:7*x≤y)(hz:x≤z)
  (hm:∀J:Ideal R,J.IsPrime→dim J=1→ C≤J→pEquation∈J →
   Nonconstant J 3→Nonconstant J 0→lineN J<p7000 →
   ∀Γ'⊆Γ,On G b J Γ'→x*(Γ':Finset K).card≤y*lineH J+z*lineN J):
  x*Γ.card≤y*(p7000*surfaceH C+surfaceJ C)+z*surfaceN C:=by
 obtain⟨L,hL⟩:=proper_cut hp (graph_proper hi) (show dim C=1+1 from hd)
 have h₁:0≤y:=by linarith only[hx,hy]
 have h₂:=hx.trans hz
 apply le_trans _ (graph_budget hL hp hd hi h₁ h₂)
 apply div_sum hL hp hd (graph_proper hi) hg (fun z _=>pEquation_zero G b z) hx
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=lineH_nn hj'.le
 have hs:=lineN_nn hj'.le
 by_cases h₃:Nonconstant J 3
 · by_cases h₀:Nonconstant J 0
   · have hh:=list_bound (f:=lineN) hj (fun i hi=>lineN_nn (hL.has i hi).2.2.2.le)
     exact hm J hJ hj' hl hf h₃ h₀ (hh.trans_lt ((graph_count hL hp hd hi).trans_lt hn)) Γ' hsub h'
   have hh:=n0KV h' h₀ p ht (hsub.trans hΓ)
   linarith only[mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
    mul_le_mul_of_nonneg_left (lineN_pos hJ hj' h₃) h₂]
 have hh:=vertical hJ hj' hf h₃ h'
 linarith only[mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi
open Koala73.Geometry (dim)
open Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C J:Ideal R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{h d w:ℕ}{D x N:ℚ}
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
theorem Fibre2.samples72(hf₀:Fibre2 C f₀){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hC:C.IsPrime)(hd:dim C=2)
  (hi:seedIdeal C= ⊥)(hz:span (Generic 2) (f₀ '' (frame d w:Set R))= ⊤)
  (h₁:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
  reciprocal (P.L*(δ*D))*Γ.card≤(δ*D)*(p7000*surfaceH C+surfaceJ C)+
   reciprocal (P.L*(δ*D))*surfaceN C:=by
 apply n2rv hC hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
 · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
   apply via_line hj hdJ hs
   intro E _ _ _ _ _ f hf
   rw[hf.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm
   obtain⟨d',w',he,hd',hw',hz'⟩:=hf₀.padded hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
   exact(hf.n2i5 hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
 have he:(1:ℚ)≤d:=by exact_mod_cast h₁
 have hv:reciprocal (P.L*(δ*D))≤10/89:=min_le_left _ _
 rcases hδ with rfl|⟨rfl,_⟩<;>linarith only[hv,he,hD]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Iris71.Dual
open Koala73.Geometry (dim)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{h d w:ℕ}{η τ D:ℚ}
theorem Reading.n3IT(q:Reading C D){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:δ*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (δ*D):=by
 apply via_surface hp hd hi
 intro E _ _ _ _ _ f hf
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E f hf
 have hδ₀:0≤δ:=by rcases hδ with rfl|⟨rfl,_⟩<;>norm_num
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply sheet_span hd.le hL (by positivity) hu
 exact hf.samples72 hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem Reading.n3IS(q:Reading C D)(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D):=by
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 exact q.n3IT (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def n0uB(η τ:ℚ):=(η+2)/(τ-val 215000)
theorem n0uD(hη:η≤18)(hτ:val 900000<τ):
  101/100*n0uB η τ≤3252:=by
 have hp:0<τ-val 215000:=by
  norm_num[val,Certificate.rat,unit] at hτ ⊢
  linarith only[hτ]
 rw[n0uB,←mul_div_assoc]
 apply(div_le_iff₀ hp).mpr
 norm_num[val,Certificate.rat,unit] at hτ hη ⊢
 linarith only[hτ,hη]
theorem Surface.n0uC(s:Surface C)(q:Reading C (n0uB η τ))
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:n0aC G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤18)(hτ:val 900000<τ):
  Iris71.Certificate.Corridor.Auction.Sheets.Card.Cartesian (surfaceSheet C s.size.le Γ.card) P η τ:=
 by
  refine⟨q.n3IS s.prime s.size s.seeds hH hn hg pk ht hΓ hL (n0uD hη hτ),?_⟩
  intro he
  have h₀:=q.n3IT (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.seeds hH hn hg pk ht hΓ hL
   (by change 1*n0uB η τ≤3252;linarith only[show n0uB η τ≤600 from he])
  simpa[n0uB] using h₀
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{J:Ideal R}{N:Net Ω (Fin 5)}{G C d w j:ℕ}
variable{g:Decoders}{b:K}{Γ:Finset K}{h a e:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
variable{f:R →ₐ[Ω] E}
variable{D:ℚ}
theorem Surface.n4fy(hJ:Surface J)(q:Weigh N G C)(ht:j≤N.T)
  (hs:N.V j≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hα:(G+2*C)*88021<(j-N.top J)*(d+1))
  (hβ:(G+2*C)*28892<(j-N.top J)*(w+1)):
  ∀x:Jet3,covered (jetF threeSlots) (idxF threeSlots) d w (J.map (generic slots Ω)) x:=by
 let:=hJ.prime
 obtain⟨u,hu,hd,hc⟩:=hJ.normal_cost q
 have de:(instDecidableEqFin 5)=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[de] at hc
 obtain⟨hp,he⟩:=generic_prime slots hJ.prime (independent_slots hJ.seeds)
 have h₀:=Height.generic_zero slots hJ.prime (independent_slots hJ.seeds) (by simp[hJ.size])
 have hδ:RingHom.ker (geomPoint J)=(J.map (generic slots Ω)).comap (generic slots Ω):=by
  rw[ker_geomPoint,he]
 refine N.cartier q.valid ht (jetF_add threeSlots) (idxF_add threeSlots) (D:=88021) (W:=28892)
  ?_ hp h₀ hδ hu hd ?_ ?_ ?_
 · intro f hf
   have hz:=(box_mem threeSlots).mp (alignBoth.box_le hs (change_mem (Generic 2) (generic slots Ω) hf))
   exact⟨hz.1,hz.2.1⟩
 · rwa[ker_geomPoint]
 · rw[ker_geomPoint]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hα
 · rw[ker_geomPoint]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem Surface.reading72(hJ:Surface J)(q:Weigh N G C)(ht:j≤N.T)
  (hs:N.V j≤boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hD:1≤D)(hc:((G+2*C:ℕ):ℚ)*88024≤((j-N.top J:ℕ):ℚ)*D):
  Reading J D:=by
 have hB:0<G+2*C:=by have:=q.pos;omega
 obtain⟨d,w,h₁,hd,hw,hα,hβ⟩:=cart_floors hB hD hc
 exact⟨fun _ _ _ _ _ _ _ hf=>
  ⟨d,w,h₁,hd,hw,hf.frame_span (hJ.n4fy q ht hs hi hα hβ)⟩⟩
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate.Corridor (value)
variable{J P:Ideal R}{G C M:ℕ}{N:Net Ω (Fin 5)}{E τ s:ℚ}
variable{tab:Layers (value M)}
local notation "unitC" => Atlas71.Physical.factor
theorem WindowSurvey.floor72 (ss : WindowSurvey N G C E tab) : value M ≤ age N C ⊥ := by
  have hh : tab.Width (strip 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.layer i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.vanish ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show liftSystem Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [liftSystem]]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)

theorem WindowSurvey.deep72(ss:WindowSurvey N G C E tab)
  (hp:Surface J)(hl:Later N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:P.IsPrime)(hj:P<J):
  τ≤age N C P:=by
 by_cases hb:P= ⊥
 · rw[hb]
   exact hm.trans ss.floor72
 have h₀:=low_dim hu hb
 have h₁:=dim_strict hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤value 215000+(τ-value 215000)) (hl.2.2.1 P hu hj he)
 exact hc.trans (hl.2.1 P hu hj he)
theorem WindowSurvey.reading72(ss:WindowSurvey N G C E tab)
  (hp:Surface J)(hl:Later N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:τ≤value 5411000)
  (hn:value 900000<τ):Reading J (n0uB E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.deep72 hp hl hm hc hM hlt
 have hb:τ-value 215000≤((j-N.top J:ℕ):ℚ)/unitC C:=
  division_gap ss.scale.fac ha (show age N C J≤value 215000 from hl.1)
 have hu₀:=hu
 have hu:0<τ-value 215000:=sub_pos.mpr (lt_trans (show value 215000<value 900000 by norm_num[value,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤n0uB E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:value 5411000<1:=by norm_num[value,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤value 215000:=Dual.val_nn _
  linarith only[hu₀,hh,hz,ss.scale.large]
 apply hp.reading72 ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,Atlas71.Physical.factor]
  ring
 rw[heq,n0uB,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.large
 change (E+2)*unitC C*(τ-value 215000)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Sheets
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:Decoders}{w:K}{t Γ:Finset K}

variable{ls:List Bin}
theorem sizes(s:Selection N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hp:Surface J)(hm:i.hi≤8420)(he:E≤18)
  (ht:value 900000<τ)(hh:c.hours J=τ-value 215000):
  surfaceJ J≤3490000∧surfaceN J<p7000:=by
 have hnn (a) (ha:a∈c.nodes):=
  secondProjection.pay_nn s.survey.scale.large (show 0≤value 170000 by norm_num[value,rat])
   (c.nonneg a ha) (c.valid a ha)
 have h:=(single_le_sum hnn hj).trans ((max_lt_iff.mp (c.bothList s)).2.le.trans
  (show rat 200 i.hi≤8420/200 by unfold rat;norm_num;linarith only[show(i.hi:ℚ)≤8420 by exact_mod_cast hm]))
 rw[hd,hh] at h
 change (τ-value 215000)*((surfaceJ J+Lines.A*surfaceN J)/(4*Lines.A*Lines.V*E))≤(8420/200) at h
 have ha:0<Lines.A:=by norm_num[Lines.A]
 have hv:0<Lines.V:=by norm_num[Lines.V]
 have he':=s.survey.scale.large
 rw[←mul_div_assoc,div_le_iff₀ (by positivity)] at h
 have h₁:0≤ surfaceJ J:=secondProjection.surf_nn hp
 have h₂:0≤ surfaceN J:=surfaceN_nn hp.size.le
 have hw:685/100000≤τ-value 215000:=by
  norm_num[value,rat] at ht ⊢
  linarith only[ht]
 have h':=(mul_le_mul_of_nonneg_right hw (add_nonneg h₁ (mul_nonneg ha.le h₂))).trans h
 norm_num[Lines.A,Lines.V,p7000] at h' ⊢
 constructor<;>linarith only[h₁,h₂,h',he]

theorem cartesian(s:Selection N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hp:Surface J)(hm:i.hi≤8420)
  (hM:5411000≤M)(ht:value 900000<τ)(hh:c.hours J=τ-value 215000)
  (pk:n0aC g w t h)(tune:Tuning72 p.sheet.law.phase h)
  (hf:Frame p.sheet.law.phase E)(hg:Γ⊆t)(hon:On g w J Γ):
  Card.Cartesian (surfaceSheet J hp.size.le Γ.card) p.sheet.law.phase E τ:=by
 obtain⟨hH,hn⟩:=sizes s c hj hd hp hm hf.slope ht hh
 have hlate:=c.later J hj
 rw[hd,hh] at hlate
 have hstop:=c.stop J hj
 rw[hh] at hstop
 have hc:=hstop.trans (clock_range s.located.valid).2.2.1
 have hu:τ≤value 5411000:=by norm_num[value,rat] at hc ⊢;linarith only[hc]
 have hgap:τ≤value 215000+value j.gap:=by
  have hs:=hc.trans (clock_range s.located.valid').2.2.2
  linarith only[hs]
 have hread:=s.survey.reading72 hp hlate (hu.trans (Dual.val_le.mpr hM)) hgap hu ht
 exact hp.n0uC hread hH hn hon pk tune hg hf.bound hf.slope ht

theorem surfacePay(s:Selection N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hm:i.hi≤8420)
  (hM:5411000≤M){e:Dual.Entry}(hr:OpenAt e r)(hh:c.hours J=e.t-value 215000)
  (pk:n0aC g w t h)(tune:Tuning72 p.sheet.law.phase h)
  (hf:Frame p.sheet.law.phase E)(hg:Γ⊆t)(hon:On g w J Γ):
  p.sheet.law.phase.cart r*max 0 (((Γ.card:ℚ)-surfaceLoss J)/Lines.scale)
   ≤ firstProjection.payment E (value 170000) (c.hours J) J (c.dim J):=by
 have q:=c.valid J hj
 rw[hd] at q
 have hp:Surface J:=(q.resolve_left (by simp)).2
 have hcart:=cartesian s c hj hd hp hm hM hr.1 hh pk tune hf hg hon
 have hbound:=hcart.bound hf hr
 unfold Card.q at hbound
 rw[hd,hh]
 change _≤(e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/norm E)
 rw[←mul_div_assoc]
 exact hbound
end Iris71.Certificate.Corridor.Auction.Sheets
end
end
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:Decoders}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}

/-- For a common parent, debit exactly one surface or line error per child. -/
def Children.loss(c:Children N C i j)(J:Ideal R):=
 if c.dim J=1 then surfaceLoss J else Lines.charge J (c.hours J)

def Children.samples(c:Children N C i j)(J:Ideal R)(Γ:Finset K):=
 max 0 (((Γ.card:ℚ)-c.loss J)/Lines.scale)

def Children.pay(c:Children N C i j)(E:ℚ)(J:Ideal R):=
 firstProjection.payment E (value 170000) (c.hours J) J (c.dim J)

structure Batch(c:Children N C i j) (g:Decoders) (w:K) (t:Finset K)
  (E:ℚ)(e:Dual.Entry) where
 nodes:Finset (Ideal R)
 some:nodes⊆c.nodes
 fibre:Ideal R→Finset K
 subset:∀J∈nodes,fibre J⊆t
 onCurve:∀J∈nodes,On g w J (fibre J)
 time:∀J∈nodes,c.hours J=e.t-value 215000
 count:value 900000<e.t→e.N≤ ∑J∈nodes,c.samples J (fibre J)
 price:(∑J∈nodes,c.pay E J)≤e.Q

structure Service(g:Decoders) (w:K) (t:Finset K) (N:Net Ω (Fin 5))
  (C:ℕ)(i j:Bin)(E:ℚ)(p:QuotePanel):Prop where
 lines:Lines.LinePaid g w t N C i j E p
 face:∀(c:Children N C i j) (J:Ideal R),J∈c.nodes→c.dim J=1 →
  ∀Γ⊆t,On g w J Γ→ ∀(e:Dual.Entry) r,OpenAt e r→c.hours J=e.t-value 215000 →
  p.sheet.law.phase.cart r*c.samples J Γ≤c.pay E J

theorem service(pk:n0aC g w t h)(tune:Tuning72 p.sheet.law.phase h)
  (frame:Sheets.Frame p.sheet.law.phase E)(hM:5411000≤M)(hm:i.hi≤8100)
  (s:Selection N G C E L f (Settlement.lane laneNo) i j)(fit:Fitted p i base E):
  Service g w t N C i j E p:=by
 refine⟨Lines.priced pk tune.low tune.high s fit,?_⟩
 intro c J hj hd Γ hg hon e r hr hh
 unfold Children.samples Children.loss
 rw[if_pos hd]
 exact Sheets.surfacePay s c hj hd (hm.trans (by decide)) hM hr hh pk tune frame hg hon

theorem Batch.paid(u:Batch c g w t E e)(q:Service g w t N C i j E p)
  {d:ℚ→ℚ}(hx:∀J∈u.nodes,c.dim J=1→ ∀r,OpenAt e r →
   d r*c.samples J (u.fibre J)≤c.pay E J):
  p.sheet.law.Paid e d:=by
 intro r hr
 have hl:0≤p.sheet.law.limit r:=by
  unfold Tariff.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.sheet.law.receipt (d r) r:=
  le_min hl (le_max_of_le_left (p.sheet.law.phase.cart_nn hr.2.1.le))
 apply(mul_le_mul_of_nonneg_left (u.count hr.1) hp).trans
 apply le_trans _ u.price
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.samples J (u.fibre J):=le_max_left ..
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hours J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hours J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) hh r hr.2.1 hh'
   simpa only[Children.samples,Children.loss,Children.pay,hd,zero_ne_one,if_false,
    Lines.adjusted,Lines.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
   rw[max_mul_of_nonneg _ _ hn]
   exact max_le (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr
    (u.time J hj)) (hx J hj hd r hr)

theorem Batch.plain(u:Batch c g w t E e)(q:Service g w t N C i j E p):
  p.sheet.law.Paid e (fun _=>0):=by
 apply u.paid q
 intro J hj hd r hr
 exact(mul_le_mul_of_nonneg_right (p.sheet.law.phase.cart_nn hr.2.1.le)
  (show 0≤c.samples J (u.fibre J) by exact le_max_left ..)).trans
  (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr (u.time J hj))
end
section
open Iris71.Geo Iris71.Dual
open Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{E:ℚ}{g:Decoders}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}

def Qualified(p:QuotePanel)(E:ℚ)(height:ℕ):Prop:=
 let P:=p.sheet.law.phase
 Sheets.GoodFrame P E∧p.sheet.law.hi≤8100 ∧
 (n2yY height)≤P.L₀∧n2y2 height≤P.L ∧
 2*(59877+n2yY height)≤P.L₂
instance (p:QuotePanel) (E:ℚ) (height:ℕ):Decidable (Qualified p E height):=by
 unfold Qualified;dsimp only;infer_instance

theorem Qualified.service(u:Qualified p E height)(lo:968≤h)
  (hi:h≤5526)(hh:h≤height)(pk:n0aC g w t h)
  (s:Selection N G C E L f (Settlement.lane laneNo) i j)(fit:Fitted p i base E)
  (hM:5411000≤M):Service g w t N C i j E p:=by
 obtain⟨hf,hm,ha,hb,hc⟩:=u
 have hjc:=n2y1 hh
 have hjFrame:=n2y3 hh
 have ht:Tuning72 p.sheet.law.phase h:=⟨lo,hi,by omega,by omega,by omega⟩
 exact Auction.service pk ht (Sheets.frame hf) hM (fit.1.symm.trans_le hm) s fit

end
end Iris71.Certificate.Corridor.Auction
end
