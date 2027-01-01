import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.Sky105
import ProximityPrize.SubmissionLower.AxisBook0
import ProximityPrize.SubmissionLower.AxisBook1
import ProximityPrize.SubmissionLower.AxisBook2
import ProximityPrize.SubmissionLower.AxisBook3
import ProximityPrize.SubmissionLower.AxisBook4
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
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
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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
 input:∃t h,nae0 G w t h∧1075≤h∧h≤5547∧Γ⊆t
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
 exact hf.nA9V h.size.le h.value h.samples p hl hh hΓ h.small hs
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
 have hh':=nw8f e hs
 rw[hx,hy] at hh'
 have hh'':=hf.nw8e h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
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
open Iris71.Geo Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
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
theorem regular(hr:Ready p.sheet.law E)(hp:nae0 g w t h)
  (lo:1075≤h)(hi:h≤5547)(hg:Γ⊆t)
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
theorem pricedList{ls:List Bin}(hp:nae0 g w t h)(lo:1075≤h)(hi:h≤5547)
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
theorem priced(hp:nae0 g w t h)(lo:1075≤h)(hi:h≤5547)
  (s:Selection N G C E L f (Settlement.lane laneNo) i j)(fit:Fitted p i base E):
  LinePaid g w t N C i j E p:=by
 obtain⟨hh,_,_,_,_,_,hr,_⟩:=fit
 exact pricedList hp lo hi s hh hr
end Lines
end Iris71.Certificate.Corridor.Auction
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
def naq4(h:ℕ):ℕ:=if h≤1256 then 11146 else if h≤1747 then 11641 else 15470
theorem na55{a b:ℕ}(h:a≤b):naq4 a≤naq4 b:=by
 unfold naq4
 split_ifs<;>omega
def naV0(h:ℕ):ℕ:=
 if h≤1256 then 30996 else if h≤1747 then 31571 else 35534
theorem na56{a b:ℕ}(h:a≤b):naV0 a≤naV0 b:=by
 unfold naV0
 split_ifs<;>omega
theorem npg2(h:ℕ):naq4 h≤naV0 h:=by
 unfold naq4 naV0
 split_ifs<;>omega
theorem npg1{h d w:ℕ}(hh:h≤5547)
  (he:18720360<(9806+h)*d+121265*w+140879):
  (9806+h)*d+121265*w+140879≤naq4 h*d+122185*w:=by
 unfold naq4
 split
 · have hu:=Nat.mul_le_mul_right d (show 9806+h≤11062 by omega)
   omega
 split
 · have hu:=Nat.mul_le_mul_right d (show 9806+h≤11553 by omega)
   omega
 have hu:=Nat.mul_le_mul_right d (show 9806+h≤15353 by omega)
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
theorem lam_upper{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:1075≤h)(hh:h≤5547):
  lamMode1 178295 (131071+h) s≤ max 18720360 (((naq4 h))*s.1+122185*s.2.1):=by
 have hx:(131071+h-121265)*(s.1-s.2.1)+140879+(131071+h)*s.2.1 =
   (9806+h)*s.1+121265*s.2.1+140879:=by
  rw[show 131071+h-121265=9806+h by omega]
  nlinarith only[congrArg (fun x=>(9806+h)*x) (Nat.sub_add_cancel hs)]
 apply le_trans (lamMode1_intersection (T:=178295) (k:=131071+h) (s:=s))
 rw[hx]
 rcases le_or_gt ((9806+h)*s.1+121265*s.2.1+140879) 18720360 with he|he
 · exact le_max_of_le_left he
 exact le_max_of_le_right (npg1 hh he)
theorem lam_scale{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:1075≤h)(hh:h≤5547):
  (lamMode1 178295 (131071+h) s:ℚ)≤ max 18720360 (((((naq4 h):ℕ):ℚ))*s.1+122185*s.2.1):=by
 exact_mod_cast lam_upper hs hl hh
theorem npx9{d w h:ℕ}(hw:w≤d)(hh:h≤5547):
  (lamMode1 178295 (131071+h) (d,w,0,w):ℚ) ≤
   max 18720360 (((naq4 h:ℚ)+513)*d+59370*w):=by
 let v:=lamMode1 178295 (131071+h) (d,w,0,w)
 by_cases he:v≤18720360
 · exact le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360)
 apply le_max_of_le_right
 have hv:(18720360:ℚ)<v:=by exact_mod_cast Nat.lt_of_not_le he
 have hc:v≤(9806+h)*d+57030*w+(732003+h):=by
  refine(lamMode1_binary (T:=178295) (k:=131071+h) (s:=(d,w,0,w))).trans ?_
  dsimp only
  rw[Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,
   show 131071+h-121265=9806+h by omega,
   show 131071+h+178295-2*121265=66836+h by omega]
  nlinarith only[congrArg (fun n=>(9806+h)*n) (Nat.sub_add_cancel hw)]
 change (v:ℚ)≤((naq4 h:ℚ)+513)*d+59370*w
 have hd:=Nat.cast_nonneg (α:=ℚ) d
 have hw':=Nat.cast_nonneg (α:=ℚ) w
 unfold naq4
 split
 · have hm:=Nat.mul_le_mul_right d (show 9806+h≤11062 by omega)
   have hq:(v:ℚ)≤11062*d+57030*w+733259:=by
    exact_mod_cast (show v≤11062*d+57030*w+733259 by omega)
   push_cast
   linarith only[hv,hq,hd,hw']
 split
 · have hm:=Nat.mul_le_mul_right d (show 9806+h≤11553 by omega)
   have hq:(v:ℚ)≤11553*d+57030*w+733750:=by
    exact_mod_cast (show v≤11553*d+57030*w+733750 by omega)
   push_cast
   linarith only[hv,hq,hd,hw']
 have hm:=Nat.mul_le_mul_right d (show 9806+h≤15353 by omega)
 have hq:(v:ℚ)≤15353*d+57030*w+737550:=by
  exact_mod_cast (show v≤15353*d+57030*w+737550 by omega)
 push_cast
 linarith only[hv,hq,hd,hw']
end Koala7014.RevisedJet22J
noncomputable section
namespace Iris71.Dual
set_option backward.isDefEq.respectTransparency false
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Iris71.Geo (p7000)
variable{N D n h:ℕ}{x:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
/-- A short range beside the transition can use the ceiling before rounding up. -/
def nc7g(v x:ℚ):Prop:=
 v≤ max 18720360 x∨v≤20000000∧v≤x+38000
private theorem nB0t{e:ℚ}(h:37/40≤e):
  (40000*(1+e)+1)*(e+139/1000000)^2 ≤
   40010*(1+(e+139/1000000))*e^2:=by
 let t:=e-37/40
 have ht:0≤t:=sub_nonneg.mpr h
 have he:e=t+37/40:=by unfold t;ring
 rw[he]
 linarith only[ht,sq_nonneg t,show(0:ℚ)≤t^3 by positivity]
private theorem nB0v(hn:0<N)(hd:N≤D)
  (he:(37:ℚ)/40≤(N:ℚ)/D)
  (hx:(274860000:ℚ)*(1-((N:ℚ)/D+139/1000000))≤x):
  reciprocal x*((40000*D*(D+N)+N*N-1)/(N*N):ℕ)≤10000:=by
 let e:=(N:ℚ)/D
 let z:=e+139/1000000
 let m:=(40000*D*(D+N)+N*N-1)/(N*N)
 have hd₀:0<D:=hn.trans_le hd
 have pe:0<e:=by unfold e;positivity
 have hz:0<z:=by unfold z;positivity
 have h₁:reciprocal x≤z^2/(4001/1000*(1+z)):=by
  apply(reciprocal_anti hx).trans
  unfold reciprocal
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
  nB0t he
 apply(mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 apply le_of_mul_le_mul_right _ (sq_pos_of_pos pe)
 linarith only[h₃,mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)]
theorem nB0u{T k:ℕ}{s:Cap4}
  (hn:(lamMode1 T k s:ℚ)≤20000000)
  (hz:(lamMode1 T k s:ℚ)≤x+38000)(hx:0<reciprocal x):
  1000*lamMode1 T k s<129*p7000∧reciprocal x*Kcost1 T k s≤10000:=by
 let l:=lamMode1 T k s
 let D:=129*p7000
 let N:=D-1000*l
 have hl:l≤20000000:=by exact_mod_cast hn
 have hm:1000*l<D:=by unfold D p7000;omega
 have hd:N≤D:=Nat.sub_le _ _
 have hN:0<N:=Nat.sub_pos_of_lt hm
 have he:(37:ℚ)/40≤(N:ℚ)/D:=by
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,p7000]
  change (l:ℚ)≤20000000 at hn
  linarith only[hn]
 have hq:(274860000:ℚ)*(1-((N:ℚ)/D+139/1000000))≤x:=by
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,p7000]
  change (l:ℚ)≤x+38000 at hz
  linarith only[hz,Nat.cast_nonneg (α:=ℚ) l]
 refine⟨hm,?_⟩
 unfold Kcost1
 dsimp only
 rw[Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
 apply max_le
 · norm_num
   have h:reciprocal x≤10/89:=min_le_left _ _
   linarith only[h]
 exact nB0v hN hd he hq
theorem nw8c{T k:ℕ}{s:Cap4}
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
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
structure Tuning72(P:Phase) (h:ℕ):Prop where
 low:1075≤h
 high:h≤5547
 value:(naq4 h)≤P.L₀
 jet:naV0 h≤P.L
 doubled:2*(59883+naq4 h)≤P.L₂
variable{P:Phase}{h:ℕ}{d w:ℕ}{D x:ℚ}
theorem Tuning72.jet_lam(ht:Tuning72 P h){s:Cap4}(hs:Chamber4 s)
  (hshape:s.2.2.2=s.2.1∧(s.2.2.1=0∨s.2.1≤2*s.2.2.1+1))
  (hd:(s.1:ℚ)≤D)(hw:88024*(s.2.2.2:ℚ)≤28896*D):
  nc7g (lamMode1 178295 (131071+h) s:ℚ) (P.L*D):=by
 let v:=lamMode1 178295 (131071+h) s
 by_cases he:v≤18720360
 · exact Or.inl (le_max_of_le_left (by exact_mod_cast he:(v:ℚ)≤18720360))
 have hD:0≤D:=(Nat.cast_nonneg _).trans hd
 by_cases done:(v:ℚ)≤P.L*D
 · exact Or.inl (le_max_of_le_right done)
 have hbase:(naV0 h:ℚ)*D≤P.L*D:=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.jet) hD
 right
 have hv:(18720360:ℚ)<v:=by exact_mod_cast Nat.lt_of_not_le he
 obtain⟨hu,htd,hw',_⟩:=hs
 have hw₀:=(max_le_iff.mp hw').2
 have hc:v≤(9806+h)*s.1+57030*s.2.2.2+768630:=by
  obtain⟨heq,hcase⟩:=hshape
  have hh₀:=congrArg (fun n=>(9806+h)*n) (Nat.sub_add_cancel htd)
  rcases hcase with hf|hf
  · refine(Koala7014.RevisedJet22J.lamMode1_binary
     (T:=178295) (k:=131071+h) (s:=s)).trans ?_
    rw[hf,Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,heq,
     show 131071+h-121265=9806+h by omega,
     show 131071+h+178295-2*121265=66836+h by omega]
    nlinarith only[hh₀,ht.high]
  have ht:2*s.2.2.1≤ s.2.1:=hw₀.trans_eq heq
  have hs':v≤(9806+h)*s.1+57030*s.2.1+704395+64235*(s.2.1-2*s.2.2.1):=by
   refine(Koala7014.RevisedJet22J.lamMode1_pair
    (T:=178295) (k:=131071+h) (s:=s) ⟨heq,ht,hf⟩).trans ?_
   rw[show 131071+h-121265=9806+h by omega,
    show 131071+h+178295-2*121265=66836+h by omega]
   nlinarith only[hh₀,congrArg (fun n=>(66836+h)*n) (Nat.sub_add_cancel ht)]
  omega
 have hh:=ht.high
 change (v:ℚ)≤20000000∧(v:ℚ)≤P.L*D+38000
 unfold naV0 at hbase
 split at hbase
 · have hm:=Nat.mul_le_mul_right s.1 (show 9806+h≤11062 by omega)
   have hq:(v:ℚ)≤11062*s.1+57030*s.2.2.2+768630:=by
    exact_mod_cast (show v≤11062*s.1+57030*s.2.2.2+768630 by omega)
   push_cast at hbase
   constructor<;>linarith only[hv,hq,hd,hw,hD,hbase,done]
 split at hbase
 · have hm:=Nat.mul_le_mul_right s.1 (show 9806+h≤11553 by omega)
   have hq:(v:ℚ)≤11553*s.1+57030*s.2.2.2+768630:=by
    exact_mod_cast (show v≤11553*s.1+57030*s.2.2.2+768630 by omega)
   push_cast at hbase
   exfalso
   linarith only[hv,hq,hd,hw,hD,hbase,done]
 have hm:=Nat.mul_le_mul_right s.1 (show 9806+h≤15353 by omega)
 have hq:(v:ℚ)≤15353*s.1+57030*s.2.2.2+768630:=by
  exact_mod_cast (show v≤15353*s.1+57030*s.2.2.2+768630 by omega)
 push_cast at hbase
 exfalso
 linarith only[hv,hq,hd,hw,hD,hbase,done]
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{b:K}{G:Decoders}{Γ t:Finset K}
theorem Fibre.nb1v(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(p:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (hx:nc7g (lamMode1 178295 (131071+h) s:ℚ) x){W:System}(hW:Good W)
  (hw:∀m∈Quartz71.Census.Slice s,Physical.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  reciprocal x*Γ.card≤ mixed J [W]:=by
 have h₀:=mixed_nonneg (I:=J) (l:=[W]) (by simpa[ProperList] using hW) hd
 rcases (reciprocal_nn x).eq_or_lt with he|he
 · rw[←he,zero_mul];exact h₀
 rcases hx with hx | ⟨hs,hs'⟩
 case inr=>
  obtain⟨act,cost⟩:=nB0u hs hs' he
  have hh:=hf.nbn2 hd hu hz p ht.low ht.high hΓ hn hch hp act hW hw hspan
  linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right cost h₀]
 rcases le_max_iff.mp hx with hx|hx
 · have hl:lamMode1 178295 (131071+h) s≤18720360:=by exact_mod_cast hx
   obtain⟨hl,hk⟩:=Quartz72.Curve.cost_low hl
   have hh:=hf.nbn2 hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
   have hg:(Kcost1 178295 (131071+h) s:ℚ)≤89000:=by exact_mod_cast hk
   have hc:reciprocal x≤10/89:=min_le_left _ _
   linarith only[mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
    mul_le_mul_of_nonneg_right hc h₀]
 have hh:=hf.nbn2 hd hu hz p ht.low ht.high hΓ hn hch hp (active_lam hx he) hW hw hspan
 have hc:=nw8c hx he
 linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.nns9(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(p:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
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
 apply hf.nb1v hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.jet_lam hh ⟨rfl,Or.inr (by change w≤2*(w/2)+1;omega)⟩ hx hw) (frame_good n w) (frame_value f (caps n w))
 intro q
 exact lifted_le f n w (hs.ge mem_top)
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open MvPolynomial (aeval)
variable{C J:Ideal R}{P:Dual.Phase}{b:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem na7K(hz:On G b J Γ)(hu:¬ Nonconstant J 0)
  (p:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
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
end
section
variable{C J:Ideal R}{L:List (Ideal R)}{P:Dual.Phase}
variable{b:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem nc2Q(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hn:surfaceN C<p7000)(hg:On G b C Γ)(p:nae0 G b t h)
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
   have hh:=na7K h' h₀ p ht (hsub.trans hΓ)
   linarith only[mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
    mul_le_mul_of_nonneg_left (lineN_pos hJ hj' h₃) h₂]
 have hh:=vertical hJ hj' hf h₃ h'
 linarith only[mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end
end
section
open Module Submodule Atlas71.Multi
open Koala73.Geometry (dim)
open Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C J:Ideal R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{h d w:ℕ}{D x N:ℚ}
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Fibre2.samples72(hf₀:Fibre2 C f₀){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hC:C.IsPrime)(hd:dim C=2)
  (hi:seedIdeal C= ⊥)(hz:span (Generic 2) (f₀ '' (frame d w:Set R))= ⊤)
  (h₁:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t):
  reciprocal (P.L*(δ*D))*Γ.card≤(δ*D)*(p7000*surfaceH C+surfaceJ C)+
   reciprocal (P.L*(δ*D))*surfaceN C:=by
 apply nc2Q hC hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
 · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
   apply via_line hj hdJ hs
   intro E _ _ _ _ _ f hf
   rw[hf.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm
   obtain⟨d',w',he,hd',hw',hz'⟩:=hf₀.padded hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
   exact(hf.nns9 hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
 have he:(1:ℚ)≤d:=by exact_mod_cast h₁
 have hv:reciprocal (P.L*(δ*D))≤10/89:=min_le_left _ _
 rcases hδ with rfl|⟨rfl,_⟩<;>linarith only[hv,he,hD]
end
section
open Module Submodule Atlas71.Multi Iris71.Dual
open Koala73.Geometry (dim)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{h d w:ℕ}{η τ D:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Reading.ne6a(q:Reading C D){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:δ*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (δ*D):=by
 apply via_surface hp hd hi
 intro E _ _ _ _ _ f hf
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E f hf
 have hδ₀:0≤δ:=by rcases hδ with rfl|⟨rfl,_⟩<;>norm_num
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply sheet_span hd.le hL (by positivity) hu
 exact hf.samples72 hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem Reading.nuk9(q:Reading C D)(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D):=by
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 exact q.ne6a (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def naZ6(η τ:ℚ):=(η+2)/(τ-val 215000)
theorem nb2a(hη:η≤18)(hτ:val 900000<τ):
  101/100*naZ6 η τ≤3252:=by
 have hp:0<τ-val 215000:=by
  norm_num[val,Certificate.rat,unit] at hτ ⊢
  linarith only[hτ]
 rw[naZ6,←mul_div_assoc]
 apply(div_le_iff₀ hp).mpr
 norm_num[val,Certificate.rat,unit] at hτ hη ⊢
 linarith only[hτ,hη]
theorem Surface.niE0(s:Surface C)(q:Reading C (naZ6 η τ))
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:nae0 G b t h)(ht:Tuning72 P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤18)(hτ:val 900000<τ):
  Iris71.Certificate.Corridor.Auction.Sheets.Card.Cartesian (surfaceSheet C s.size.le Γ.card) P η τ:=
 by
  refine⟨q.nuk9 s.prime s.size s.seeds hH hn hg pk ht hΓ hL (nb2a hη hτ),?_⟩
  intro he
  have h₀:=q.ne6a (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.seeds hH hn hg pk ht hΓ hL
   (by change 1*naZ6 η τ≤3252;linarith only[show naZ6 η τ≤600 from he])
  simpa[naZ6] using h₀
end
section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
section
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{J:Ideal R}{N:Net Ω (Fin 5)}{G C d w j:ℕ}
variable{g:Decoders}{b:K}{Γ:Finset K}{h a e:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
variable{f:R →ₐ[Ω] E}
variable{D:ℚ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem Surface.nxb7(hJ:Surface J)(q:Weigh N G C)(ht:j≤N.T)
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
  ⟨d,w,h₁,hd,hw,hf.frame_span (hJ.nxb7 q ht hs hi hα hβ)⟩⟩
end
section
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate.Corridor (value)
variable{J P:Ideal R}{G C M:ℕ}{N:Net Ω (Fin 5)}{E τ s:ℚ}
variable{tab:Layers (value M)}
local notation "unitC" => Atlas71.Physical.factor
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem WindowSurvey.nna5 (ss : WindowSurvey N G C E tab) : value M ≤ age N C ⊥ := by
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
   exact hm.trans ss.nna5
 have h₀:=low_dim hu hb
 have h₁:=dim_strict hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤value 215000+(τ-value 215000)) (hl.2.2.1 P hu hj he)
 exact hc.trans (hl.2.1 P hu hj he)
theorem WindowSurvey.reading72(ss:WindowSurvey N G C E tab)
  (hp:Surface J)(hl:Later N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:τ≤value 5411000)
  (hn:value 900000<τ):Reading J (naZ6 E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.deep72 hp hl hm hc hM hlt
 have hb:τ-value 215000≤((j-N.top J:ℕ):ℚ)/unitC C:=
  division_gap ss.scale.fac ha (show age N C J≤value 215000 from hl.1)
 have hu₀:=hu
 have hu:0<τ-value 215000:=sub_pos.mpr (lt_trans (show value 215000<value 900000 by norm_num[value,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤naZ6 E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:value 5411000<1:=by norm_num[value,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤value 215000:=Dual.val_nn _
  linarith only[hu₀,hh,hz,ss.scale.large]
 apply hp.reading72 ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,Atlas71.Physical.factor]
  ring
 rw[heq,naZ6,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.large
 change (E+2)*unitC C*(τ-value 215000)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end
end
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
  (pk:nae0 g w t h)(tune:Tuning72 p.sheet.law.phase h)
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
 exact hp.niE0 hread hH hn hon pk tune hg hf.bound hf.slope ht
theorem surfacePay(s:Selection N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hm:i.hi≤8420)
  (hM:5411000≤M){e:Dual.Entry}(hr:OpenAt e r)(hh:c.hours J=e.t-value 215000)
  (pk:nae0 g w t h)(tune:Tuning72 p.sheet.law.phase h)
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
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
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
theorem service(pk:nae0 g w t h)(tune:Tuning72 p.sheet.law.phase h)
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
 (naq4 height)≤P.L₀∧naV0 height≤P.L ∧
 2*(59883+naq4 height)≤P.L₂
instance (p:QuotePanel) (E:ℚ) (height:ℕ):Decidable (Qualified p E height):=by
 unfold Qualified;dsimp only;infer_instance
theorem Qualified.service(u:Qualified p E height)(lo:1075≤h)
  (hi:h≤5547)(hh:h≤height)(pk:nae0 g w t h)
  (s:Selection N G C E L f (Settlement.lane laneNo) i j)(fit:Fitted p i base E)
  (hM:5411000≤M):Service g w t N C i j E p:=by
 obtain⟨hf,hm,ha,hb,hc⟩:=u
 have hjc:=na55 hh
 have hjFrame:=na56 hh
 have ht:Tuning72 p.sheet.law.phase h:=⟨lo,hi,by omega,by omega,by omega⟩
 exact Auction.service pk ht (Sheets.frame hf) hM (fit.1.symm.trans_le hm) s fit
end
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option linter.all false
set_option Elab.async false
namespace SparseRibbonPort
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
end SparseRibbonPort
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 64000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual
variable {b : Bounds} {u : Ticket} {n x y a k : ℕ} {N E : ℚ} {w : ℕ → Bounds}
def height (E : ℚ) (x y i : ℕ) (s : ℚ) :=
  floorG E x y/2 + E*Plane.a θ*i/(2*s)
structure Bid (r : Bounds) (E : ℚ) (x y a k : ℕ) (N : ℚ) : Prop where
  cls : r.family = family x y k
  limit : N ≤ val r.fee
  G : val r.G ≤ floorG E x y
  H : val r.H ≤ height E x y k Lines.B
  J : val r.J ≤ height E x y a Lines.A
  g : val r.g*N ≤ floorG E x y
  h : val r.h*N ≤ height E x y k Lines.B
  j : val r.j*N ≤ height E x y a Lines.A
  paid : r.z = 0 ∨ (Plane.fee θ x y / θ + 1 ≤ r.tick ∧ val r.z*N ≤ Lines.B*Plane.fee θ x y)
def test (r : Bounds) (u : Ticket) (n : ℕ) :=
  decide (r.family = family u.x u.y u.bl ∧ family u.x u.y u.bl = family u.x u.y u.bh ∧
    u.rate ≤ r.fee) &&
  entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (1000*88024) &&
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 276800 u.bl) (1000*denominatorSide 276800) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3120000 u.al) (1000*denominatorSide 3120000) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y + 28896 ≤ r.tick*28896) &&
      entryOK 0 r.z u.rate (276800*numeratorF u.x u.y) (88024*88024)))
theorem front_num (n d x y k : ℕ) :
    height ((n:ℚ)/d) x y k Lines.B =
      (↑(n*numeratorSide x y 276800 k):ℚ)/↑(d*denominatorSide 276800) := by
  unfold height floorG Plane.fee Plane.a θ Lines.B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem back_num (n d x y a : ℕ) :
    height ((n:ℚ)/d) x y a Lines.A =
      (↑(n*numeratorSide x y 3120000 a):ℚ)/↑(d*denominatorSide 3120000) := by
  unfold height floorG Plane.fee Plane.a θ Lines.A numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem test.sound (h : test b u n = true) :
    Bid b (↑n/1000) u.x u.y u.al u.bl (val u.rate) ∧
    family u.x u.y u.bl = family u.x u.y u.bh := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc,hf,hn⟩,hg⟩,hh⟩,hj⟩,hz⟩ := h
  have hg' := entryOK_spec hg (by decide)
  have hh' := entryOK_spec hh (by decide)
  have hj' := entryOK_spec hj (by decide)
  rw [← g_num] at hg'
  rw [← front_num] at hh'
  rw [← back_num] at hj'
  norm_num only [Nat.cast_ofNat] at hg' hh' hj'
  refine ⟨⟨hc,val_le.mpr hn,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
  rcases hz with hz|⟨hz,hk⟩
  · exact .inl hz
  refine .inr ⟨?_,?_⟩
  · rw [fee_num]
    have h₀ := Nat.cast_le (α := ℚ) |>.mpr hz
    norm_num [θ] at h₀ ⊢
    linarith only [h₀]
  have he := (entryOK_spec hk (by decide)).2
  rw [fee_num,Lines.B,div_mul_div_comm]
  push_cast at he
  norm_num
  exact he
variable {x' y' a' k' : ℕ} {N' : ℚ}
theorem Bid.relax (h : Bid b E x' y' a' k' N') (he : 0 ≤ E)
    (hp : b.family = family x y k)
    (hf : Plane.fee θ x' y' ≤ Plane.fee θ x y) (ha : a' ≤ a) (hk : k' ≤ k) (hn : N ≤ N')
    (hz : b.z = 0 ∨ Plane.fee θ x y ≤ Plane.fee θ x' y' ∨ Plane.fee θ x y / θ + 1 ≤ b.tick) :
    Bid b E x y a k N := by
  have hg : floorG E x' y' ≤ floorG E x y := mul_le_mul_of_nonneg_left hf he
  have hq := div_le_div_of_nonneg_right hg (by norm_num : (0:ℚ) ≤ 2)
  have hu := mul_nonneg he Dual.slope.ap.le
  have hh : height E x' y' k' Lines.B ≤ height E x y k Lines.B :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu) (by norm_num [Lines.B]))
  have hj : height E x' y' a' Lines.A ≤ height E x y a Lines.A :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu) (by norm_num [Lines.A]))
  refine ⟨hp,hn.trans h.limit,h.G.trans hg,h.H.trans hh,h.J.trans hj,
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
  rcases h.paid with hz'|⟨h₁,h₂⟩
  · exact .inl hz'
  rcases hz with hz'|hz'
  · exact .inl hz'
  have hb : Plane.fee θ x y / θ + 1 ≤ b.tick := by
    rcases hz' with hz'|hz'
    · exact (add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
    exact hz'
  exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
    (h₂.trans (mul_le_mul_of_nonneg_left hf (by norm_num [Lines.B])))⟩
def trace (w : ℕ → Bounds) (accept : Bounds → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,j,m =>
    let u := w j
    if u.l = 0 then accept u else
    trace w accept d (if m%2=0 then u.l else u.r) (m/2)
theorem trace.sound {accept : Bounds → Bool} {d j m : ℕ}
    (q : trace w accept d j m = true) :
    ∃ i, Path w i j ∧ accept (w i) = true := by
  induction d generalizing j m with
  | zero => contradiction
  | succ d ih =>
    simp only [trace] at q
    split at q
    · exact ⟨j,Path.leaf (by assumption),q⟩
    rename_i h
    split at q
    · obtain ⟨i,p,he⟩ := ih q
      exact ⟨i,.left h p,he⟩
    obtain ⟨i,p,he⟩ := ih q
    exact ⟨i,.right h p,he⟩
def accepts (w : ℕ → Bounds) (n : ℕ) (u : Ticket) (z : ℕ) :=
  trace w (fun r => test r u n) 16 (firstTag (4+z%4)) (z/4)
def Covered (w : ℕ → Bounds) (E : ℚ) (x y a k : ℕ) (N : ℚ) :=
  ∃ j i, 4 ≤ j ∧ j ≤ 7 ∧ Path w i (firstTag j) ∧ Bid (w i) E x y a k N
theorem accepts.sound {z : ℕ}
    (h : accepts w n u z = true) (hu : u.covers x y a k) (hn : N ≤ val u.rate) :
    Covered w (↑n/1000) x y a k N := by
  obtain ⟨i,hp,ht⟩ := trace.sound h
  obtain ⟨b,he⟩ := test.sound ht
  have hc := hu.cls he
  obtain ⟨rfl,rfl,ha,_,hk,_⟩ := hu
  exact ⟨4+z%4,i,by omega,by omega,hp,
    b.relax (by positivity) (b.cls.trans hc.symm) le_rfl ha hk hn (.inr (.inl le_rfl))⟩
end Iris71.Certificate.Corridor.Auction.Port
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual
variable {w : ℕ → Bounds} {n x y a k : ℕ} {N : ℚ}
structure Panel where
  book : Book
  select : ℕ → ℕ
  edge : ℕ
  guard : ℕ
def ndl3 : Ticket := ⟨6,6,1,1,1,1,26500000000⟩
def nen2 (wide : Bool) : Ticket := ⟨if wide then 21 else 17,1,1,1,1,1,26500000000⟩
def Panel.border (s : Panel) (w : ℕ → Bounds) (n : ℕ) :=
  trace w (fun b => test b ndl3 n && decide (25 ≤ b.tick)) 16
    (firstTag (4+s.edge%4)) (s.edge/4) &&
  trace w (fun b => test b (nen2 true) n && decide (b.z = 0)) 16
    (firstTag (4+s.guard%4)) (s.guard/4)
def Panel.ok (s : Panel) (w : ℕ → Bounds) (n : ℕ) :=
  s.book.linked && s.border w n &&
  allN s.book.size fun j => accepts w n (s.book.row j) (s.select j)
variable {s : Panel}
theorem Panel.border.outside (h : s.border w n = true) (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265)
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) : Covered w (↑n/1000) x y a k N := by
  obtain ⟨he,hg⟩ := Bool.and_eq_true_iff.mp h
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht : x+2*y ≤ 22
  · obtain ⟨i,hp,hc⟩ := trace.sound he
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    have b := (test.sound hc).1
    refine ⟨4+s.edge%4,i,by omega,by omega,hp,
      b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_))⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(6 : ℕ)) (↑(6 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 6 6 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [ndl3,val,rat,unit])
    apply le_trans _ (Nat.cast_le.mpr (of_decide_eq_true hh))
    rw [fee_num]
    have hv : numeratorF x y ≤ 24*28896 := by unfold numeratorF; omega
    have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
    norm_num [θ]
    change (numeratorF x y:ℚ) ≤ ↑(24*28896:ℕ) at hq
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
    linarith only [hq]
  obtain ⟨i,hp,hc⟩ := trace.sound hg
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
  have b := (test.sound hc).1
  refine ⟨4+s.guard%4,i,by omega,by omega,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inl (of_decide_eq_true hh))⟩
  · rw [hf]
    exact b.cls
  · change Plane.fee θ (↑(21 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
    rw [fee_num,fee_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show numeratorF 21 1 ≤ numeratorF x y by unfold numeratorF; omega)
  exact hn.trans (by norm_num [nen2,val,rat,unit])
theorem Panel.locate (h : s.ok w n = true) (hy : 1 ≤ y) (hx : y ≤ x)
    (h₄ : y ≤ 2 → 4 ≤ x) (ha : 1 ≤ a) (ha' : a ≤ 11000)
    (hb : 1 ≤ k) (hb' : k ≤ 2000) (hn : N ≤ 265)
    (bound : ∀ j < s.book.size, (s.book.row j).covers x y a k → N ≤ val (s.book.row j).rate) :
    Covered w (↑n/1000) x y a k N := by
  simp only [ok,Bool.and_eq_true,allN_eq] at h
  by_cases ht : x+2*y ≤ 18 ∧ y ≤ 5
  · have site : Site x y a k :=
      ⟨by unfold firstColumn;split <;> omega,ht.1,hy,ht.2,ha,ha',hb,hb'⟩
    obtain ⟨j,hj,hc⟩ := Book.cover h.1.1 site
    exact accepts.sound (h.2 j hj) hc (bound j hj hc)
  exact Panel.border.outside h.1.2 hy hx ha hb hn ht
end Iris71.Certificate.Corridor.Auction.Port
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
private def CheckedSpan(f:ℕ→Bool)(lo hi:ℕ):=
 ∀i,lo≤ i→i<hi→f i=true
private theorem spanCheck{f:ℕ→Bool}{lo hi:ℕ}
  (h:allN (hi-lo) (fun j=>f (lo+j))=true):CheckedSpan f lo hi:=by
 intro i hlo hhi
 have hj:i-lo<hi-lo:=by omega
 simpa only[Nat.add_sub_of_le hlo] using allN_eq.mp h (i-lo) hj
private theorem CheckedSpan.join{f:ℕ→Bool}{lo mid hi:ℕ}
  (left:CheckedSpan f lo mid)(right:CheckedSpan f mid hi):
  CheckedSpan f lo hi:=by
 intro i hlo hhi
 by_cases h:i< mid
 · exact left i hlo h
 · exact right i (Nat.le_of_not_gt h) hhi
-- Exact column entries, stored as offsets above the block minimum.
private def columnReadPortVotes1 (n width mask low data i : Nat) : Nat :=
  bif Nat.blt i n then Nat.add low (Nat.land (Nat.shiftRight data (Nat.mul width i)) mask) else 0
private def columnPortVotes10 : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes11 : Nat := 0x5555555544444444444444444444444444444444444444444444444444444443333333333333333333333333333333333333333333333333333333333333222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccccccccbbbbbbbbaaaaaaaaa99999999999999988888888888888877777777777777776666666666666666666666666666666666666665555555555555555555555555555555555555444444444444444444444444444444444333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
private def columnPortVotes12 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555544444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444433333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333322222221111111110000000000000bbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaa999999999999999999999999888888888888888888888888888888777777777777777777777777777777777777666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666
private def columnPortVotes13 : Nat := 0x1111111111111111111111111111111111111111111111111111111111111111111666666666666666666666666666666666666666655555555555555555555555555555544444444444444444444444444444444444444444444444444333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222211100008888888888888888888888888888888877777777777777777777777777777666666666666666666666666666666666555555555555555555555555555555555555554444444444444444444444444444444444444444444444444444444
private def columnPortVotes14 : Nat := 0xfffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaa955555555555555555555555555555555555555540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes15 : Nat := 0x0
private def columnPortVotes16 : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes17 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes18 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa95555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes19 : Nat := 0x0
private def columnPortVotes110 : Nat := 0x140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dc17705dc17705dc17705dc17705dc17705dc17705dc17705dc17705dc17705dc0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb80e103840e103840e103840e103840e103840e103840e103840e103840e103840e1005001400500140050014005001400500140050014005001400500140050014005000f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f0090024009002400900240090024009002400900240090024009002400900240090024006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b0050014005001400500140050014005001400500140050014005001400500140050014003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000400100040010004001000400100040010004001000400100040010004001000400100040010004000000000000000000000000000000000000000000000000000000000000000000000000000000008982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089800500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes111 : Nat := 0x140050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140050000000000000000000000000000000000000000000000000000000000000000050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500000000000000000000000000000000000000000000000000000000000000000000000000014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014005001400500000000000000001400500140050000000000000000140050014005000000000000000000226089822608982260014005001400500140000000000000000000140050014005001400500140000000000000000000000000000005001400500140050014005001400000000000000000000000000002260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000089822608982260898226089822608982260898226001400500140050014005001400500140050014005000000000000000000000000000000000000000000000022608982260898226089822608982260898226001400500140050014005001400500140050014000000000000000000000000000000000000000898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050
private def columnPortVotes112 : Nat := 0x14005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c800500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008982260898226089822608980050014005001400500000000000000000022608982260898226089800500140050014005001400500000000000000000000000000000898226089822608982260898005001400500140050014005001400000000000000000000000000000000898226089822608982260898226089822600140050014005001400500140050014005000000000000000000000000000000000000898226089822608982260898226089822600140050014005001400500140050014005001400500140000000000000000000000000000000000000000000000014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def columnPortVotes113 : Nat := 0x500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005000000000000000000000000000000000000000000005001400500140050014005001400500140050014005001400500000000000000000000000000000000000000000000000000000005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140000000000000000000000000000000000000000000000000000000000022608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822600c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c80320014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002260898226089822608982260898226089800500140050014005001400500140050014005000000000000000000000000000000000000000226089822608982260898226089822600140050014005001400500140050014005000000000000000000000000000000000000898226089822608982260898226089822600140050014005001400500140050014005000000000000000000000000000000000000000000000022608982260898226089822608982260898226089800500140050014005001400500140050014005001400500000000000000000000000000000000000000000000000050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050
private def columnPortVotes114 : Nat := 0x89822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000000089822608982260898226089822608982260898226001400500140050014005001400500140050014005001400500140050014005000000000000000000000000000000000000000000000000000000000000226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014000000000000000000000000000000000000000000000000000000000000000000000000022608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822600c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c803200c80050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140000000000000000000000000000
private def columnPortVotes115 : Nat := 0x897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013eaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abde25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f5dbd76f2edcbb72edcbb72edcbb72edcbb72edcbb72edcbb72edcbb72edcbb72edcbb72edc3830e0c3830e0c3830e0c3830e0c3830e0c3830e0c3830e0c3830e0c3830e0c383013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f00ec03b00ec03b00ec03b00ec03b00ec03b00ec03b00ec03b00ec03b00ec03b00ec03b00b802e00b802e00b802e00b802e00b802e00b802e00b802e00b802e00b802e00b802e008c023008c023008c023008c023008c023008c023008c023008c023008c023008c023006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c00e003800e003800e003800e003800e003800e003800e003800e003800e003800e003800e003800e002800a002800a002800a002800a002800a002800a002800a002800a002800a002800a002800a00280060018006001800600180060018006001800600180060018006001800600180060018006001800600080020008002000800200080020008002000800200080020008002000800200080020008002000800000000000000000000000000000000000000000000000000000000000000000000000000000000abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abdeaf7abde25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f897e25f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013004c013
private def columnPortVotes116 : Nat := 0xf003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f0000000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae400f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f00000000000000000000000000000000000000000000000000000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab92ae4ab92ae400f003c00f003cab92ae4ab92ae400f003c00f003cab92ae4ab92ae400f003c00f003c00f2ae4ab92ae4ab92ae4893224c893224c893003c00f003c00f003cab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893003c00f003c00f003c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893003c00f003c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c
private def columnPortVotes117 : Nat := 0xab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae400f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9224c893224c893224c00f003c00f003c00f2ae4ab92ae4ab92ae4ab9224c893224c893224c893224c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab9224c893224c893224c893224c893003c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893003c00f003c00f003c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c
private def columnPortVotes118 : Nat := 0x2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f0000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae400f003c00f003c00f003c00f003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9224c893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003cab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9224c893224c893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4
private def columnPortVotes119 : Nat := 0xab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab9224c893224c893224c893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f003c00f003c0000000000000000000000000000000000000000000000000ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893224c893224c893224c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f2ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00000000000000000000000000000000000000000000000000000000000000000000000002ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4ab92ae4893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893224c893030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c0c3030c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c0000000000000000000000000000
private def columnPortVotes120 : Nat := 0xa8290a0270982509023088210801f0781d0701b06819060170581505013048110400f0380d0300b0280902007018030040066d5044ce12e0961e85f1785c1685815854148501384c1284811844108400f83c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c0600c01001dd6354a448e42f49d22076198641845e16c581545213c4c1284811844108410fc3d0ec390dc350cc310c02f0b82d0b02b0a8290a0270982509023088210801f0781d0701b06819060170581505013048110400f0380d0300b0280902007018050100300801001ad57d1f3acc0274881d866190611785b160551484f1304a12046110421043f0f43b0e4370d4330c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c02004006b55f47ceb3009d22076198641845e16c581545213c4c1284811844108410fc3d0ec390dc350cc310c02f0b82d0b02b0a8290a0270982509023088210801f0781d0701b06819060170581505013048110400f0380d0300b02809020070180501003008010020d7758d52912390bd274881d866190611785b160551484f1304a12046110421043f0f43b0e4370d4330c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c02004006b55f47ceb3009d1d8640e4180400b024060100300801001ad57d1f3acc027476190390601002c090180400c02004006b55f47ceb3009d1d8640e4180400b024060100300801001ad57d1f3acc027476190390601002c090180400c02004006b55f47ceb3009d1d8640e4180400b020060140400c02004006b55f47ceb3009d1d8640e4180400b020060140400c02004006b55f47ceb3009d1d8640e4180400b020060140400c02004006b55f47ceb3009d1d8640e4180400b020060140400c02004006b55f47ceb3009d1d8640e4180400b020060140400c02004009de3d7758d52912390bd27476190390601002c08018050100300801002778f5dd6354a448e42f49d1d8640e4180400b020060140400c02004009de3d7758d52912390bd27476190390601002c08018050100300801002778f5dd6354a448e42f49d1d8640e4180400b020060140400c02004009de3d7758d52912390bd27476190390601002c08018050100300801002778f5dd6354a448e42f49d1d8640e4180400b020060140400c0200400b7e9c8b1cf60540428dd274881d866160551484f1304a12046110421043f0f43b0e4370d4330c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e07018050110380c02808018050100300801002dfa722c73d815010a3749d22076198581545213c4c1284811844108410fc3d0ec390dc350cc310c02f0b82d0b02b0a8290a0270982509023088210801f0781c060140440e0300a020060140400c0200400b7e9c8b1cf60540428dd274881d866160551484f1304a12046110421043f0f43b0e4370d4330c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e07018050110380c02808018050100300801002dfa722c73d815010a3749d22076198581545213c4c1284811844108410fc3d0ec390dc350cc310c02f0b82d0b02b0a8290a0270982509023088210801f0781c060140440e0300a020060140400c0200400
private def columnPortVotes121 : Nat := 0x502410070301404007bb81749a401a8b0471c8c454240f86c2e0d0300800f7702e93480351608e39188a8481f0b8340c02003ddc0ba4d200d458238e4622a1207c2e0d0300801026b2c9287b331488439188a8481f0a0340e030080204d659250f666291087231150903e1b0b8501a070180401026b2c9287b331488439188a8481f0d85c280d0380c0200833696a963e1e4ec73381b4d46732184bc5b2c154a44f26128904622108823f1e8ec72371a8cc6230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c05828120803818060100419b4b54b1f0f276399c0da6a33990c25e2d960aa522793094482311084411f8f476391b8d46631180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c14090401c0c03008020cda5aa58f8793b1cce06d3519cc8612f16cb0552913c984a241188842208fc7a3b1c8dc6a33188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a8502612088401e0e06830160a048200e06018040179ab461cabb4c9f4cc6430978b6582a9489e4c251208c44211047e3d1d8e46e35198c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b050241007030100401005e6ad1872aed327d33190c25e2d960aa522793094482311084411f8f476391b8d46631180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c14090401c0c05018080200bacda04d659250f66632184bc5b2c154a44f26128904622108823f1e8ec72371a8cc6230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a0301004019eac479dcc652220ec662c1308439188a8481b0a03c160803010060200802ed327d3314e883b198b04c210e4622a1207c2e110682c1208030140803010040176993e998a7441d8cc58261087231150903e17088341609038180a04018080200cf5623cee6329110763316098421c8c454240f85c220d058240e0602810060200801002803801002803800d42103000b01b03000bc16028014c4e0b014008c1f0540800460f8220400230641102001627a2088818030042d627a2088818030036d2e5a1785c14030036d2e5a1785c140300501e2c853228c44f1e0982e0a018029af1642991462278f04c170500c014078b214c8a3113c78260b8280600a2b81749a2d91c5c1a0701c0400a2b81749a2d91c5c1a0701c0400a2b81749a4016c8e2e0d0380e020046d86862f8f04c170601804008db0d0c5f1e0982e0c03008011b61a18be3c1305c1806010037b729a401aa933d17cbc5c2d160ac54291409c4c251208c44211007c3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c0582812080381806010066ea11370ae12c7a2f978b85a2c158a85228138984a241188842200f8783b1d0e470371b0d46833190c4602f170b4582b
private def columnPortVotes122 : Nat := 0xa04c24110803c1c0d0602c14090401c0c03008014a9e47a04ea6130174b4572a1449c4d259248e45219047e3d1d8e46e35198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180601002953c8f409d4c2602e968ae54289389a4b2491c8a43208fc7a3b1c8dc6a33190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b0502410070300c020056a993e8436968ae542893896482311084401f0f074391b8d46631178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180601002e1609f421b4b4572a1449c4b241188842200f8783a1c8dc6a33188bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c14090401c0c030080170b04fa10da5a2b950a24e259208c44211007c3c1d0e46e35198c45e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a8502612088401e0e06830160a048200e060180400c8602e1327f34998c6602e968ae562a148a04e26128904622108803e1e0e870371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b0502410070301406010032180b84c9fcd26631980ba5a2b958a85228138984a241188842200f8783a1c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c14090401c0c050180400d465ae1327f34998c6602e968ae562a148a04e26128904622108803e1e0e870371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b0502410070301406010035d86b1499e8ca6330174b4572a1449e4d259248e4521904803e1e0e870361a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c14090401c0c050180400e567ad1448c2a80232f46a2e13e8a3392401208c3cda6b754a48fc6d2f1447e0018888260f0600c0062128300600310941803000c8421604008005c190842c0801000a632148842c080100096330d82806010016c7c290b028060100208963310858100300801245a1d098280a0300c02004216874260a0280c0300801245a1d098280a0300c020060210b43a1305c1e0601001909f421b4903a1787c280d0300800c84fa10da481d0bc3e1406818040073ae1326934198c86230178b85a2c158a85228138984a241188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a020039d70993f9f8f6783a9c8de6c34998c6602e968ae562a148a04e26128904622108803e1e0e870371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054281309044200f07034180b
private def columnPortVotes123 : Nat := 0x52504e4c4a48464443413f3d3b3937353331302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302010032271f1916130f0c0a080706040201002e23160f0c0a0806050301002e23160f0c0a0806050301004933251b16120f0c0a080604020100482d211b16120f0c0a0807040201004b3728211b16120f0c08060403020100523d3229211b16120f0c0a070503020100604b3229211b160f0c0a080605030201006f5c5b5855524f4c4b49474543413f3d3b393735333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706040201006b5c5b5855524f4c4b49474543413f3d3b393735333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070604030201007671665c5b5855524f4c4b49474543413f3d3b393735333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605030201007671665c5b5855524f4c4b49474543413f3d3b393735333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050302010086796d5a5754514e4b48464442403e3c3a39373533312f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070604020100868074696663605d5a5754514e4b48464442403e3c3a39373533312f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060403020100868074696663605d5a5754514e4b48464442403e3c3a39373533312f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070604030201008c86796d5a5754514e4b48464442403e3c3a39373533312f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605030201008c86796d5a5754514e4b48464442403e3c3a39373533312f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060503020100cd6200fdbe55003726160f0c0a08060200372216120f0c0a080401002f2216120f0c0a0804010044281b120c0703010044281b16120c070301003728211b120c070301005c3e291b120a060301004b3321160f0a06030100604b3e3329211b0f0a0603010079604d3e281a110b06030100806a4d3220150f0b090603010079604d32281a110b0906030100938d7561605d5a5754514e4d4b49474543413f3d3b393735333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918171615
private def columnPortVotes124 : Nat := 0x5a7898c121c28404040314e7cc9420345080c1018202017263e6480d142030406080805c98f9920345080c1018202018a8364860a10182020201bad4a78c131e305080e18284060808078c5421365890f1828406080c1010129f2d426cb121e305070a10182020274378c5421365890f18284070c14203040405892f18a8426cb121e305080e182840608080b125e315084d96243c60a101c305080c101018b0deb762ad4a54274c95223458705fbe78e9c3668c982f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c101820202fdbb1569509b2a4c78b0e1407cf1d386cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040405fb762ad2a1365498f161c280f9e3a70d9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080cd8b0deb762ad4a54274c95223448501f3c74e1bb566c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080cd8b0deb762ad4
private def columnPortVotes125 : Nat := 0x540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01401000f9e668a79121c02dc4a8790bc1742d8590ae1542985109e1342584908e1142184107e0f41d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a008007cf3b8630a49111c62f04e0870ea194318600ba1682b8540a21382584908e114218410800f81e03a0700d81a0320600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800c01001001f3cd615e23c3a85f89c10e1d4328630c01742d0570a81442704b09211c228430821001f03c0740e01b0340640c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001802002003e79ac2bc478750bf13821c3a8650c61802e85a0ae1502884e096124238450861042003e0780e81c0360680c81802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402003004004007cf418770c614922238c5e09c10e1d4328630c01742d0570a81442704b09211c228430821001f03c0740e01b0340640c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001802002003e79ac2bc478750bf1381d43183802e03c0500800a00c01001001f3cd615e23c3a85f89c0ea18c1c01701e0280400500600800800f9e6b0af11e1d42fc4e0750c60e00b80f01402002803004004007cf3585788f0ea17e2703a86307005c0780a01001401802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e79ac2bc478750bf1381d43183802e03c0500700a01001802002003e7a76478770c614922238c5e09c0ea18c1c01701e0280380500800c01001001f3d3b23c3b8630a49111c62f04e0750c60e00b80f01401c0280400600800800f9e9d91e1dc318524888e31782703a86307005c0780a00e01402003004004007cf4ec8f0ee18c292444718bc1381d43183802e03c0500700a01001802002003e7a76478770c614922238c5e09c0ea18c1c01701e0280380500800c01001001f3d3b23c3b8630a49111c62f04e0750c60e00b80f01401c0280400600800800f9eb794da2b39c6009f9091b8270438750ca15c2a05109c12c2484708a10c2084007c0f01d03806c0d01903005e0b81682c0560a81482804e098128240460881082003e0780e81b02e04c0800d0160240380500800c01001001f3d6f29b456738c013f2123704e0870ea1942b8540a21382584908e114218410800f81e03a0700d81a0320600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03605c0981001a02c0480700a01001802002003e7ade5368ace718027e4246e09c10e1d4328570a81442704b09211c228430821001f03c0740e01b0340640c01782e05a0b01582a0520a01382604a090118220420800f81e03a06c0b8130200340580900e01402003004004007cf5bca6d159ce3004fc848dc13821c3a8650ae1502884e096124238450861042003e0780e81c0360680c81802f05c0b41602b0540a41402704c094120230440841001f03c0740d8170260400680b01201c0280400600800800
private def columnPortVotes126 : Nat := 0x140240400700c01402001f9e3d86f8b91321fc3485708c0e0180290460780d01601801400fcf1ec37c5c8990fe1a42b8460700c01482303c05806005003f3c7b0df1722643f8690ae1181c03005208c0f01601801400fcf202354588930f4194288410700c01482303c04c06006004003e79011aa2c44987a0ca144208380600a41181e0340580980c00c008007cf202354588930f4194288410700c01482303c0680b01301801801000f9e4146c8b412a1ec3c0750e41bc360690cc18c3005d0b415c2a05109c12c2484708a10c2084007c0f01d03806c0d01903005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802802001f3c828d91682543d8780ea1c83786c0d2198318600ba1682b8540a21382584908e114218410800f81e03a0700d81a0320600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c03005004003e79051b22d04a87b0f01d43906f0d81a4330630c01742d0570a81442704b09211c228430821001f03c0740e01b0340640c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a008007cf2f05548b8e41742603e0650c61802e85a0ae1502884e096124238450861042003e0780e81c0360680c81802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01401801001f3cbc15522e3905d0980f8194318600ba1682b8540a21382584908e114218410800f81e03a0700d81a0320600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800800800f9e5d09a9011aa2c44987a0ca18c3005d0b415c2a05109c12c2484708a10c2084007c0f01d03806c0d01903005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802804004004007cf33a55c8e8ed18a28c438750ca15c258410700c01482303404c0700a00e01401802002003e79752623e4658a610e1d4328570961041c03005208c0f0160200300500800e01402003004004007cf2ea4c47c8cb14c21c3a8650ae12c208380600a41181e02c0400600a0100180280400600800800f9e674ab91d1da314518870ea1942b84b0820e0180290460780b0100180280400600a01001802002003e787f04e01be787f04e01be7869040017e7857034017e785d02a013e78a509a054027cf1160f40a003f9e22c1e810007f3c4583102000fe78b00f21001080b005f3c850b00f21001080b005f3c6d0960b20b80b009005f3c6d0960b20b80b009005f3c9f8f018e2944486109c0ec1281601200be794c1e031c528890c21381d82502c024017cf27e3c0638a51121842703b04a05804802f9e5106f8b91321682302d03203403001f9e5106f8b91321682302d03203403001f9e5106f8b91321fc2d04605a06406806003f3c8d0c210a1781d82502c02c02801f9e468610850bc0ec1281601601400fcf2343084285e0760940b00b00a007e79bc2e24cc7f8d41241e42f05d0b61642b8550a61442784d096124238450861041f83d0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802802001f3ccd14f2243805b8950f21782e85b0b215c2a8530a213c2684b09211c228430820fc1e83b0740e41c03706c0d41a0330640c41802f05c0b41602b
private def columnPortVotes127 : Nat := 0x2804c0901102003c0700d01802c0500901001c03005004003e78a413a238400740c017c2e0590ac14c2804d098128240460881082003e0780e81c0360680c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802802001f3c5209d11c2003a0600be1702c8560a61402684c094120230440841001f03c0740e01b0340640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01401000f9e2b05289e1061b02c8560a61402684a08e1142184107e0f41d8390700d81a0320600b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802802001f3c5b8af13c20c360590ac14c2804d09411c228430820fc1e83b0720e01b0340640c01702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c03005004003e78b715e2784186c0b21582985009a128238450861041f83d0760e41c0360680c81802e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a008007cf18e2fc5b8980fc1a0328620be1702c8560aa14c2884f09a12c2484708a10c2083f07a0ec1c83706c0d41a0330640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402002001f3c638bf16e2603f0680ca1882f85c0b21582a8530a213c2684b09211c228430820fc1e83b0720dc1b0350680cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c03005008008007cf1a63285b8980fc1a0328620be1702c8560aa14c2884f09a12c2484708a10c2083f07a0ec1c83706c0d41a0330640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402002001f3c6b0c21602483c8640c417c2e0590ac14c2804e098128240460881082003f07a0ec1c83706a0cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c03005008008007cf1c8338598a1116153e79181e634c5b89e112198247cf23e45c790d216c2a04887d0d81742803ef9e0c01081201c02c017cf0c209005802f9e1841200b005f3c1882002a01c00fcf0b60c41001500e007e78520620a01001500e007e784a06406804802001f3c2d03d05005404802001f3c4084a0640800a807004003e78910b20e41281301201401000f9e20c2c83904a04c04805004003e78910b20e41281301201401000f9e2fc418590720940b00e00a007e78c713c20c360470720b80f01301801400fcf18e2784186c08e0e41701e02603002801f9e3985b8980d019c328630c217c2e85b0b215c2a8530a213c2684b09211c228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802804003f3c730b71301f83e87a0ee1d03886e0d61a0328620be1702c8560aa14c2884f09a12c2484708a10c2083f07a0ec1c83706c0d41a0330640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b
private def columnPortVotes128 : Nat := 0xa61442784d096124238450861082003e0780e81c0360680c81802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402003004004007cf0620980f01802a0480700b01201c03005006004007cf05a0880a80e01602403805008008007cf05a0880a80e01602403805008008007cf0900c81201a02a0440700b01201c02803002003e78470580800d0150220380580900e01801801001f3c2503604e0800d0150220380580700a00c01001001f3c2883c0620a01001a02a0440700b01201802002002003e785f0940c4140200340540700b01201c02804004004007cf0dc16c2d0570a81442704b094120230440841001f03c0740e01b0340640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01401801001f3c3505b0b415c2a05109c12c2504808c1102104007c0f01d03806c0d0190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500600800800f9e1d4380650b61682b8540a21382584a090118220420800f81e03a0700d81a0320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001001001f3c3a8700ca16c2d0570a81442704b094120230440841001f03c0740e01b0340640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402002002003e78850f01b02c8560a61402684a08e1142184107e0f41d8390700d81a0320600b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e01802803002003e78850fe1cc340650c417c2e0590ac14c2804d09411c228430820fc1e83b0720e01b0340640c01702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500600800800f9e2143f8730d01943105f0b81642b0530a01342504708a10c2083f07a0ec1c83806c0d01903005c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01401802002003e788b10a1e0360590ac14c2804d09411c228430820fc1e83b0720e01b0340640c01702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800800800f9e22c428780d81642b0530a01342504708a10c2083f07a0ec1c83806c0d01903005c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402002002003e78cc0c3f3c7e0bd0a9f3c1b02502a0380580900e01400fcf06c0840a81101c02c04807006003e782e0420540880e01602403803001f3c2182703404405806004003e784304e0680a81101601801000f9e0d81382003404405806004003e785b07a0a00d01101201401000f9e1281902002a03804805004003e785f0940f4190280400680700900a008007cf0f017c2603d04e0640800a00a008007cf0fe1a42603103e0500700a01001401000f9e1e02f84c06209c0c81001402002802001f3c4908c0e81802f85c0b21582985009a1302504808c1102104007c0f01d03806c0d0190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b015
private def columnPortVotes129 : Nat := 0xf9e0b00e81201602003004006004007cf0600980f01802603c0600900e01401802002003e782d04a0780c00f0180240380500600800800f9e0b41281e03003c0600900e01401802002003e783004e0680880b01201c02803002003e78360580900e8170240380580900e0180280400600800800f9e0ec180270400680a81101c02c0480700a00c01001001f3c2483d0580800d0150220380580900c01001802002003e784d0840ec180270400680a81101c02c0480700c01402003004004007cf0ae1201d83004e0800d0150220380580900e0180280400600800800f9e15c2403b06009c1001a02a0440700b01201c0300500800c01001001f3c308600ba1682b8540a61442784d096124238450881082003e07a0ec1c83706a0cc1882f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01401802002003e785e0b415c2a05109e1302484808c1102104107e0f41d83906e0d41a0330640c41802f05c0b41602b0540a41402704c094120230440841001f03c0740e01b0340640c01702c0540a0130240440800f01c0340600b0140240400700c01402003004004007cf0bc1682b8540a213c26049090118220420820fc1e83b0720dc1a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800f9e194308600ba1682b8540a61442784d096124238450861041f83d0760e41b8360680c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800f9e194308600ba1682b854
private def columnPortVotes130 : Nat := 0x9fbfbf7efefffdff7bfed7e7afef5ffebf7d7fbaffc8fb91fb23e647da8ff51fba3ef47a64fac9fd93e727ee4fbc9ff93fd27dccff99fb33d2e7d5cfeb9f373f6e7ddcffb9f433d4e7a22ff3e773cef39ef33ff27564efe1eba3f7976f2f9e5dae7f5cfab9d373d6e7edcf3b9f773dee7fdce8d9e9b3f36796cfad9edb3fb67aecfdd9e7b3ef67becffd9e733ee67bccff99ee33fc67d8ce877e8eff1dfb3bfe77d4efa5df9cbfb97ff2fde5fecbf597d32ffc5f46bfe57ecafa95feabf557d2affa9fb53eaa7fb4fa29fad3e9a7e74fa09fe93f527d24fcc9fd8ff31fd23fd47fabefd7dfa3ff7f3f7e7fbcffb9ffb3bfa7ff4edd1dfebffd685be8b7f16fb2dfe5bf6b7dd6ffadf4dbf9b7a76feedf3dbf7b7df6ffedf7bbff77a9ef51bf637fc6fccdfd9be937ea6ff4dfdbbf377e9eff3df47bfaf7e5efdbdfe6bf67bfcf7a5efabdfd7be6f7edeffbdf2fbeef7d3efe7dfafbedf7fbef4fde9a3ee27a24fafdfdfbe7f7efeff89f333d267d4cfbfdfffbd0e7d1cfe39fcfde9fbeff79fee9fceef9daf3aee7b64fe69dba3fec74f2ffd5dfab9f569eaebd5f7ab47cf4f9f9f3d7e74bcf579faf3fde7d5bf2b7d06fd0dfe1bea37ec6ff8df99bfb37d26fd4dfe9bfb77e6efd3dfe7be8f7f5efcbdfb7bfcd7e9afdb5fd6bf2d7ebafa75ffabf757f6afcd5fe91f523d247aa8fed1f5a3d347dc4f449f493f927da4f549ff13e667a4cfa99fd33f867a1cfa39fc73f9fbd3f7dfef3fdd3f9d5f3b5e77cce6c9f593aea7ee8e7eda7cbaf97df2efe5ffcbd7974b9f973a8e7b1cfe39fa73a1e7a3cfe79f8f3cde7dbcf779d133d267e4cea99ed33fa67eccf599d333cc67a8cfd19d233f867b0cea19fd2fda5f54bfc97e92fa25fe8bfe17f8afd15f42bfc17f62fa61fe24f449d093fa07b40ea81e903a207486fe0dec1bf037f0efc1dd03ba5f7b3ef47dd0fbf3f7a7efbfde7fbeff39fe72fcfe79f673fe67764fec9d753ff87df6f7eddfdbffb73f2f7e5cbcb95ce8b9d073d0e7e1ce939ea73cce7f9cfb39ee73d9e753ce899e933f26754cf699fd33f667acce999e633d467e8ce919fc33d86750cfe97ed2faa5fe4bf497d12fd45f50bf617e82fa05f48bf317d10ff127a24e849fd03da07540f481d103a437f06f60df81bd877a0ee81dd2fbd9f7a3ee87df5fba7f797ee8fdc07d015a07b405281e503aa02d40f981f702ee02dc0eb815703ce059c05381c7028e021c03e80ad03da02940f281d5016a07cc0e781ef029e05bc057809703be057c04f80bf00fe01f405681ed014a07940ea80b503e605cc0e9808f03c6058c05181eb02d6072c055814b00fa02b40f680a503ca075405a81f302e202cc0a980930386050c04181db0116056c04d807d011a05b4042816502aa05d40fa80b103e207440a8809103c205840508141038202a405d807d011a05b4042816502aa05d40fa80b103e207440a8809103c205840508141038202a403d807d011a05b4042816502aa05d40fa80b103e207440a8809103c205840508141038202a40f4807d011a05b4042816502aa05d40fa80b103e207440a8809103c205840508141038202a40b4807d011a05b4042816502aa05d40fa80b103e207440a8809103c205840508141038202a40e481dd02ba027405e814d039a05140e2809502ea07d405881f103a2054404881e102c202840a0808103b205240ee815d013a02f40a681cd028a071404a817503ea02c40f881d102a202440f081610142050404081d9011207740ae809d017a05340e68145038a02540ba81f5016207c40e88151012207840b080a1028202040ec815903ba057404e80bd029a07340a281c5012a05d40fa80b103e207440a8809103c2058405081410102076405c81dd02ba027405e814d039a05140e2809502ea07d405881f103a2054404881e102c202840a0808103b202640ee815d013a02f40a681cd028a071404a817503ea02c40f881d102a202440f081610142050404081d900f20de2081428282250a4a1c942d287a5054a09942b2876509ca1b942f287e50e3a09742ae875d0dba177426e87dd041a1434386828d0b1a1e343a6854d049a133436687cd045a14b42e6872d055a16b43d6826d0ada1db427686ed0bda1fb439e84bd0d7a16f43de821d0a3a0a742ce879d00000020002001c00581bc411885310e6208442c887910fa21b442c087810442148439087a10dc217843f085a9042a145438a87950b2a0a5412a87550aaa1b5426a84b50faa175435a87b50b6a1c143c28585050a1f142e286c5098a1df42be827d0e8a1514122873d097a1af42de87bd043a147414e859d0f3a00000040004003800b037884f10ae20ac43d8871104a21d442e885010502150426082a10b42158427082890b121e243a485290e5208a415487a90fd217a437484e904b21d643ec85d90db2136439a8535046a1dd42ba82750dea1bf427e853d047a07f427a81f50e7a12f435e85bd0f7a087428e829d0b3a1e7400000080008007001606f103e209c43b885b10a220a442a884d104021c0412087410d8217043e082610ec20824284870904921f242a485c909921b243b4856904d2086438c85190f32166414c85590f7216e435c84b90e7214e411c87790af209e437c84f903f21cf425e86bd0b7a1ef410e851d053a16743ce80000010001000e002c
def c1_0(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 2 3 4 columnPortVotes10) (i-0) else
 (columnReadPortVotes1 1024 4 15 4 columnPortVotes11) (i-1024) else
 if i<3072 then (columnReadPortVotes1 1024 4 15 3 columnPortVotes12) (i-2048) else
 (columnReadPortVotes1 1024 4 15 4 columnPortVotes13) (i-3072) else
 (columnReadPortVotes1 484 2 3 5 columnPortVotes14) (i-4096)
def c1_1(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 1 1 1 columnPortVotes15) (i-0) else
 (columnReadPortVotes1 1024 1 1 1 columnPortVotes16) (i-1024) else
 if i<3072 then (columnReadPortVotes1 1024 1 1 2 columnPortVotes17) (i-2048) else
 (columnReadPortVotes1 1024 2 3 3 columnPortVotes18) (i-3072) else
 (columnReadPortVotes1 484 1 1 5 columnPortVotes19) (i-4096)
def c1_2(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 14 16383 1 columnPortVotes110) (i-0) else
 (columnReadPortVotes1 1024 14 16383 1 columnPortVotes111) (i-1024) else
 if i<3072 then (columnReadPortVotes1 1024 14 16383 1 columnPortVotes112) (i-2048) else
 (columnReadPortVotes1 1024 14 16383 1 columnPortVotes113) (i-3072) else
 (columnReadPortVotes1 484 14 16383 1 columnPortVotes114) (i-4096)
def c1_3(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 14 16383 1 columnPortVotes115) (i-0) else
 (columnReadPortVotes1 1024 14 16383 20 columnPortVotes116) (i-1024) else
 if i<3072 then (columnReadPortVotes1 1024 14 16383 20 columnPortVotes117) (i-2048) else
 (columnReadPortVotes1 1024 14 16383 20 columnPortVotes118) (i-3072) else
 (columnReadPortVotes1 484 14 16383 20 columnPortVotes119) (i-4096)
def c1_4(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 10 1023 1 columnPortVotes120) (i-0) else
 (columnReadPortVotes1 1024 9 511 1 columnPortVotes121) (i-1024) else
 if i<3072 then (columnReadPortVotes1 1024 9 511 1 columnPortVotes122) (i-2048) else
 (columnReadPortVotes1 1024 8 255 1 columnPortVotes123) (i-3072) else
 (columnReadPortVotes1 484 7 127 1 columnPortVotes124) (i-4096)
def c1_5(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 11 2047 1 columnPortVotes125) (i-0) else
 (columnReadPortVotes1 1024 11 2047 1 columnPortVotes126) (i-1024) else
 if i<3072 then (columnReadPortVotes1 1024 11 2047 1 columnPortVotes127) (i-2048) else
 (columnReadPortVotes1 1024 11 2047 1 columnPortVotes128) (i-3072) else
 (columnReadPortVotes1 484 11 2047 1 columnPortVotes129) (i-4096)
def c1_6(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (fun i:Nat=>(SparseRibbonPort.read 15 0x263c4be896d92b825304a9093f9258246a48508f911d6237a46848c6912121d442e484710341fec3df47960ee11d0438ec6ee8daa1ab233d064a0c4017982e605a88aae1496368c62a07c4c4195ff6589bd566968b66d3d7a35c37a86f08db29b09355a6940cfa999c32806398c4718352fba5e18b9816dc2d1258e0aef15b12b085558a9514ff29a6529ca3f9453285250009ec93b127144d949a0131d25f44b6495d129b255a4a2493192422442480c8f411ce237246a08cd118f231446208c091812306463c8bf918822f245c88b3914a226a44ac88b90f221b642c484390462ecc5a44772e20cb2833425fcdb6fd5ff0a72d2591c5c32785858ae51546298651049dc1332255a48a88f9914621d6424081b102f1f863d947848ead279a4e1c9a393062504498c9211223240e47a48e691ad232445dc8af914a226a2bf45630a9014b428944e00986129c24544b4892a11d622b842b88140fa63c387298dd20e8e1c143588674190830a46060bc90b8416085880ad115285c3cb95173f2ead883296044eb733ac66956624b2426c79a8d401a4a33a66574c7318732ffa5e28b8c167f2c645794acd155129b45380a4b144f28124f349c39347260c4a0893192422446481c8f491cd235a46488bb915f229444d488a910321e2439886d90dc21a0431486190c61ff83f747e40f4f1e563c4c7870e531ba436ac6a38d10197832106148c0c17922e305a70b1015a22a50b87972a2e7e5d5b106524189d6e5018a52a864e7283f4f1b1a53343a6698c9918bc30905f50bb116f02cb45834ae095772a5c52e4a5f9476285e4fac9e0937e267c4c0093e925d247c488090191e9239c46b88c9917b22c8454489f11232224440c87d10f121a8432086090c0218643408731107228845cc8d991e424724aa098d137f27d05128a5515142a24559caf316232d465b74b67170f2e545cfcbab620cc419657e697bfb46e32c0394f32739420a78f8d2d1a24335c64e0c6118502fb65da8b7b96602c28571cabf1534297e5314a3e143527e24f049bf133e260049f492e923e2440480c8f491ce235c464c8bd916422a244f88919112220643e887890db21a4432086410cb21b043b8887914422e646cc8f2123925504c689bf93e8289452a8a8a14b12af05798b1196a32dba5b38b83972f2e145caf10647547970cf7d654269d4562742548225804b0096012c025804b0096012c025804b0188323aa3cb867beb2a134ea2b13a12a4110fe21fc43f887f10fe21fc43f887f10fe21fcc4191d51e5c33df59509a751589d09520881b1036206c40d881b1036206c40d881b1036620c8ea8f2e19efaca84d3a8ac4e84a9043d547aa8f551eaa3d547aa8f551eaa3d547aab10646b27866cda1620a6434516733d4821eaa3d547aa8f551eaa3d547aa8f551eaa3d547aab10646b27866cda1620a6434516733d4821eaa3d547aa8f551eaa3d547aa8f551eaa3d547aab10646b27866cda1620a6434516733d4821eaa3d547aa8f551eaa3d547aa8f551eaa3d547aab10646b27866cda1620a6434516733d4821eaa3d547aa8f551eaa3d547aa8f551eaa3d547aab10646b27866cda1620a6434516733d4821eaa3d547aa8f551eaa3d547aa8f551eaa3d547aab106620cb3af33fe11eb92e62fcaca12d9a28b399ea410f551eaa3d547aa8f551eaa3d547aa8f551eaa3d55883310659d799ff08f5c97317e565096cd1459ccf52087aa8f551eaa3d547aa8f551eaa3d547aa8f551eaac4198832cebccff847ae4b98bf2b284b668a2ce67a9043d547aa8f551eaa3d547aa8f551eaa3d547aa8f55620cc419675e67fc23d725cc5f959425b34516733d4821eaa3d547aa8f551eaa3d547aa8f551eaa3d547aab106620cb3af33fe11eb92e62fcaca12d9a28b399ea410f551eaa3d547aa8f551eaa3d547aa8f551eaa3d55883310659d799ff08f5c97317e565096cd1459ccf52087aa8f551eaa3d547aa8f551eaa3d547aa8f551eaac4198832d294d4384b0e4618a82acc4e1e7430b47942f242240747ae8ef41d183a006f28d9d1aaa34386918cbc18e430a45f00bbd16f02b7c54a8abe153428a850189dc136a263c4db8945123a23d846788a8114e21f4429882b10041f5c4e489220fa81a182c5849107d40d0c14e01f50342053807d00a700a788331065aef9b970b55cc131b156409d90ea69ab231045a649ea137926384b1492c121c23be46908b61119224443a0858907a209040587f50fbe1ec03d207990f1e1e103bd87730ed71d8c3ae47580ea61d423a5874a8e931d323a8875789c912441f50343058b09220fa81a1829c03ea06840a700fa014e014f106620cb4b73532130b92262b4ab5938e9d1935046160b3813b326b04bf4952923623f646fc8c2914e21f6440c865909520c040b87ff0fd31f523d187980f1c1e0c3bd07718ed31d863adc7540e9e1d323a487440e861d0e3a3474c8ea3139224883ea06860b1612441f50343053807d40d0814e01f4029c029e20cc41969ba6ae4275725ec5a5570272a3a446a2cc2f967827704d7898112ab247648008e2118a22a6440088490d02134419881b90041fb03eb07a80f381e483c3877d0ee91db03b2475e0eae1d483a7c74c0e8e1d183a347498ea01d54272449107d40d0c162c24883ea06860a700fa81a1029c03e80538053 i)*1000000+(SparseRibbonPort.atIndex 1024 0 0 48565 0 20 6 0x3fff8000000000001fffc000000000000fffe0000000000007fff 0xf3cf3cf3cf3cf3cf3cb5e3c0 0xa1f559663c7f40c681dbd0d564569239d7a2e46122b49172308b6c40b9187fdac0000074494a1f559663c7f40c681dbd0d564569239d7a2e46122b49172308b6c40b9187fdac0000074494a1f559663c7f40c681dbd0d564569239d7a2e46122b49172308b6c40b9187fdac0000074494a1f559663c7f40c681dbd0d564569239d7a2e46122b49172308b6c40b9187fdac0000074494) i) (i-0) else
 (fun i:Nat=>(SparseRibbonPort.read 15 0x25e055b8a0c12de23aa44b4d541e3bc419592e817c61e7a96d98584e2d0c51288e590e5a0353e127814ee020513fc67834de5620caaf73c66259bc806b32bfa9616a79745608598ff21ec4435481c50b9a11b40a38832abdcf3d8934f201accafea582a9e8d16621663fc87b110d0a07142e684e5028e20ca5511fc5fb638bf6406b68148ba3d243dc8184f8d1e013ce86f98de29aad2ae636af10651ce8deaf79dbb831525900a0f11a1a1a03f3c7b68eec9cfd3a68726cdf39e7d3ddc6ac48cee20ca39d1bd5efeb78462a4b26540e234343407ee4f6d1dd939fa74d0e4d9be73cfa7c30d58919dc419374621fbc246af4bb4d5c0aae2546ea63547628434f449bed32fa5b94a4492bd207238245ca876d0b7a10741628124fb89f843e607b30f3e9dda3ae6748ce691c0137966eb4dbd9b4b36686c10d689aa1350c6968d241a1e33e6678ccdd19ae333e5504a8914e6294a5208a30144b285c4fd49f513be273c4e549fa93ad26cc4bec95a9254240a46c88ac90f1211e40fcb2695161b418832669433d767ed0996caaa8453b8a4dd44da7f64eb29ad930fa57d49d891291e3232b4542882109da0d140f88048fd61ebc3dcc7a08f121dd93a4e7320e3e9c3436fe6d48d9c1b0a35ec6b30d531a7a34be6920d0f1a1333d66730cd1999b32ee6594aa294d9296251d8a2c943d285e50689fc93d027a64ee09d89398271e4e549c7137a26f24e249b4138026d04dac9bb1d2b3a444dab1064cd2867aecfda1d2da45524a7a54a128a44ffc9d7d35d26214afa93ad223a3d546748abd10ba13b41a281f10091fac3d727b30f3e1e1a3b9c74b0e701c8238766e30daf1b32362e6ba8d6a9aad34f4697cd241a1e342667acce619a3333665dccb2954529b252c4a3b1459287a50bca0d13f927a04f4c9dc13b127304e3c9ca938e26f44de49c4936827004da09b593763a5674889b5620cc41961d6610c1eb72c8cac1672a4db496090651c3a301447686d909320a53f347ce0f729e843c6275d0ec91d3339c6722ce111bd337186d38d419a6534766888cfe19ed338e6600cac994832446408c7a18df317c62e0c4e189c280e4f409d5938e26f04d909a1933026344c709819363267e4bb095e927e247247748d3914f221c42d483210091f7c480c9920e041b578833106567394b70161bfeb19f57f2910d20aa38245fc89b50be20fa40e27fd4f931ec63cd27854edd1cb5398a71d0e0c1bc937006cdcd7a9abf34626854cf699d83366664ccc218e3318062b4c46188030c66120c209828305060549e913a127024da89ad134d267a4cb098d932626324c649a3934a26984dac9cd93c027a65028a02144128ea5234a6394e2351c55bcad015d7c41988327fec5d67a2ed7d58242b4d488690551c122fe44da85c907820643fcc7c98f631e693c2a76e8e641cd8390e70a8ded9b8736786be4d579a31342a67b4cec19b333266610c7a98d23180627cc49987530b86160c1f1840305a4f489d0938126d44d689a6933d26584c6c993131926324d1c9a5134c26d64e6c9e013d328145010a209475291a531ca711a8e2ade5680aebe20cc41941e231a3d9b6d06c15557222143dd0703ccb317632b1850a493f92471f5435ec5fe8a8b233222c47588e731c6837d3106572d960b0385c3831c255c89d4d202a1753ea676ece359b7535ae5460bd7970529c648688f78ff623323ca47778eb11ce638d06fa620cab9b2741feab781626aaa8138aa36541be7b20e9d1c0236026990a8b17d03000602cb3b17bc30da5a48b7d97aa303a612cc6298adc419883285446097aeed97581a2aa04e2a8e090799edc3aa47028d899a782a2c5f40c0b98252cec5ef0c4b16922df65ea8c0e984b318a637b10658b17366bb8b1065875734ebbbb1064a6b657ea11710642c45312a1771064bac49dc876b10652407d7c93f90fe620c8f16c46d39b1b92c4191e2db67a030372588326cf2c4a40aa6ef710643b57466a39d1b19afe2aa1883310643717408a38d1c09b2b2b05883310642255e128ae4d3d971e2cb3883310642075dea8b4cd53175a2d4b88331064ab58298d7d9b23266d45c0858cddc9af4307e601b106620c956b0531afb36464cda8b810b19bb935e860fcc03620cc41928f208135b76c289925163a16537b26cd4c4f187dc4198831f2db66a6bb08ba90b01ef2333655acbaa91dbc4198831f2db66a6bb08ba90e01ef2333655acbaa91dbc4198831f1736445eb2c00d165a1c23e3e67b4ae817e624bb88323da36eb5af09164f2d1b9034d85974b77150cc4191ed1b75addb496c7968dc81a6c2cba5bb8a86620c8e94da8d6e424b13ca86f60d80170a2f9a57db1065d0ca081167dcc6b4cd4d488e00bf8176f2e105a80b1d15d32ada541ca51143e27b44dd8989926723fe465c89810c92bd456f0ac795612a685420a6d94b0290e5168a17940627be4ed49c7136826844c7897d12db25704a60952127f24b048d490a11f223ac46f48d0918d224243a885c908e20683fd87be8f2c1dc23a0871d8ddd1b54356467a0c9418802f305cc0b51155c292c6d18c540f898832c1a4b427afcd3516db27c447006f80de69b7036286adcd2d19ff33486520c77189630785f90bc617362dc05a34b1d15ea2b78563cab095342a10536ca58148728b450bca0313df276a4e389b41342 i)*1000000+(fun _=>0) i) (i-1024) else
 if i<3072 then (fun i:Nat=>(SparseRibbonPort.read 15 0x45308cf114b2207447e86990e5a13c39626e3cd4a99db351c64e0c25a1f24054534b106620cc4194b66705d0fe9563295a439c69189630b4e07bbf7f7e20f749e4abb5a7442e3a9bdab7b56cced46d9e8b28b6290bff97af2ebe5c40b6116742c4f576eac85546ab1554d2a6fd48ba8724f9e9cbd349261e4b1093dd23623e746d48ee9197a2af44768aad112a1b0447a86a1095a1964214855d0639c1d3614688ccc09a3731e86089103a0802a438833106620ca61b38ea87f4b2b95a123a63824520867f0581fd53f387beef2e1dbd3a3e7206df2dc0836bf6ae2d09596e319760c0beed78bae745ba4b4c964a2bf756b6ab095aaaaa953faa555457280a4ed29b2d33825d34a7692a120da39647748cbd157a23b455688950d8223d435084ad0cb210a42ae831ce0e9b0a34466604d1b98f43044881d0401521c4198832b29620c91a2fd25a3a33686556c6f988630235e36b9e9705ad8959d6b2495faa9e85492a6a54a5a8f050a29c8d38226b24d1698e931225d34b9895e5243a45b48828fb51efa3d346f48cf118e22fb45e88aa5143a26344ae895d125223643a286b90f8218d433e853d09d1a8c341a6694ca418c3309e5fe90daa03929ef883310658d2a7d11ba1eceb2f16320c1097a3ae9f5b80b4016342c025712abd5552aa134f869fbd3c5a7374d4699392482471484890511e2a37946cc8c6917ea2a6450289b51102219439c8711121a22c43ba876d097a12c421683f50d221a4433a8399093a11441f0850106b2104343866acca91903312a60c4bf5a1fb418655af106620cb1e14fc637f3d9d65e0c64182f2fb95daab8c1679ac5d57e8ade5573aa935406a045422a7b24eb69c2133b254d4a64939d262247b48d4908520f23d445ba8a4113d2230444c887d0e82243445887750eda148428a848d08aa1a4434886750732127422883e10a020d642086870cd5995232066254c1897eb43f6830cab5e20cc41988331064b3f816cd94d9fa32b162e4c0e57882e4e5beeb49563cabe856faaba952da9ef53b8a4d5488a8774f809c3534225a44a869431254244548048e7919da2da44f688750e2a188429a8391054203c3fea7e20f8f1f133d48794cef29d913a607398e3a1c2538126ee8d9e9ae8359a6928cff99c4331664a8b7d16592b9c552ca33941426a04a6c900912d20f63eb88d192ab17258833106620cc4192cfe05b365367d4caa18b7b0315dfab9196f82d1258d4af6d5baaae354aca7c149fa8ae50929ee1396a6c64cb8959d28724e94942916d220a3f947688e711aaa33645f68add1492251447487e90f8a1b04350854908621054182829903f207240ea81dd0201ffd3ffc7ff900120004034806900aa02b336c65a0c9898e131566110c0c17b72ed25c68b77169f36fa7db8a2de20cc4198832a36c95f7d14d099975b22c62b6c2b57f92dc05be4b58966bac7157c8ad7157faa7653a0a5e1477a88e50409e793a8a5844a7e947127724a848ca9159208a3cf47828df9197a31845aa8ae113ca26b445c88b50f821b5437085e10b2a16441128219038206b404a80a9016a009401880150059b0035c46a20d2019e233346590c8f98ca312c6110bfe17b12e9a5c00e00a0062aeb8833106572ca56d2509e61b2f36498c429818af835d68b84567c2c6c57caae1557f2a86544ea68d3eca8144f5c9ce935a26614bc09449266a48a48e090b9207a3ce477e8dfd1c022cf45208a35127224b441a85ed0bca17b42748495062a08240d48185028205640b4812d020202e40666c00d711a8834806788ccd1964323e6328c4b18442ff85ec4ba69700380280b8abae20c9ceb1bd5efeb784600874b71065ed0a4ed1f1debb355a5fc48a98d4f620cbfc374de873463f79d8e10d84da9f2498a8790f9e980fc4198833106620cc418c86954ee20cc29b217990d2a9dc419814240431e0551988319ef2a7960cea694e07620c8bd2cf7953cb067534a703b1063e8f558aa826586b01c53347057106620cc418e5ad37e96191bf78831e0632f89806c1ad41916191bf788327e9b59764b718e5769a04a2c5e3843106620c76250e71c1ea3ed328e5fe8b0e8e12c4198831d89439c707a8fb4ca397fa2c3a384b106620c989b0cddb2923ce32966060b268e3ac41988323d03de560e0a81d1a624183dc07267106620cc419148a1fd33ed59f2b1b93b3a3a640aa7b80e4ce20cc4192bf225742aa677eb35162da77347a48248fa21d1cc4198832563487171c8e249bdab6da6bfcd491a2533706530c701874b0145e7eb9b16ccacc957f4acb55962aba5492a75d4b3a8f6510ca05d3d4273a4d98997d2f9a5874a3a92cd22523e246f68c55158224d43d88631096a0b340987f9cfc21f223d8879a0f079db93ad0746ce699c9238ae7fa8fa59eaf3c2c7604e791c6737c86da4d7b9a93334862ecbea96f62c3a553ca4693dd26904b70a9d13e5255646808791a1b3ad58833106499d841cf095dfbbad87374e271bc036656a98d0d198f320961eebf9d76d324a63eac4358132f3f5cb4b5d56492baf559ea7c148928364eba9a192d926394b809521268245847c48db517c22844424868109820c240aa7fa4fc01f193d687948ef91dcd3ad67430e599c5e381e6f1cdc39b513ac07350e279bd136b86bc4d4a19b231905f8cb82162c2aba52709f7135a i)*1000000+(SparseRibbonPort.atIndex 1024 0 0 24164 0 20 5 0x8dfefff00000000000000000000000000000000000000000000000000000000000000000000000000 0xbdef7bdef7bdec000000 0x463dedcf151c252b49ae463439d0b89dad9187474f107dd86aaea21d91286c4cd220fbb6a9b86e7f49e23b40cc4cc43a29e86ef7dde1bf) i) (i-2048) else
 (fun i:Nat=>(SparseRibbonPort.read 15 0xa21b400a77ecdfe9a0d305e598486082f709120b9412081a0fc15f6cbe047b3af575d913ab375e4e9f9d5d3a4374aae9adc4eb8da70bce24dc513807704add4db64b6f56decdbd1b30b5c46bc6d74dadfb5e069c2d3b9a78b48768ceb4f562f2bd25654a87d4c428904f829c51328a58b496293bd22ca350450c86d9070620c8e78fe09f7738ad6bdcdcd1bc145128956fca1e29aba35ab68330fc6620c823129a9d9e32af8d6716c9eeab3df5368bb58f0f620c823129a9d9e32af8d67179deeab3df5368bb58f0f620cb0131f7219dbc9c6e6d230624ebbfc6c9ea6654a4ab1a3e70786f10654467df0da35c8146ea896f03b5c5bb4be5ba8b6cd48c9de239cf883298848cf777aeb2e331c34e7a32e49580827444e5c7ee0f601dcc39a18832754beab7946e1ca3d5c4e57ba6de61a75b06151c0915d2ef9d7a39546f4f10658359aeef28dc3947ab89cb0659a75b06159f29294fa725df3af472a8de9e20cc4198833106620cc419207e33ec8e390ff1ca62eb4486867307c6206c29f826eff51f3bbd228156ffc1f9bbe817b9af475e38bbc87648ea15ef5bcde77a4eb25ce1b8bf6f7cdb01bb0b63f6a40d011976b1da6218c00d7812e095a36b5b5628ab40547ea5c544ba7dd4fb09c2d350a62c40d47d411141e643a0e83b512c9c7137278833106620cc41923fe39745628735152e29fc45086d10a220d8c0e58a310f32143c14a802cfbba055bff07e6efa05ee6bd1d78e2ef21d923a8582c30135f9dbe2b7a3ef055d87ba0e7588e66dc3b37566c74d4919a4b2466298c1757bdb17760a6bcfd71eac98579aacb15c2aad255baa959181a1d844508468fd6242c3ab87244e389b93c4198833106620c931b249a393c52a865d04d61114219826f0171fc4bebf7c01075204cbf657c72f459dfebc607768ec2dd3239c0723ee209bf4b7546d88f929ea13c3c7672e8e1c9d38406e92de69b43357768d8cd9993331dd61c0bfad780ae235d94b71d66a2bf654d6a6a148629c8520aa31142ca22342468400fe91fec3cea9130e261b9935c38833106620cc419263649347278a550cba09ac0427f5af8fde69bb6773f8e251bd636cc6bead49da3333b278c0eed1d85ba647380e47dc4137e96ea8db11fc7be6d7a98f0b5d8839f571b8df15bcd36866aeed1b19b3326663bac3817f5af015c46bb296e3acd457ecaa2d4e6a93753daa4c149528a44446848d0801fd23fd879d52261c4c37326b87106620cc419354a05e3f1e7a96ee71ce338406dcad701a3e33e165e0c8118d5afb65f94bc957422d835970ae3d5842a835478a6cd49fa8ef50c6a0793aa27024d0897cd2caa502495690a11e6239245d689250eea22742dc82f10209f943f827bd4f1a9e0e3bd67fdcfa01b58353265ecc589aed2d405698bb5170425d846af106620cc419883258ac7928bed10e214dc0da7e78f64ddfebaf274b0def1baa36a17158def9b9db649681ad0219d1b2ae642cc599793aea75cfab7e96ddad3559acb2c1612abac5644abb95532a145376a5e545728144f769d5538126634bf496a52a9a4dc48ec91851ed236246768b10ffb9f403cba7660e3c1bce35da6748c691a452afa509097611abc4198833106620c962b1df62e3442684d70329f973d86777ceb61d23b7a66e8ada55b13b5d86a52d3bd91332b66458c7698d031675d2eb8f57272df05c02b6856b3ad6c5a1cb2a56612c6058e4b1b162a2c5d54d0a9b952d2a375460a8fd4f829f453aca6d54dba93c521aa3f9477a90344d88721091a0bd40407e74f7e1e463ba28988dfd1b2c35086773106620cc419883283f40f87eb8f65ddfaba2d72d4e48dc73b8336fecdd0db7636886620ce999bab2c36518c9e57aaaef45d32bab5727ae185c40b70d6f0ad5559e6b42d684acf45916b24d5772ae05580aafd56aaa6154fca995524aa5354a4a56d4a9293e51cca3bd483a900423c830906120493fa27ca8f4b9e0245fa70bcdad9ab3c4198833106620ca0fd047dfc03dbb782ee93dccd392371cee0cdbfb37436dd8da2199fb3d46744cbc595cb2a45de4bc15754aebc5cbab895716adcf5bdab5fd68ead345a62b475695acbd55feabc15672acd54b8a9a5509aa1754c0a9a9534a9365336a61949ba93f449e86bd0a220e941848124fe89f2a3d2e780917c1c2f36b66acf106468044d58832b9bc1293fb78833106620cc41931a6217400b6b40baa1558620c85a8e1e9631299198d31d6e005aa425e645a6b10637c16f18ae4945e4ad08d6af9b14fe2f122d2988324cab96291f70ef1a9bab5f453658af106499572c5223a32643bc703cad7d14d962bc418e44d7544a6b95f909b1addaad044a8582b106620cc4198831ebe37445c048f610cb159ac4190f19d5149597350c2b570123d8432c566b10648b27766da1194dc72a86510d61839ad67471885ecacce20cc41988326db486570c8bbad5aaa52d45b48324a91620cc4192b1e18d41a56c3aad41461239c40188b690649522c41988324ec416278b4ea818972dee4706800515e20e42a8f8833106562e96bf21ca413465d892b0b420873f4e844506b202f3f127b8ef1f9d9bb9f27480e389bc3362d69aece119073165617ac0557b82ecb5c52b621674ac4c5a1cb1695d3aaf75494a67d47ba8524fa09cc134aa5ff4ae093a5266243a47648cdd1d9a31e i)*1000000+(SparseRibbonPort.atIndex 1024 0 0 208034 0 20 3 0x1b80000000000000000000000000000000000000000000000 0xb6db6db6d800 0x3039d0000086c5ebd7e200955) i) (i-3072) else
 (fun i:Nat=>(SparseRibbonPort.read 15 0xc4198833106620c72a4b80d66f25755c64af11514620c9f35422e4f5c5878bd9114310635b46828cee1524a8f55788a8a310648fb8dbd14ea6b03f047f9ceb598ac310b50309b8d2d3a451c41923ee36f453a9be6fc11fe73ad662b0c42d40c26e34b4e9147106620cc41988320dfb38e57f4aa794f2ab333e3e76d31065168950938ae4414505871107319e9327b58bcad2d51929134fda9ac12bda43dc419522a45543f68c6f027df49bc2a79cee7f57d72ed55d8c97cd272a3c545518833106620cc419883229c3e6d83b4bcd553b2cc64e8c8268fc19e643a606ff71065ffdb1db4b5652d490c93e311b1fbd3fdf6ad6c2097b1a9b8519e9f3936525bf496a8e95145e20cb9cd5ca684a45208669038dfa1bd5a76c2c5656f1acd74f0e9abd2f424e748028c59112a12dc419739ab94d0948a410cd2071bf437ab4ed858cd2de359ae9e1d357a5e849ce900518b2225425b8833106620cc4198833106620cc4198833106476a8c9d16c6247c352865109be0a5befe7e3ef971e96bc767684e9edcc4b80b6ec2dae5b0a35cf6a4cd201a2333c2661ac96d8d6b155614ac1697fcaf365cf2b84d6aaadc25962af7d58b2a9a55d4aae94e5a93650a2a9393fa25b2498a8f5911b21623fe87c2ceec1c8a36c0772cba615eb29084c2f106554da5f7437674ecc709673245a2ec456d87cb09f6063c0ec815aff6a14341e08198f8fded83da67a22f1fde28bbbd7718ebd1d76b9ec73b6e4e5c82391d70e2df29bd7b6546c76d61dab034a96892ceb19bdb2bd64f8c829948321d634ac5419a3b0d55cc8afcd59aa9f1516a9f55356a59049428eb5136a0e33f3678a4e671b5433c660a0b4a620caa2f4b1a8554e6d98832c3247645b18a410f0611d406d8131019dfce3fbd7f28fb19dd13b3976d0ebe9d483ab97496e955cea39ef7304e425ca0b8c5724ce5bdc76392a6e12da1db5cb6e86cb4d909aba359c6b7ad6c1acf34aa68e8d18da35334761aab9916722c975752aabd529299851969efd3a026784b6e93d12192368450486b906b1ff8c4198833106620cc41988329ccd128a21b400a77ecdfe9a0d305e598432f861b090210d40ec8040ffddfd040b6814cefcddc2bbca76aeee6dd91bb3c755ae539cc9391772a6e351c6638f36fb8dd59bc4b7926f30dc19b0eb6456c7cd8cdb30b45668d0d1c1a0ab408680cd215a112c0e56b6ab694e8293951849fa9364a6074a8291e1277a45946a08a190db20e0c4198833106620cc41988329ccd128 i)*1000000+(fun _=>0) i) (i-4096)
def c1_7(i:ℕ):ℕ:=
 if i<4096 then if i<2048 then if i<1024 then (columnReadPortVotes1 1024 15 32767 16 columnPortVotes130) (i-0) else
 entry 15 0xedbf7ebe6afa8df47bf4f7f607ef07b507ed0fd61a8a3e6c696cecb9d32b9ab7e75fbcbfd17462f4c5e967ec87ae0f3c1fa07da83d687f50fe51f8a3b5a7534f595dc2bf5ae9e5fc8ba717418f321fe83d907f20f6a0f5a1dd43b947e28ed69d4d3965750aed6ba797f22e9c5e863cc87fa0fc41fc83f903b7073b0f5b1d3635366a5cf915f0bb4577345f68bdd17ac8e991d207d40f421fe77fc81cd83a687b28fdb1cdd3e36688aea35f05bb22f445f88ba517e48fe91ed23dd079a0ff81d4aff9039b074d0e651f4a39ba6934d215d46be0b6a45e88bf1174a2fc91fd23da47ba0e941ff03a95fa207ee0fb61a4a396c77ece7d9efb3aee7ddcedb9fb73e6e7b7aea75f4ebf3b68b6e96df2db95b7ab6fd6dd3bb9b77b6ef9dda5bbab77d6efcddceb7dd6e9adeb5bf6b7e56f4aded5bfab7556f66dfcdbf737ae6ffcdef9bef379e6fdc5eb8ba52faa5f74bec97f92fdb5ff6beed7a9afe35faebf9d7eeaffd5f7abe5d7fcafb13ea27e94ff29f4abf657fcafcc5fd8bfd17ec07f00fb3bf440f941f343a7476d8e5e9efd3efa69ecebd9f7b3afd76fafdf5cdebbbd7f7aed75faebe5d7bbad375fcebadd7dbaed6dfddbb9b7f36f6bbcd77faefe5df65bd4b7e96fe2dd15ba5b7e36ea6dd39bfb37d66f2cdf99bd337466ff4de78bfe17bc2fb85fa97dc6f4b5fd6bead7cdaf435f46bedd7d3af475fcabe957f8afb15ea2bf857d0aff11fc23fe47d88fb91ea23d487d107420f643e881f283e6874e8ea51f5d34fa75f4ede9fbd3e7a7cece5f5ebeb4bd757afaf5caebd5d74bae775a6ebf9d75bafb75dadbbbb7336f66da577aaefd5deebbdcb7996e92df85ba8b7b16e86de8dbdb37f66facde59bf337a66e8cdfe9bcf17fc2f785f70bf52fb8de96bfad7d5af9b5e86be8d7dbafa75e8ebf957d2aff15f62bd457f0afa15fe23f847fc8fb11f723d447a90fa20e841ec87f603dc074c0fb81a783bd869d8ea71df739ee69dce9b9f1eb47b7676d4eda1dba3b7c76d2edf5db9777aeed1dda1bba377c6eecdda9bbed773aeff1bde37dc6f38dfb1bd6374c6fe8ded1baa37e46f48dd11bfc17b82fe05ec0ba817a25fc4bd497f62fac5ff8bef17ee2f9c5ff0bee17f42fa85f30bf617ecafb95e827e84ff09f453f3a7d22fd45fb0bf443d007f85f41bfd80d501f5039d075d0e7d1a9a3aba73f4d1e9d3b34fd68faf9f5d1eb53d7b3afcf5a0eba1d7c3ad475eddbabb7376fc6df4dba9b6a5decbba0b7e2efe0dec1ba837e06f40dd01bec37f86f70dfa9bd537da6fe4dec9bec17982f385d03bf077a0efe8bed17aa2fe45f48bfc17d82f485ea0bf817d02f405f423f90bf617ac2e985fa23d447d88f311d543da87f00e8a1f703ce07b407c80f981ee83ee87be8ecd1a9d39fa68f4e9d9a7eb47d74fad0f5d9ebb9d7e7ad075d0ebe1d6a3afc75d8ebe1b6a36ec6da4db42ef45de85bf177f06f60dd41bf037a06e80dfa1bd437486f30dd29bcd37ba6fd05ea0ba417e02e81df83bd077f45f68bd517f22fa45fe0bec17a42f505fc0be817a02fa11fc85fb0bd6174c2fd11ea23ec47988eaa1ed43f807450fb81e703d803d8073c0f781ef83df87bf8e671fff39ff7dfef7fda67facffe9ffb3fda7fadfe87fe8fff1ff541e8ffd02fd05fe0bea17ea01ce03ae072e0eb61f1a399c7d38d1d9a37348d7436d06dd0bb417684be80ba847441e823e907d41f541e907e60fa05fa0bfc17d42fd4034c072c0d341a743a346968ece9d1d3436693afc35d86b50d6816d49ba017a08f521d443aa07f037e81f903d807400ea06e80df01be806900e681eb03ad073d0d0d1a5a3b3a6874f8e9d06be0d681ae815a02b526e805d023a487510ea81ec0dfa07e40f601d003a81ba036806fb91f863e2374e9fb91d8639e17709e791fe13a04e953fd11f513f54f4a9d511d013a69f793ff51eb23b466979d527ce43962743ed15fd01f9c872c4d485fc4fa03f390e611d927bd0f3c3fe61f2d3e1673d9eac3eb0f95bf6d0fca1d2d342a72d9e8c3cb0f45bfb20e8c1d56351972b1ff07a35fe6bfb20d041d0a34197c31f707f70f4e1fde0e7c1f7a3dec7fecfb59fdbbbd6f6e5d2c7d60fb41ff03fec1ed83ef47bd8ffd9f6b3fb777adedcba58fac1f683fe07fe83b9075e8fdd1fdd395a7fbafe5bd397e62f711fb07cc0fda069c0efb1ece349c776ed3fdaa474c1fc43fc07a15fda069c0efb1ece349c776eeb5daa474c1fc43fc07a15fda07640efd1ff63d7a7434ef75a85ba48ff11d287f287f21f540f5c1cf63dfe75fed35df647b90fc83d407d00faa07ae0e7b1d1b348b69aefb23dc87e41ea03e807d5039687ce8f869f02ba0b6891fa43fa87bc0f4a1ee01fe03be077e0efe1cfe3bfe7bdce73fee7fbcfff9fd4bfa57faaffd5fe6bfa37f96ffadfedbffb7faeffdbfe77feeffe5de9bbeb77f6ef9ddfbbbef77feefb9dff3beaf7f5efbbdff7bd3f7d7efefdf3fbf7f7dfefffdfefbfdb7cf6fdedffdbefb7f76ff93f727f64fcc9fb53fea7f74fde9f4cbf597fb2fce5fdcbf797ff2ffa5fb9bff37f66fa5dfabbfd77e6efeddfbbbff77e86fa9df447fe80fd81dd83dd87dd8ee71cbb3dee7beeedddfbbb97efafdedfbfbf79fefbfdeffbfff7efee9fdd3bbdaeff5de8bbe977f2ef4ddf5bbfb77ceefdddf7bbff77dceff9df57bfaf7ddeffbde9fbebf7f7ef (i-1024) else
 if i<3072 then entry 15 0xbb8e971e6e3cecfad9e9b3f867a8cffb9fee3fbc7f81faf1e9d7ebafd04fe09fab7eca1fe43ec876a8f951a723fa47748ef31a963b2c6914d029ce53aca6994d1a9cf53e2a68acf959d2b3a15732af655aaabb557b6afed5ed2bba568e6e9cdf39b4f37be6faaddf9bff37cd9edb3a767eecfcf9f5f3a7e7afcf3f9e7abef57f2af531ece3f9c7ff8fc71e7e3dfc7ab8fdf1f7e3a7c7af8fcf1efa3f5cf4f1fbe3efc7cf8fbd1ffa3f583ff07a5bf650ef21a6435547ea8d391ed239a47548fa91fe63a927314d429d053e0a74d4d3a9d153b2a7e54d4a9ddcbe15752ae955f2abab57d6aeed5d52bea57f4ad195cb9bd737ee6edcdcf9b46cf4d9f5b3fb6747cf4f9e5f3dbe7f7cfdf9f663a157a98f671fce3ffc7e38f3f1efe3d5c7ef8fbf1d3e3d7c7e78f7d1fae7a78fdf1f7e3e7c7de8ffd1fac1ff83d2dfe7074e0ed61a383dac6a94e8b9a573b757eeae9d5f3ab42b7456f8ada95bf2b7656d2adfd5bdab7756d25dd4bbe976a95ed2bfa57e4aff95ef2bf657acae995e72bf757aeafad5fdabdb5752af655ee63f4c7ad8fdb1d363eec79d8fab1ed63a2c7e58f4b1eec3fd879b0fb61d2c3ed8fb71f2e3f5c7ee8fb03fd07fb83df07e2bfe20f8c1d543b9868a8d169f7abbf569daebb5d72b9e57bcaff95fb2bbc57f8aebada75bfcb7796fb2dd8d7f1af715d3ebd3d7e7ae8f5edebfbd74aafb55e6abfd57baafc55f9cbf597fb2ffa5ee4bec97e52eaa5ef4bfcc7eb8fdd1fc63d8c7518fbd1d263a1c79e8ea61ecc3a187471f4e3f9c7a68fad1fda3e747d307e60f4d7fc41f083e286850e951a2d34f57beaecb5ebab4e576cafb95df2bf45738af715d62bec57b96e72dd65b51af315f62bead7a5afcb5fe2bf3574eaf4d5d1abcb57aaafd55e8aba597ab2ff25fd4bdc97d92fca5d54bda97998ea71e8e3f8c7b18ea31f7a3a4c7438f3d1d4c3d987430e8e3e9c7f38f4d1f5a3fb47ce8fa60fcc1e9afa583b306a60d0c1dea39ac756cfc79a4f3a9e7d3cf75dfebbbd7699eeb3df67b9cf7b9eef3dfe7b54f7e9eed3df27b52f745ef8bdd97bf2f695eeabda19fa33fc67d4cfd99ff33e967eacff59f9b3fb67eecffd9f473f4e7f9cfcb9fd73f6e7fdcfa79faf3fde7e7cfef9fbf3fd87ffcffe9fd83f707fe0fa13fa27e80fe81ff03fb07fe0fe61fec3fb87ff0fe71fee3f547f68fd31fa43ff47e960ecc1a98343077a8e6b1d5b39b67b6ce5b9eb7396d68dae9b5f36becd69b6eb6df6db9db68d6e9adf35b54b7696fd2da8bbb177e2ed55dd2bbe576975eaebf5d7b3aea75f8ebd1d743afaf5e5ebee57af2fee5e5cbeb979b2fb65eecbd697ed2e9a5f74bf5179d2ff51eea3fe47bc8fb91eba3ce47e68f4d1d1a3fc87ab1f763e6c7a28fa51fca3d547da8ff51f743ed87a81fb81e9c1e8afd4834907420d2a1d6a346c7ab4fc69ccd3d9a766cfcd9a56baad735ad4b5f26b4cd759ae735ee6bd8d731ad515a62bd857f0ad12df25b4cb7d16ee2dfc5bf0b7335f66bf4d7a9afc35e56ba2d7f0af615e92ba257472ea65eccbf997b12fe25f84bd097452f4a5ea8bf547f68fb51e6a3db47d68e9d1e5a3eb17962f6c5fd8ba98f431f463f8c7ce0fbc1fe83ea87f50f9a1fb43d343a307fa1f320d441d583a2869a8f851a8d3b1a7734fe69f4d342d745af8b5a26ba4d6a9aed35fa6ba45768aee35f42b9856a0afc15d82ba4b7516e62dec5bb0b6935d06bd0d7a8afd15d22bd057e0ae815d42ba197a32fc65d44ba097492f525fa4bcc97422fe51eca3a947e28f451d0a3d5474a8fac5e58bdb17f62ea63d0c7d18fe31f383ef07fa0faa1fd43e687ed0f4d0fb41fe87d903da874d0e651f4a341a6a41d281f103a507350e5d1a7a34ba68bafe03d2034406840d481a28346868e8fcd1f9d3a7a733afa35dc07b7c7f78fcf1a9e3a3c68e9eaa7fb23a0c7e0cd1d3d54ff647408ee09ec27ef4f2f8fb1df9e7f34f3a9edaff323f267d8efcf3f9a79d4f6d7f711f7cbfeaf7d5fc09a627554fdf3ef71fae3b5c68def95fdbdfe47f688e7e5fc9b402750ee653dbdfe47f5c8fd31feabb936884d213f1cf97bfff7fbe1edc3e8e6a44f985db4f9ebfbd7fd6fd23fe986830fa39a913e6176d3e7afef5ff5bf48ff721d043ac46844d085d787ff1fdd7f96fdfdf9f87fb0fbf1f5f343f682fd1dfd2bf489e993faa1ecc3f187c38e849f9abaab7e86feb3f587989e913d327f54352873a8feb1a493a357ccad165f167e30f7e1eb43a24ff907e60f751a563eb673acf759deb3fd67f6cf8b9f973b6d7edaf5b5df6bfed72d6f5addb5bf6b7bb6e7adef5bbeb7fd6e65decbbb977f2eed5dfabb9bafb75eeebfdd79fafbf5efebffd7fd6f36df6dbddb7fb6f56dfadbdbb7f76e8cbe997f32f965facbed97fb2fee5f3cbf797df2ffe5fbb3ef67fecfe59f2b3f567dacff59fd63fec7f9afaf5fdebfc4fdf5ffebfd57feafdedffdbfe37eeafcedfb1bfcf7e7eff30f409ff20ec41f6a3b147b74fd69a6d3ada7db4e769eed3bda7fb4eed9f56bbad7f5af6b5d7ab97573eaffd5f96beed73daf7b5de6bfcd7f1afbaddedbfdb7f35fb6bdcd74daf5b5e76beed7bdaffb5ebebf7d79f2fbe5efcbff97476f4edf9dbcbb7d76e9edfbdbd7b79f6fbedefdbffb74e5f5cbfe97ed2fde2f7c5ff8bd98ff31f34becd7fbaf4f5f3ebf7d7ffafaabfb57d36fd6df (i-2048) else
 entry 15 0x9647448f891a923b247e48f931a093af269e4f9c9d39343276e4eac9f593db27364d4e5d1cbb097e12d425f04ba096812fca5a44bb296a52d0a5d14be317c52e9a5f48ba916922e645dc8bf117622e845a08be117c42e885d90b9a16a49fc93a327a64fcc9ed93df27fe4fd39e673dce74dcfca9d153a387e70f6e1e5c3a863fc67fe2d04df09b9c4fe0eec1df20b4417e82d08dffa7df4fbf3fdaff023fb17b84ff85ee275017c02ef05d427fdcf2e9ffe7f023fb17b84ff85ee275017402ef05d427fdcf2e9ffe7fe23f8c778cfd19f70bea36a0ce819f60bf237eb9ef53cfa79f9fad7ef11d463bb17fd2efc5fc13e827e02ef85cd1bf44f689ed53dfcfaf9fd08d131f913b7173e2ea19cc339c17582d413dae7ed4fb73ede7fbcf96bf488e931f9cbf897cd2e909f2139816942fa85a027a94fb79d353f3cf4f9ffc3e991f623a227f12f9a5d213e427504fa85a027a44f379eee7a6a7e79e9f3ff87fbc34787770fae1a5c353869bcfb79fcf3b9e74bce579eaf3b5e757cf979a9f3f3e737cf6f9ddf3526754cfa99cd33da6774cfe99f073a497c92e8f9f1f3b3e7adeedbda77baef6a3efdbdd8fbf1f693eea7df4fb99f7b3eee7dfcfb4e7fb4ff99fd73fb17e92fea5fccbfe97f7afe75feebf50ff31fee27f87fe1fe81ffb5fcbcfe03f2b0f961d2c34587324f649de93fd27ba4e749da93f52692cea59db33d6268a4d299a333a667cccd499d533ea6734cf699dd33fa67c1ce925f24b4c6758cfb19d133e26741cf5c5a38b97174e2f9c5f78b5517ac6d38df71bbe37fc6fa0dd71bde3680ee81dfd27eb4fb69d2d3dda7b34ea69fda7f4cfb89f733fce7a14fa79faf3e5e7f01fe487f10fa21a843a8a7d24fa29ec53b8a7cd4fb29fc93ef273e4f7c9df93ff27464f8c9a593f7269ccfb99dd93fb26872f8e5a3cba797cf2e5e5d7cb4f97dc4ef89a133db17562fac5f98b9a96a62f645a34b4e975d2fba5df4b9e97bd2d10dec1ba837306ec33f867f4cfe39d273d0e7a9cfdc9d453ebc7f78f6f1d2e7d1cfab9fec1d1e7ef0fbe1fc90f621f4435087514fa49f453d8a7714f9a9cb53aea7dd4f7a9aab3b157e2afa55d6abed573aaf755deabbb27f64d0e5f1cb47974f2f9e5cbcbaf969f2d389d7139e27bc4e6c5a58b4317462d4c5ec8b46969d2eba5f74bbe973d2f7a5a21bd837506e60dd867f0cf699d473d8e741cfc39d393cf27d78fef1ede3a5cfa39f573fd83a3cfde1f7c3ea61a7c3b7875f8edf9fbf34fe75fcfbf9cff3fef747ed1fda9fbb3f74fef8fdcbfbe7f7e7ef6fdddfbfbf7afeedfdfbfb437f46ff8dfa9bfb37fe6fd2dfd5bfeb7f36ff6dfddbffb7f2eff5dff3bfb77feefefdfefbfff7e91fea3fa27fe8ff49fd53ff27fb8ffc87d30fd4ffe9fe8bfe97ff13fe5ffabffe7fdcffbc7ff8fea61d8c35187430fab1cae3d5c7f1ceab9f5739ae7b5ceeb9fd73fce763cff1df73b51e7c3ceb9da73bfe777cee79def3bb677eced13dd27b48f751efa3dcc7bd8f6a1eee3dd87bf8f7e1ed0bda51faa3ea47fa8fcd1fda3f747ec8ffd1ff23e9c7eb8ff71fde3f3c7ef8fff1fb63f487f90fa61fac3f387f70ffe1fe27fe4fd41fa93fe87fd8fef1ffe3fa987630d461d0c3eac7758e871d253b4a7e94ff29a6b3ad67eaced59a173475686ad4d5d9abf95772afccdcdabb336a66f94daa9bbb37f66f6cdf59bab37ea6fb4dd69bbd37ba6e74daa3be47748eeb1da23beacf659eab3ed679ace959eeb3fe67bccfb99e733f667acce999e853a0a7419f433ec67f8cfa99f333f667a2cfb39ea13e6e7fb0fae1e807eb21aa434487310d091d853dca76d4efa9dd53faa7b54d2a9f553aaa6a2ad055fdcb4b569aad155f4cbd997732fd55cd2bf25764ad495fecbbd976a6e64dec9be937526d24da61bac36a86f70dfe1bbc37c86fe0dd167b837b19e633d467a0cfc99e933a26754cfd49ea93a527978ffd1ffc3ce87dd0ffa1fb43a4cfb60ea73d187d30fac87690e921cc434247f14fc29eb53f6a7fd4e6a9ed534aa7d54eaa9a8ab4157f72f8d5a4aba196932ea65cccb4a5744af895a12bf997bb2e765f6cbad969b2fd65dacbd5972b2e965f2cbec37386ed0dd21b52ce859fe33dc6748cea19d033f467e0cf449f893a127f30f4f1d1e3a787ff0f3a1f743fe87ed0e933e583a9cf461f4c3fa41a0a3ea0fea0fac1a523aa0f318e9f1f5e3b3c760cfabdda0baa7f74ffd5fcc63f716a26ecf3f6cfb067c0ced05fd4fe74fdf7fc11f89bb137779fef3ec134017f82ef73fc27dfbff08f719d09b99e680cd07deba7fc9f5f7fe11ee33a137d0cee19a033a237ae9ff27d7df5047bf2f8f3ce13b027602d48da7a7dc9e9f7ff71cee3adc69b8eebdd37b434fad3fb27fbdfa84764cf7c5f0134e1690ed0d3eb4fec9fef7d191f893bf97ff2d34daa13b426904f68dcc279f0f493f5efd7c3e786870d3f1ecf396f7c3ee99fd6bfb09f513f76feac3e187598f989aa33f217369ec53cb4ff99f613ea27eedff487e10e731d313fe268c2ff45a41bef0e873e9c3eb87b5bf330d261ef2342c7c58e8b1f96341c6894f929de53b9269a4eb49f693b96682ce859d8b35167e2cea39f0cbb197e32d14dd29b4337466f8cda59b9b375e6fbcdfa3bfd3768ed31dce3bf2cf5d9f7b3df67fecf479d0f3efe7bfcfff9d4f3dec7fd8ff71fd63edc7 (i-3072) else
 entry 15 0xe7c7778eaf1f1e3e6f76cff59ff7bffa7f7e9faa7f063ba27784f919ee0bd816a82d031f827e34f469eea7ed4fbf4fd53ec11fd13f6176c2e609fc0bb817bc2ff13f627ebcfdd3efa7ff4fb047f44fd85db0b5027f02ee05ef0bfc4fd89faf3f74fbe9ffd3f5f1a3e3dbc6878e6bdf53ff67faafed5fcb3f51ffe3ff611f1139c67584e919a233f867482d41dd827f74f5e9f753fea79a9fe53e7a7ef4fb847718e689ed13f427ac2e985d70be816982ef13d627544f579eba7a74ff49fef8f771f6e39bc6978d179ed7b43e734fe55fa33f4d7f41fd07fd0ffb1ff33ff911a423d8c7d18ec89f6134c2690cd039ec33b237c09fa13eca7f94f5a9d4a7d94fe29fcd3e727a2239c46988d231a3134a27544e585a40ba817f46d113f227f9cf3b9f773f6e7f70fbe1ed27f24f4447388d311a4634626944ea89cb0b4817502ee8da227e44ff39e773eee7edcfee1f7c3da4fe49faf0e5e1d3c3fb87370eae1f9c3b387c70e8e1d6f39de7bbcef79fef3f5e697cd1f9ebf397e74fcf9f9fdf3faf73defbbdef7bbef68bee97df2fb95f7abeed7dfafb4df75bed2fdf6fbabf73bef77ddefb9bf7d7ee79ffefbde7f7cfff9ff0bfee7f42ffc5fdcbff97ea2ff65ffebfa77e9efebdfcfbfb0ffb1ffe3fa4ffd9ffc1fe57fdafff5fe9bfd361a8e3b1c7e38d171d2e3e5c6a1ce639f873d8e771cef39ee739ce7d9cec39a273a4e759cd339f27354e7e9ced39d0f341e7b8efa1dde3bb877f0ef61dcc3b46772ced09deb3ba677ccee89df13b5277e4eec9dfd3bba77b4ee69dd53bea7681ed29dd07be0f6847e88ff11f463f4c7f98fcb1fd63fec7d10faa1fb43fe87ef0fd93f4a7f50feb1fa6c3fe46a98ed31a663dcc7d98f849aa93a527ca4e659fcb3d967d2cfd99eb3396675ccd239edcb9b97572fae5a5cbf797af2ede5fa4bbc97f92f725fd4b9c97592fb25a64bb697ed2f5a5cb4bf5176a2fd8ddb1bed175a2d18dcb1be6374c6d28dd51b9e37c0ef693dd27ab4ff69edd3f0a7f14fd29ee53f2e795cfab9e8a7a34ff09fb13fa27d64fb887510d221d843e086810ed91df239647448f891a923b247e48f931d89351268e4e5c9eb93f327664d4c9fb13b6277ccff99ef33b3973ccf625cc4bb896a92fa25da4ba896952eaa5a24bea97752f6a5a78bb3175e2f945fc8ba5168a2d445ee8b9d169a2ef45fd0bba17b42ea85cd27964fac9fd93d727de4e929f673a2e7a5cf5b9f953a2a7470fce1edc3cb87b887510d221d843e086810ed91df23 (i-4096)
def prevIndex1(i:ℕ):ℕ:=if i<2366 then i else if i<2374 then 2366 else i-2
def offer1(i:ℕ):Ticket:=
 if 2366≤ i∧i<2374 then
  if i=2366 then ⟨5,3,1,11000,1,83,7457978063⟩ else
  if i=2367 then ⟨5,3,1,11000,84,127,11411470611⟩ else
  if i=2368 then ⟨5,3,1,11000,128,158,14196885815⟩ else
  if i=2369 then ⟨5,3,1,11000,159,176,15814223675⟩ else
  if i=2370 then ⟨5,3,1,11000,177,191,17162005225⟩ else
  if i=2371 then ⟨5,3,1,11000,192,202,18150378362⟩ else
  if i=2372 then ⟨5,3,1,11000,203,223,20037272532⟩ else
  ⟨5,3,1,11000,224,229,20576385153⟩
 else
  let j:=prevIndex1 i
  ⟨c1_0 j,c1_1 j,c1_2 j,c1_3 j,c1_4 j,c1_5 j,(let a:=c1_6 j;if a=25100000000 then 26500000000 else a)⟩
def select1(i:ℕ):ℕ:=
 if 2366≤ i∧i<2374 then
  if i=2366 then 2311 else
  if i=2367 then 1235 else
  if i=2368 then 13475 else
  if i=2369 then 3235 else
  if i=2370 then 11171 else
  if i=2371 then 4931 else
  if i=2372 then 11587 else
  3459
 else c1_7 (prevIndex1 i)
def desk1:Panel:=
 ⟨⟨4582,offer1⟩,select1,8227,8195⟩
private def link1:ℕ→Bool:=fun i=>(desk1.book.row i).nextTo (desk1.book.row (i+1))
private theorem npJ7:CheckedSpan link1 0 192:=spanCheck Kq
private theorem npK2:CheckedSpan link1 192 384:=spanCheck Kq
private theorem npL3:CheckedSpan link1 384 576:=spanCheck Kq
private theorem npL8:CheckedSpan link1 576 768:=spanCheck Kq
private theorem npL9:CheckedSpan link1 768 960:=spanCheck Kq
private theorem npM0:CheckedSpan link1 960 1152:=spanCheck Kq
private theorem npJ8:CheckedSpan link1 1152 1344:=spanCheck Kq
private theorem npJ9:CheckedSpan link1 1344 1536:=spanCheck Kq
private theorem npK0:CheckedSpan link1 1536 1728:=spanCheck Kq
private theorem npK1:CheckedSpan link1 1728 1920:=spanCheck Kq
private theorem npK3:CheckedSpan link1 1920 2112:=spanCheck Kq
private theorem npK4:CheckedSpan link1 2112 2304:=spanCheck Kq
private theorem npK5:CheckedSpan link1 2304 2496:=spanCheck Kq
private theorem npK6:CheckedSpan link1 2496 2688:=spanCheck Kq
private theorem npK7:CheckedSpan link1 2688 2880:=spanCheck Kq
private theorem npK8:CheckedSpan link1 2880 3072:=spanCheck Kq
private theorem npK9:CheckedSpan link1 3072 3264:=spanCheck Kq
private theorem npL0:CheckedSpan link1 3264 3456:=spanCheck Kq
private theorem npL1:CheckedSpan link1 3456 3648:=spanCheck Kq
private theorem npL2:CheckedSpan link1 3648 3840:=spanCheck Kq
private theorem npL4:CheckedSpan link1 3840 4032:=spanCheck Kq
private theorem npL5:CheckedSpan link1 4032 4224:=spanCheck Kq
private theorem npL6:CheckedSpan link1 4224 4416:=spanCheck Kq
private theorem npL7:CheckedSpan link1 4416 4581:=spanCheck Kq
private theorem link1_full:CheckedSpan link1 0 4581:=(((((((((((((((((((((((npJ7.join npK2).join npL3).join npL8).join npL9).join npM0).join npJ8).join npJ9).join npK0).join npK1).join npK3).join npK4).join npK5).join npK6).join npK7).join npK8).join npK9).join npL0).join npL1).join npL2).join npL4).join npL5).join npL6).join npL7)
private def ballot1:ℕ→Bool:=fun i=>accepts forest1 16374 (desk1.book.row i) (desk1.select i)
private theorem ng4r:CheckedSpan ballot1 0 192:=spanCheck Kq
private theorem ng4w:CheckedSpan ballot1 192 384:=spanCheck Kq
private theorem ng4H:CheckedSpan ballot1 384 576:=spanCheck Kq
private theorem ng4M:CheckedSpan ballot1 576 768:=spanCheck Kq
private theorem ng4N:CheckedSpan ballot1 768 960:=spanCheck Kq
private theorem ng4O:CheckedSpan ballot1 960 1152:=spanCheck Kq
private theorem ng4s:CheckedSpan ballot1 1152 1344:=spanCheck Kq
private theorem ng4t:CheckedSpan ballot1 1344 1536:=spanCheck Kq
private theorem ng4u:CheckedSpan ballot1 1536 1728:=spanCheck Kq
private theorem ng4v:CheckedSpan ballot1 1728 1920:=spanCheck Kq
private theorem ng4x:CheckedSpan ballot1 1920 2112:=spanCheck Kq
private theorem ng4y:CheckedSpan ballot1 2112 2304:=spanCheck Kq
private theorem ng4z:CheckedSpan ballot1 2304 2496:=spanCheck Kq
private theorem ng4A:CheckedSpan ballot1 2496 2688:=spanCheck Kq
private theorem ng4B:CheckedSpan ballot1 2688 2880:=spanCheck Kq
private theorem ng4C:CheckedSpan ballot1 2880 3072:=spanCheck Kq
private theorem ng4D:CheckedSpan ballot1 3072 3264:=spanCheck Kq
private theorem ng4E:CheckedSpan ballot1 3264 3456:=spanCheck Kq
private theorem ng4F:CheckedSpan ballot1 3456 3648:=spanCheck Kq
private theorem ng4G:CheckedSpan ballot1 3648 3840:=spanCheck Kq
private theorem ng4I:CheckedSpan ballot1 3840 4032:=spanCheck Kq
private theorem ng4J:CheckedSpan ballot1 4032 4224:=spanCheck Kq
private theorem ng4K:CheckedSpan ballot1 4224 4416:=spanCheck Kq
private theorem ng4L:CheckedSpan ballot1 4416 4582:=spanCheck Kq
private theorem ballot1_full:CheckedSpan ballot1 0 4582:=(((((((((((((((((((((((ng4r.join ng4w).join ng4H).join ng4M).join ng4N).join ng4O).join ng4s).join ng4t).join ng4u).join ng4v).join ng4x).join ng4y).join ng4z).join ng4A).join ng4B).join ng4C).join ng4D).join ng4E).join ng4F).join ng4G).join ng4I).join ng4J).join ng4K).join ng4L)
theorem voted1:desk1.ok forest1 16374=true:=by
 simp only[Panel.ok,Bool.and_eq_true]
 refine⟨⟨?_,by decide+kernel⟩, ?_⟩
 · simp only[Book.linked,Bool.and_eq_true]
   refine⟨⟨⟨by decide,by decide+kernel⟩,by decide+kernel⟩,allN_eq.mpr ?_⟩
   intro i hi
   exact link1_full i (Nat.zero_le _) hi
 · refine allN_eq.mpr ?_
   intro i hi
   exact ballot1_full i (Nat.zero_le _) hi
end Iris71.Certificate.Corridor.Auction.Port
end
