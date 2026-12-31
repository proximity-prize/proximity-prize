import ProximityPrize.SubmissionLower.Arc117
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterExtract71 -/
section
/-! An exact filtration by successive powers of one factor.
Multiplication identifies each kernel with the next residual space. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

def extract(F:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E)):=
 V.comap (LinearMap.mul E _ F)

theorem mem_extract:G∈extract F V↔F*G∈V:=Iff.rfl

theorem extract_mul(F G:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E)):
  extract G (extract F V)=extract (F*G) V:=by
 ext H
 rw[mem_extract,mem_extract,mem_extract,mul_assoc]

theorem extract_le(hF:F≠0)(hV:V≤flat.frame E a w):
  extract F V≤flat.frame E a w:=
 fun _ h=>factor_small (hV (mem_extract.mp h)) hF

theorem extract_eq(hF:F≠0)(hV:∀p∈V,F∣p):
  finrank E (extract F V)=finrank E V:=by
 have hh:(extract F V).map (LinearMap.mul E _ F)=V:=by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  intro hp
  obtain⟨q,rfl⟩:=hV _ hp
  exact⟨q,hp,rfl⟩
 have he:=(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
  (fun _ _ he=>mul_left_cancel₀ hF he) (extract F V)).finrank_eq
 rwa[hh] at he

theorem extract_one(V:Submodule E (MvPolynomial Coord E)):extract 1 V=V:=by
 ext F
 rw[mem_extract,one_mul]

theorem extract_step[FiniteDimensional E V](hH:H≠0):
  Box.imageDim (Ideal.span {H}) V+finrank E (extract H V)=finrank E V:=by
 have hh:V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap =
   (extract H V).map (LinearMap.mul E _ H):=by
  ext p
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change p∈V∧Ideal.Quotient.mk _ p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨hp,q,rfl⟩
    exact⟨q,hp,rfl⟩
  rintro ⟨q,hq,rfl⟩
  exact⟨hq,q,rfl⟩
 have hs:=filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap V
 rw[hh,(Submodule.equivMapOfInjective (LinearMap.mul E _ H)
  (fun _ _ he=>mul_left_cancel₀ hH he) _).finrank_eq.symm] at hs
 exact hs

theorem extract_sum(hV:V≤flat.frame E a w)(hH:H≠0)(hF:F≠0)
  (hdiv:∀p∈V,F∣p)(j:ℕ):
  (∑i∈range j,Box.imageDim (Ideal.span {H}) (extract (F*H^i) V)) +
   finrank E (extract (F*H^j) V)=finrank E V:=by
 induction j with
 | zero=>rw[range_zero,sum_empty,zero_add,pow_zero,mul_one,extract_eq hF hdiv]
 | succ j ih=>
  have _:=Submodule.finiteDimensional_of_le
   (extract_le (mul_ne_zero hF (pow_ne_zero j hH)) hV)
  rw[sum_range_succ,add_assoc,pow_succ,←mul_assoc,←extract_mul (F*H^j) H,extract_step hH]
  exact ih

end Aster71.Layers
end
end

/- AsterEnvelope71 -/
section
/-! The residual box after removing the prescribed powers
and the tested factor. Empty boxes have zero rank. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

def debit(a w c d:ℕ):=
 if c≤a∧d≤w then flat.count (a-c) (w-d) else 0

theorem idx_pow(h:F≠0)(n:ℕ):idx (F^n)=n*idx F:=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  exact Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul,idx,weight_mul _ (pow_ne_zero _ h) h]
  exact congrArg (· + idx F) ih

structure Envelope(V:Submodule E (MvPolynomial Coord E))
  (a w c d:ℕ):Prop where
 frame:V≤flat.frame E (a-c) (w-d)
 fit:V≠ ⊥ → c≤a∧d≤w

namespace Envelope

theorem rank(h:Envelope V a w r t):finrank E V≤debit a w r t:=by
 unfold debit
 split
 · exact(Submodule.finrank_mono h.frame).trans_eq (flat.frame_rank _ _ _)
 rename_i he
 have hh:V= ⊥ := Classical.byContradiction (fun hn=>he (h.fit hn))
 rw[hh,finrank_bot]

theorem of_extraction(hV:V≤flat.frame E a w)(hF:F≠0)
  (hr:r≤F.totalDegree)(ht:t≤ idx F):
  Envelope (extract F V) a w r t:=by
 have h₀ {G:MvPolynomial Coord E} (hg:G∈extract F V) (hG:G≠0):
   r≤a∧t≤w∧G∈flat.frame E (a-r) (w-t):=by
  have hh:=flat_mem.mp (hV (mem_extract.mp hg))
  rw[totalDegree_mul_of_isDomain hF hG,idx,weight_mul _ hF hG] at hh
  rw[flat_mem]
  unfold idx at *
  omega
 refine⟨fun G hg=> ?_,fun hn=> ?_⟩
 · by_cases hG:G=0
   · rw[hG];exact Submodule.zero_mem _
   exact(h₀ hg hG).2.2
 by_contra h
 apply hn
 apply eq_bot_iff.mpr
 intro G hg
 apply(Submodule.mem_bot _).mpr
 by_contra hG
 exact h ⟨(h₀ hg hG).1,(h₀ hg hG).2.1⟩

end Envelope

def residual(D H:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E))
  (j z i:ℕ):=extract (D^(j-z)*H^i) V

theorem envelope(hV:V≤flat.frame E a w)
  (hp:Prior D T y a w r t z)(h:TypeCap H b u)(j i:ℕ):
  Envelope (residual D H V j z i) a w ((j-z)*r+i*b) ((j-z)*t+i*u):=by
 have hd:=pow_ne_zero (j-z) hp.ne
 have hh:=pow_ne_zero i h.prime.ne_zero
 refine Envelope.of_extraction hV (mul_ne_zero hd hh) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hh,pow_degree hp.ne,pow_degree h.prime.ne_zero,h.degree]
   exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
 change _≤weightedTotalDegree Fin.val (D^(j-z)*H^i)
 rw[weight_mul _ hd hh,←idx,←idx,idx_pow hp.ne,idx_pow h.prime.ne_zero,h.index]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _

end Aster71.Layers
end
end

/- AsterLayerStage71 -/
section
/-! A physical layer has high ambient contact at the initial
points. Passing to a complementary factor preserves this contact before
we remove its own powers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

structure Stage(T:Finset J) (y:J→ Coord→E) (a w j:ℕ)
  (V:Submodule E (MvPolynomial Coord E)):Prop where
 cap:V≤flat.frame E a w
 contact:∀F∈V,∀x∈T,F∈thick (y x) j

def roomAt(a w b u r t z j:ℕ):=debit a w ((j-z)*r+j*b) ((j-z)*t+j*u)

def partAt(H D:MvPolynomial Coord E)(V:Submodule E (MvPolynomial Coord E))
  (j z i:ℕ):=Box.imageDim (Ideal.span {H}) (residual D H V j z i)

/-- The smallest degree in a window controls the number of factors
    that can be removed, including the prior powers already extracted. -/
def depthBound(a r z L:ℕ):=(a+z*r)/(L+r)+1

namespace Stage
variable(h:Stage T y a w j V)(hp:Prior D T y a w r t z)
 (hH:TypeCap H b u)
include h

theorem small(h₀:j>a)(ht:T.Nonempty):V= ⊥ := by
 apply eq_bot_iff.mpr
 intro F hF
 apply(Submodule.mem_bot _).mpr
 by_contra hn
 obtain⟨x,hx⟩:=ht
 obtain⟨n,he⟩:=Exact.of_ne (y x) hn
 exact h₀.not_ge (((he.order.mp (h.contact _ hF _ hx)).trans he.upper).trans
  (flat_mem.mp (h.cap hF)).1)

include hp hH

theorem rank:
  finrank E V≤roomAt a w b u r t z j + ∑i∈range j,partAt H D V j z i:=by
 have he:=extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
  (fun F hF=>hp.divides (h.cap hF) (h.contact F hF)) j
 rw[←he,add_comm]
 exact Nat.add_le_add_right (envelope h.cap hp hH j j).rank _

theorem rank_trim{L:ℕ}(hl:0<L)(hb:L≤b):
  finrank E V≤roomAt a w b u r t z j +
   ∑i∈range (min j (depthBound a r z L)),partAt H D V j z i:=by
 let R:=depthBound a r z L
 by_cases hj:j≤R
 · rw[min_eq_left hj]
   exact h.rank hp hH
 have hs:a+z*r<R*(L+r):=by
  rw[show R=(a+z*r)/(L+r)+1 from rfl]
  exact(Nat.div_lt_iff_lt_mul (show 0<L+r by omega)).mp (by omega)
 have hj':R≤j:=by omega
 have h₁:=Nat.mul_le_mul_right r (show R≤j-z+z by omega)
 rw[Nat.add_mul] at h₁
 rw[Nat.mul_add] at hs
 have h₂:=Nat.mul_le_mul_left R hb
 have hbad:¬ ((j-z)*r+R*b≤a∧(j-z)*t+R*u≤w):=by omega
 have hzero:=(envelope h.cap hp hH j R).rank
 rw[debit,if_neg hbad] at hzero
 have he:=extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
  (fun F hF=>hp.divides (h.cap hF) (h.contact F hF)) R
 rw[min_eq_right hj',←he,add_comm]
 exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _

theorem forced(hc:IsRelPrime D H)(hf:∀p∈V,H^j∣p):
  finrank E V≤roomAt a w b u r t z j:=by
 have he:∀p∈V,D^(j-z)*H^j∣p:=
  fun p hp'=>hc.pow.mul_dvd (hp.divides (h.cap hp') (h.contact p hp')) (hf p hp')
 rw[←extract_eq (mul_ne_zero (pow_ne_zero (j-z) hp.ne)
  (pow_ne_zero j hH.prime.ne_zero)) he]
 exact(envelope h.cap hp hH j j).rank

omit hH hp in
theorem residual_contact(hS:S⊆T)
  (hd:∀x∈S,eval (y x) D≠0)
  (he:∀x∈S,Exact (y x) H (e x))
  (hF:F∈residual D H V j z i) (x)(hx:x∈S):
  F∈thick (y x) (j-i*e x):=by
 have hr:=((Exact.absent (hd x hx)).pow (j-z)).mul ((he _ hx).pow i)
 rw[mul_zero,zero_add] at hr
 exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))

end Stage
end Aster71.Layers
end
end

/- AsterLayerCost71 -/
section
/-! Normalize the leading and mixed coefficients by the tile
scale. A factor of 720 clears the numerical denominators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l:ℕ}

def strength(B:Box Coord)(l b u:ℕ):ℚ:=
 720*volume B.a B.b b u/(l:ℚ)^3

def charge(B:Box Coord)(l b u a w:ℕ):ℚ:=
 720*mixed B.a B.b b u a w/(l:ℚ)^2

theorem charge_add(B:Box Coord)(l b u a w r t:ℕ):
  charge B l b u (a+r) (w+t)=charge B l b u a w+charge B l b u r t:=by
 unfold charge mixed
 push_cast
 ring

theorem charge_mul(B:Box Coord)(l b u i a w:ℕ):
  charge B l b u (i*a) (i*w)=i*charge B l b u a w:=by
 unfold charge mixed
 push_cast
 ring

theorem charge_nonneg(hB:Room B)(l b u a w:ℕ):0≤charge B l b u a w:=by
 have hh:(B.b:ℚ)≤B.a:=by exact_mod_cast hB.flat.le
 unfold charge mixed
 apply div_nonneg _ (sq_nonneg _)
 apply mul_nonneg (by norm_num)
 apply div_nonneg _ (by norm_num)
 apply mul_nonneg _ (by positivity)
 have h₁:=mul_le_mul_of_nonneg_left hh (show 0≤(u:ℚ)*w by positivity)
 linarith only[h₁,(show 0≤(u:ℚ)*w*B.b by positivity),
  (show 0≤(u:ℚ)*a*B.b by positivity),(show 0≤(w:ℚ)*b*B.b by positivity)]

theorem charge_mono(hB:Room B)(l b u:ℕ)(ha:a≤r)(hw:w≤t):
  charge B l b u a w≤charge B l b u r t:=by
 have he:=charge_add B l b u a w (r-a) (t-w)
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at he
 exact(le_add_of_nonneg_right (charge_nonneg hB _ _ _ _ _)).trans_eq he.symm

theorem charge_balance(hB:Room B)(l:ℕ)
  (ha:(j-z)*r+i*b≤a)(hw:(j-z)*t+i*u≤w):
  charge B l b u (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3) ≤
   charge B l b u (a+3) (w+3)+z*charge B l b u r t -
   i*charge B l b u b u-j*charge B l b u r t:=by
 have hh:=charge_add B l b u ((j-z)*r+i*b) ((j-z)*t+i*u)
  (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
  charge_add B l b u ((j-z)*r),charge_mul,charge_mul] at hh
 have hz:(j:ℚ)≤((j-z:ℕ):ℚ)+z:=by exact_mod_cast (show j≤j-z+z by omega)
 linarith only[hh,mul_le_mul_of_nonneg_right hz (charge_nonneg hB l b u r t)]

theorem renormalize(hl:0<l)(B:Box Coord)(b u a w:ℕ)(f:ℚ):
  2*(f/(l:ℚ)^2)*(mixed B.a B.b b u a w/2)=(f/720)*charge B l b u a w:=by
 unfold charge
 ring

end Aster71.Layers
end
end

/- AsterGauge71 -/
section
/-! A scalar chart with rational slope s/20. Only the tile scale depends on the denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s:ℚ}{l:ℕ}

def vRate(u:ℕ):=2*u-5
def sRate(b u:ℕ):=max (33*vRate u/20) (2*(b-1))
def originRate(b u:ℕ):=max (33*vRate u) (40*(b-1))

def costH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=vRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2

def costM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=vRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure Gauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (sRate b u) (vRate u)
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*vRate u
 low:3≤u
 high:b≤251

namespace Gauge
variable(h:Gauge B b u l s)
include h

theorem band(hH:TypeCap H b u)(hi:3∈H.vars):
  Band B H b u (sRate b u) (vRate u) l:=
 ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.multiple,le_max_right ..,
  by have:=h.low;unfold vRate;omega⟩

theorem volume_eq:strength B l b u=costH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume costH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=costM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed costM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end Gauge

theorem gauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(vRate u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 have h₁:33*(l*vRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*vRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<vRate u:=by unfold vRate;omega
 have hp:0<l*vRate u:=by positivity
 have hm:120*l*vRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*vRate u)=120*l*vRate u:=by ring
 have hd:6*(20*l*vRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*sRate b u≤6*j:=by
  unfold sRate
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*vRate u/20)≤33*vRate u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*vRate u/20)=6*(l*(20*(33*vRate u/20))) by ring]
    rw[show l*(33*vRate u)=33*(l*vRate u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*vRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold sRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]

end Aster71.Layers
end
end

/- AsterLayerScale71 -/
section
/-! Rescaling the moving-part inequality and the error estimate.
No rounding is needed in the algebraic part of the proof. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}

def cube(x:ℚ):=(max 0 x)^3

theorem cube_pos(x:ℚ):0≤cube x:=pow_nonneg (le_max_left ..) _

theorem cube_mono{x y:ℚ}(h:x≤y):cube x≤cube y:=
 pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem cube_smul(hc:0≤C)(x:ℚ):cube (C*x)=C^3*cube x:=by
 unfold cube
 rw[←mul_pow,mul_max_of_nonneg _ _ hc,mul_zero]

theorem cube_bound(hl:0<l)(hf:0<f)
  (hh:27*(h/6)^2*g*(2*(f/l^2))^3≤(max 0 ((f/720)*M+(f/720)*ε-S₀))^3):
  6*720*(720*h/l^3)^2*g≤cube (M+ε-(720/f)*S₀):=by
 apply le_of_mul_le_mul_left _ (show 0<(f/720)^3 by positivity)
 rw[←cube_smul (by positivity)]
 rw[show f/720*(M+ε-720/f*S₀)=f/720*M+f/720*ε-S₀ by field_simp<;>ring]
 apply le_trans _ hh
 exact le_of_eq (by field_simp<;>ring)

theorem cube_error(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:117624*Y₀*τ*M≤ε^2*f):
  2*(117624/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(117624/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(117624*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring

theorem charge_le{l:ℕ}(hl:0<l)
  (hy:charge B l b u a w≤Y₀):
  mixed B.a B.b b u a w/2≤Y₀*(l:ℚ)^2/(2*720):=by
 unfold charge at hy
 have hh:=(div_le_iff₀ (by positivity:0<(l:ℚ)^2)).mp hy
 linarith only[hh]

end Aster71.Layers
end
end

/- AsterLayerBudget71 -/
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l:ℕ}{f τ Y₀ ε κ:ℚ}

structure Tested(B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
  (T:Finset J)(y:J→ Coord→E)(e:J→ℕ)(f κ:ℚ):Prop where
 model:Model B H b u
 chart:Accessible (Ideal.span {H})
 sep:pderiv 3 H≠0
 scale:0<l
 price:0<f
 scene:B.Scene H T y e (f/(l:ℚ)^2) (117624/(l:ℚ))
 orders:∀x∈T,Exact (y x) H (e x)
 positive:∀x∈T,0<e x
 top:charge B l b u b u≤κ

structure Margin(B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
 pos:0<ε
 window:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
  117624*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f

namespace Tested
variable(h:Tested B H b u l T y e f κ)
include h

theorem singular:((∑x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
 have hf:=B.mem_frame.mp h.model.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.mem_frame.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.scene.proper (v:=fun x=>e x-1) (partial_out h.sep) hf' (h.model.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
 rw[renormalize h.scale] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))

theorem total:((∑x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
 linarith only[Box.sum_extra e T,h.singular]

theorem total_min:((∑x∈T,e x:ℕ):ℚ)≤(f/720) *
  min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
 have hf:=h.price
 have one:f/720*(720/f)=1:=by field_simp
 have hi (n:ℕ):6*n≤(n-1)*n+12:=by
  by_cases he:n≤3
  · interval_cases n<;>decide
  have hn:(n-1)*n+n=n*n:=by
   rw[←Nat.succ_mul,show Nat.succ (n-1)=n by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=T) (fun x _=>hi (e x))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈T,e x:ℕ):ℚ) ≤
   ((∑x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[h.total]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular]

theorem error(hm:Margin B b u l a w T.card f κ ε):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(117624/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑x∈T,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.window
 exact⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
   (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩

end Tested
end Aster71.Layers
end
end

/- AsterLayerBound71 -/
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l a₀ w₀:ℕ}{f τ Y₀ ε κ:ℚ}{v:J→ℕ}

namespace Tested
variable(h:Tested B H b u l S y e f κ)
include h

theorem bound[Infinite E](hm:Margin B b u l a w S.card f κ ε)
  (ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈thick (y x) (v x)):
  6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
   cube (charge B l b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←cap_eq h.model.room.toStandard] at hV
 have he:=h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
  (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,renormalize h.scale] at he
 exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem residual_bound[Infinite E](hm:Margin B b u l a w S.card f κ ε)
  (hp:Prior D T y a w r t z)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j z i ≤
   cube (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope hV.cap hp hH j i
 by_cases h₀:residual D H V j z i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end Tested
end Aster71.Layers
end
end

/- AsterLayerConvex71 -/
section
/-! A supporting-plane proof of both convexity estimates.
The second permits the numerical checks on an interval to use only
its two endpoints. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{p x₀ x₁ x₂ c d g h s:ℚ}

theorem support_cube(hp:0≤p)(x:ℚ):
  3*p^2*x-2*p^3≤cube x:=by
 unfold cube
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx,zero_pow (by decide:3≠0)]
   exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
    (by positivity))
 rw[max_eq_right hx]
 have hh:0≤(x-p)^2*(x+2*p):=by positivity
 linarith only[hh]

theorem contact_cube(x:ℚ):
  3*(max 0 x)^2*x-2*(max 0 x)^3=cube x:=by
 unfold cube
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx];ring
 rw[max_eq_right hx];ring

theorem jensen(h:J→ℚ)(T:Finset J)(x:ℚ)(he: ∑z∈T,h z=T.card*x):
  T.card*cube x≤ ∑z∈T,cube (h z):=by
 have hh:=sum_le_sum (s:=T) (fun z _=>support_cube (le_max_left 0 x) (h z))
 rw[sum_sub_distrib,←mul_sum,he,sum_const,nsmul_eq_mul] at hh
 rw[←contact_cube]
 exact(le_of_eq (by ring)).trans hh

def scaled(h x:ℚ):=cube x/(6*720*h^2)

theorem scaled_pos(h x:ℚ):0≤ scaled h x:=
 div_nonneg (cube_pos _) (by positivity)

theorem scaled_lower(hp:0≤p)(hh:0<h)(x:ℚ):
  3*p^2*x-2*p^3*h≤(6*720)*scaled h x:=by
 have he:=support_cube (mul_nonneg hp hh.le) x
 unfold scaled
 field_simp
 linarith only[he]

theorem scaled_exact(hh:0<h)(x:ℚ):
  3*(max 0 x/h)^2*x-2*(max 0 x/h)^3*h=(6*720)*scaled h x:=by
 unfold scaled
 rw[←contact_cube]
 field_simp

theorem scaled_chord(hc:0≤c)(hd:0≤d)
  (hh:0<h)(hg:0<g)(hs:0<s)
  (he:h=c*g+d*s)(hx:x₀=c*x₁+d*x₂):
  scaled h x₀≤c*scaled g x₁+d*scaled s x₂:=by
 let p:=max 0 x₀/h
 have hp:0≤p:=div_nonneg (le_max_left ..) hh.le
 have h₁:=mul_le_mul_of_nonneg_left (scaled_lower hp hg x₁) hc
 have h₂:=mul_le_mul_of_nonneg_left (scaled_lower hp hs x₂) hd
 have h₀:3*p^2*x₀-2*p^3*h=6*720*scaled h x₀:=scaled_exact hh x₀
 have ht:3*p^2*x₀-2*p^3*h=3*p^2*(c*x₁+d*x₂)-2*p^3*(c*g+d*s):=by
  rw[←he,←hx]
 linarith only[ht,h₀,h₁,h₂]

end Aster71.Layers
end
end

/- AsterLayerAverage71 -/
section
/-! Jensen's inequality over the sample multiplicities, before
summing over either of the layer indices. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{g h d k c p Z₀:ℚ}{l:ℕ}{f κ ε:ℚ}

def debt(j i e:ℕ):ℚ:=(↑((j-i*e)*e:ℕ):ℚ)

def cell(h k c Z₀ d:ℚ)(e i j:ℕ):=
 scaled h (Z₀-i*k-j*c-d*debt j i e)

theorem cell_pos(h k c Z₀ d:ℚ)(e i j:ℕ):0≤cell h k c Z₀ d e i j:=
 scaled_pos _ _

theorem average(hh:0<h)
  (hg:6*720*h^2*g≤cube (Z₀-i*k-j*c-p*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ))):
  S.card*g≤ ∑x∈S,cell h k c Z₀ (p*S.card) (e x) i j:=by
 have he: ∑x∈S,(Z₀-i*k-j*c-(p*S.card)*debt j i (e x)) =
   S.card*(Z₀-i*k-j*c-p*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  simp only[debt,←Nat.cast_sum]
  ring
 have hj:=jensen _ _ _ he
 have h₀:=mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg S.card)
 unfold cell scaled
 rw[←sum_div,le_div_iff₀ (by positivity)]
 linarith only[h₀,hj]

def center(B:Box Coord)(l b u a w r t z:ℕ)(ε:ℚ):=
 charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t

def density(f:ℚ)(n:ℕ):=(720/f)*n

theorem Tested.average_bound[Infinite E]
  (h:Tested B H b u l S y e f κ)
  (hm:Margin B b u l a w S.card f κ ε)
  (hp:Prior D T y a w r t z)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)
  (h₀:0<strength B l b u)(i:ℕ):
  (S.card:ℚ)*partAt H D V j z i ≤
   ∑x∈S,cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (e x) i j:=
 average h₀ (h.residual_bound hm hp hV hS hd i)

theorem Tested.budget(h:Tested B H b u l S y e f κ):
  density f S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have he:(∑x∈S,((e x:ℚ)-1)*e x)=((∑x∈S,(e x-1)*e x:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
 rw[he,density]
 have hf:=h.price
 refine(mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
 exact le_of_eq (by field_simp)

end Aster71.Layers
end
end

/- AsterLayerTriangle71 -/
section
/-! Reindex the triangular sum by the power removed and the
positive excess of the layer above this power. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{N:ℕ}{h k c Z₀ d:ℚ}

theorem reindex_row(F:ℕ→ℚ)(hi:i≤N):
  (∑j∈range N,if i<j+1 then F (j+1) else 0) =
   ∑x∈range (N-i),F (i+x+1):=by
 conv_lhs=>rw[←Nat.add_sub_of_le hi,sum_range_add]
 rw[sum_eq_zero,zero_add]
 · exact sum_congr rfl fun x _=>if_pos (by omega)
 intro j hj
 rw[mem_range] at hj
 exact if_neg (by omega)

theorem triangle(F:ℕ→ℕ→ℚ)(hF:∀i j,0≤F i j)(N:ℕ):
  (∑j∈range N, ∑i∈range (j+1),F i (j+1)) ≤
   ∑i∈range N, ∑x∈range N,F i (i+x+1):=by
 have hh (j) (hj:j∈range N):
   (∑i∈range (j+1),F i (j+1)) =
   ∑i∈range N,if i<j+1 then F i (j+1) else 0:=by
  rw[←sum_filter]
  have he:(range N).filter (fun i=>i<j+1)=range (j+1):=by
   ext i
   simp only[mem_filter,mem_range]
   rw[mem_range] at hj
   omega
  rw[he]
 rw[sum_congr rfl hh,sum_comm]
 refine sum_le_sum fun i hi=> ?_
 rw[reindex_row _ (le_of_lt (mem_range.mp hi))]
 exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
  (fun x _ _=>hF _ _)

theorem triangle_trim(F:ℕ→ℕ→ℚ)(hF:∀i j,0≤F i j)
  (N R:ℕ)(hn:N≤144500):
  (∑j∈range N, ∑i∈range (min (j+1) R),F i (j+1)) ≤
   ∑i∈range R, ∑x∈range 144500,F i (i+x+1):=by
 have hh (j) (_:j∈range N):
   (∑i∈range (min (j+1) R),F i (j+1)) =
   ∑i∈range R,if i<j+1 then F i (j+1) else 0:=by
  rw[←sum_filter]
  have he:(range R).filter (fun i=>i<j+1)=range (min (j+1) R):=by
   ext i
   rw[mem_filter,mem_range,mem_range]
   omega
  rw[he]
 rw[sum_congr rfl hh,sum_comm]
 refine sum_le_sum fun i _=> ?_
 by_cases hi:i≤N
 · rw[reindex_row _ hi]
   exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun x _ _=>hF _ _)
 rw[sum_eq_zero]
 · exact sum_nonneg fun _ _=>hF _ _
 intro j hj
 rw[mem_range] at hj
 exact if_neg (by omega)

def row(h k c Z₀ d:ℚ)(N e i:ℕ):=
 ∑x∈range N,cell h k c Z₀ d e i (i+x+1)

def bill(h k c Z₀ d:ℚ)(N e:ℕ):=
 ∑i∈range N,row h k c Z₀ d 144500 e i

def occupancy(a w b u r t z N:ℕ):=
 ∑j∈range N,roomAt a w b u r t z (j+1)

end Aster71.Layers
end
end

/- AsterPrimitive71 -/
section
/-! Discrete fourth-power primitives bound both the midpoint
estimate and the estimate at a breakpoint. No improper integral occurs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

def fourth(y:ℚ):=(max 0 y)^4
def tail(y q:ℚ):=fourth y/(4*q)

theorem fourth_pos(y:ℚ):0≤fourth y:=by
 unfold fourth
 positivity

theorem fourth_le(y:ℚ):fourth y≤y^4:=by
 unfold fourth
 rcases le_total 0 y with h|h
 · rw[max_eq_right h]
 rw[max_eq_left h,zero_pow (by decide:4≠0)]
 positivity

theorem fourth_mono(h:y≤z):fourth y≤fourth z:=
 pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem tail_pos(y:ℚ)(hq:0<q):0≤tail y q:=
 div_nonneg (fourth_pos _) (by positivity)

theorem tail_mono(h:y≤z)(hq:0<q):tail y q≤tail z q:=
 div_le_div_of_nonneg_right (fourth_mono h) (by positivity)

theorem midpoint(y:ℚ)(hq:0<q):
  cube y≤tail (y+q/2) q-tail (y-q/2) q:=by
 rcases le_total y 0 with hy|hy
 · exact le_trans (by rw[cube,max_eq_left hy,zero_pow (by decide:3≠0)])
    (sub_nonneg.mpr (tail_mono (by linarith) hq))
 unfold tail
 rw[cube,max_eq_right hy,←sub_div,le_div_iff₀ (by positivity)]
 have hs:fourth (y+q/2)=(y+q/2)^4:=by
  rw[fourth,max_eq_right (by positivity)]
 rw[hs]
 linarith only[fourth_le (y-q/2),(show 0≤q^3*y by positivity)]

theorem right_end(y:ℚ)(hq:0<q):
  cube y≤tail (y+q) q-tail y q:=by
 have hh:=(cube_mono (show y≤y+q/2 by linarith)).trans (midpoint _ hq)
 rwa[add_sub_cancel_right,add_assoc,add_halves] at hh

theorem telescope{F P:ℕ→ℚ}(hp:∀n,0≤P n)
  (h:∀n,F n≤P n-P (n+1))(N:ℕ):
  ∑n∈range N,F n≤P 0:=by
 refine(sum_le_sum (s:=range N) (fun n _=>h n)).trans ?_
 rw[sum_range_sub']
 exact sub_le_self _ (hp _)

end Aster71.Layers
end
end

/- AsterCentered71 -/
section
/-! A row has one kink, at the multiplicity surplus times
the extracted power. The first estimate uses the ordinary and shifted
midpoint bounds on the two pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

def excess(y c p:ℚ)(m x:ℕ):=
 cube (y-c*((x:ℚ)+1)-p*(↑(x+1-m:ℕ)))

def centered(y q:ℚ)(m x:ℕ):=
 (↑(m-x:ℕ):ℚ)*cube y+tail (y-q*((↑(x-m:ℕ):ℚ)+1/2)) q

theorem centered_step(hc:0≤c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  excess y c p m x≤centered y (c+p) m x-centered y (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold excess centered
   rw[Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1≤ m from hx),
    Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
   have hh:=cube_mono (sub_le_self y (show 0≤c*((x:ℚ)+1) by positivity))
   linarith only[hh]
 unfold excess centered
 rw[Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m≤x+1 by omega),Nat.cast_zero,
  zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one]
 let z:=y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
 have h₁:y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1)≤z:=by
  unfold z
  rw[Nat.cast_sub hx]
  linarith only[mul_nonneg hc (Nat.cast_nonneg m:(0:ℚ)≤_)]
 have ht:=(cube_mono h₁).trans (midpoint z hq)
 convert ht using 1
 unfold z
 congr 2<;>ring

theorem centered_sum(hc:0≤c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,excess y c p m x)≤ m*cube y+tail (y-(c+p)/2) (c+p):=by
 have hh:=telescope (P:=centered y (c+p) m)
  (fun n=>add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cube_pos _)) (tail_pos _ hq))
  (centered_step hc hq _ _) N
 simpa[centered,div_eq_mul_inv] using hh

end Aster71.Layers
end
end

/- AsterSplitTail71 -/
section
/-! An alternative row estimate accounts for the decay along
the entire initial interval, even before the multiplicity breakpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

def splitTail(y c q:ℚ)(m x:ℕ):=
 tail (y-c*min x m) c-tail (y-c*m) c+tail (y-c*m-q*(↑(x-m:ℕ))) q

theorem splitTail_nonneg(hc:0<c)(hq:0<q)(y:ℚ)(m x:ℕ):
  0≤ splitTail y c q m x:=by
 have he:(((min x m):ℕ):ℚ)≤ m:=Nat.cast_le.mpr (min_le_right _ _)
 exact add_nonneg (sub_nonneg.mpr (tail_mono
  (sub_le_sub_left (mul_le_mul_of_nonneg_left he hc.le) y) hc)) (tail_pos _ hq)

theorem splitTail_step(hc:0<c)(hq:0<c+p)(y:ℚ)(m x:ℕ):
  excess y c p m x≤ splitTail y c (c+p) m x-splitTail y c (c+p) m (x+1):=by
 rcases lt_or_ge x m with hx|hx
 · unfold excess splitTail
   have hx':x+1≤ m:=hx
   rw[min_eq_left hx.le,min_eq_left hx',Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le hx',
    Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
   have hh:=right_end (y-c*((x:ℚ)+1)) hc
   rw[show y-c*((x:ℚ)+1)+c=y-c*x by ring] at hh
   linarith only[hh]
 unfold excess splitTail
 rw[min_eq_right hx,min_eq_right (show m≤x+1 by omega),sub_self,zero_add,zero_add,
  show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub hx]
 have hh:=right_end (y-c*((x:ℚ)+1)-p*((x:ℚ)-m+1)) hq
 exact hh.trans_eq (by congr 2<;>ring)

theorem splitTail_sum(hc:0<c)(hq:0<c+p)(y:ℚ)(m N:ℕ):
  (∑x∈range N,excess y c p m x) ≤
   fourth y/(4*c)-p*fourth (y-c*m)/(4*c*(c+p)):=by
 have hh:=telescope (splitTail_nonneg hc hq y m) (splitTail_step hc hq _ _) N
 apply hh.trans_eq
 simp only[splitTail,tail,Nat.zero_min,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero]
 field_simp
 ring

end Aster71.Layers
end
end

/- AsterRowCost71 -/
section
/-! Rewrite one row of the triangular sum in terms of the
two row estimates, with all numerical denominators displayed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

theorem row_eq(he:1≤e)(h k c z d:ℚ)(N i:ℕ):
  row h k c z d N e i =
   (∑x∈range N,excess (z-i*(k+c)) c (e*d) (i*(e-1)) x)/(6*720*h^2):=by
 rw[row,sum_div]
 refine sum_congr rfl fun x _=> ?_
 unfold cell scaled debt excess
 rw[show i+x+1-i*e=x+1-i*(e-1) by
  have h₀:i*e=i*(e-1)+i:=by rw[←mul_add_one,Nat.sub_add_cancel he]
  omega]
 push_cast
 congr 2
 ring

theorem row_centered(he:1≤e)(hc:0≤c)(hd:0<d)(h k z:ℚ)(N i:ℕ):
  row h k c z d N e i ≤
   ((e:ℚ)-1)*i*cube (z-i*(k+c))/(6*720*h^2) +
   fourth (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d)):=by
 have he':(1:ℚ)≤e:=by exact_mod_cast he
 have hq:0<c+e*d:=by positivity
 rw[row_eq he]
 refine(div_le_div_of_nonneg_right (centered_sum hc hq _ _ _) (by positivity)).trans ?_
 have h₁:=mul_le_mul_of_nonneg_right he' hd.le
 have h₂:=tail_mono
  (show z-i*(k+c)-(c+e*d)/2≤z-(c+d)/2-i*(k+c) by linarith only[h₁]) hq
 refine(div_le_div_of_nonneg_right (add_le_add le_rfl h₂) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail]
 by_cases hh:h=0
 · simp[hh]
 field_simp
 ring

theorem row_split(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N i:ℕ):
  row h k c z d N e i ≤
   fourth (z-i*(k+c))/(24*720*h^2*c) -
   (e*d)*fourth (z-i*(k+e*c))/(24*720*h^2*c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 rw[row_eq he]
 refine(div_le_div_of_nonneg_right (splitTail_sum hc hq _ _ _) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,
  show z-i*(k+c)-c*(i*((e:ℚ)-1))=z-i*(k+e*c) by ring]
 field_simp
 ring

end Aster71.Layers
end
end

/- AsterLayerBill71 -/
section
/-! Closed sums of the two row estimates. The first moment
with respect to row index is recovered from the cubic and quartic sums. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

def powers(z k:ℚ)(N m:ℕ):= ∑i∈range N,(max 0 (z-i*k))^m

def gross(h z k:ℚ)(N:ℕ):=powers z k N 4/(24*720*h^2)

def premium(h z k:ℚ)(N:ℕ):=
 (z*powers z k N 3-powers z k N 4)/(6*720*k*h^2)

def basic(h z k q:ℚ)(N:ℕ):=gross h (z-q/2) k N/q

theorem gross_pos(h z k:ℚ)(N:ℕ):0≤gross h z k N:=
 div_nonneg (sum_nonneg fun _ _=>fourth_pos _) (by positivity)

theorem moment(hk:0<k)(z:ℚ)(N:ℕ):
  ∑i∈range N,(i:ℚ)*cube (z-i*k) =
   (z*powers z k N 3-powers z k N 4)/k:=by
 unfold powers
 rw[eq_div_iff hk.ne',sum_mul,mul_sum,←sum_sub_distrib]
 refine sum_congr rfl fun i _=> ?_
 unfold cube
 rcases le_total 0 (z-i*k) with h|h
 · rw[max_eq_right h];ring
 rw[max_eq_left h];ring

theorem premium_pos(hk:0<k)(z h:ℚ)(N:ℕ):0≤premium h z k N:=by
 have he:=(eq_div_iff hk.ne').mp (moment hk z N)
 rw[premium,←he]
 exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _=>
  mul_nonneg (Nat.cast_nonneg _) (cube_pos _))) hk.le) (by positivity)

theorem bill_centered(he:1≤e)(hc:0≤c)(hd:0<d)
  (hh:0<h)(hk:0<k+c)(z:ℚ)(N:ℕ):
  bill h k c z d N e ≤
   ((e:ℚ)-1)*premium h z (k+c) N+basic h z (k+c) (c+d) N*(c+d)/(c+e*d):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>row_centered he hc hd h k z 144500 i)).trans_eq ?_
 simp only[sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
 rw[moment hk]
 unfold basic gross premium
 rw[show(∑i∈range N,fourth (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
 generalize powers z (k+c) N 3=x₁
 generalize powers z (k+c) N 4=x₂
 generalize powers (z-(c+d)/2) (k+c) N 4=x₃
 have hq':0<c+d:=by positivity
 field_simp

theorem bill_split(he:1≤e)(hc:0<c)(hd:0<d)
  (hh:0<h)(k z:ℚ)(N:ℕ):
  bill h k c z d N e ≤
   gross h z (k+c) N/c-e*d*gross h z (k+e*c) N/(c*(c+e*d)):=by
 have hq:0<c+e*d:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>row_split he hc hd hh k z 144500 i)).trans_eq ?_
 rw[sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
 unfold gross
 rw[show(∑i∈range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
   show(∑i∈range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
 generalize powers z (k+c) N 4=x₁
 generalize powers z (k+e*c) N 4=x₂
 field_simp

end Aster71.Layers
end
end

/- AsterLayerPremium71 -/
section
/-! Two uniform ways to pay for the excess at a singular
sample. The second completes a square before averaging. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

def Bound(h k c z d:ℚ)(N m:ℕ)(a t:ℚ):=
 0≤t∧ ∀e:ℕ,1≤e→e≤ m→ bill h k c z d N e≤a+((e:ℚ)-1)*e*t

theorem square_bound{A B q E:ℚ}(ht:0≤t)(hb:0≤B)
  (he:0≤E)(hq:0<q)
  (h:A^2*q≤4*B*t*E):A≤E*t+B/q:=by
 have h₁:=mul_le_mul_of_nonneg_right h hq.le
 have h₂:(A*q)^2≤(E*t*q+B)^2:=by
  linarith only[h₁,sq_nonneg (E*t*q-B)]
 have h₄:A*q≤E*t*q+B:=by
  by_cases hA:A*q<0
  · exact hA.le.trans (by positivity)
  exact(sq_le_sq₀ (le_of_not_gt hA) (by positivity)).mp h₂
 rw[←sub_le_iff_le_add',le_div_iff₀ hq]
 linarith only[h₄]

theorem excess_bound{A B E:ℚ}
  (hc:0≤c)(hd:0<d)(he:1≤E)(ht:0≤t)(hb:0≤B)
  (h:A≤t∨A^2*(c+d)≤4*B*t*d):
  (E-1)*A+B*(c+d)/(c+E*d)≤B+(E-1)*E*t:=by
 have hq:0<c+E*d:=by positivity
 have h₀:A≤E*t+(B*d)/(c+E*d):=by
  rcases h with h|h
  · exact h.trans ((le_mul_of_one_le_left ht he).trans (le_add_of_nonneg_right (by positivity)))
  apply square_bound ht (by positivity) (by positivity) hq
  have h₁:=mul_le_mul_of_nonneg_left h (show 0≤E by positivity)
  have h₂:=mul_le_mul_of_nonneg_left (show c+E*d≤E*(c+d) by
   linarith only[mul_le_mul_of_nonneg_right he hc]) (sq_nonneg A)
  linarith only[h₁,h₂]
 refine(add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he)) le_rfl).trans_eq ?_
 field_simp
 ring

theorem centered_bound(hc:0≤c)(hd:0<d)(hh:0<h)(hk:0<k+c)
  (ht:0≤t)
  (hp:premium h z (k+c) N≤t ∨
   (premium h z (k+c) N)^2*(c+d)≤4*basic h z (k+c) (c+d) N*t*d)(m:ℕ):
  Bound h k c z d N m (basic h z (k+c) (c+d) N) t:=by
 refine⟨ht,fun e he _=> ?_⟩
 exact(bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
  (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)

end Aster71.Layers
end
end

/- AsterGrossChord71 -/
section
/-! The marginal saving from increasing the order controls all larger orders. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

theorem support_fourth(hp:0≤p)(x:ℚ):
  4*p^3*x-3*p^4≤fourth x:=by
 unfold fourth
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx,zero_pow (by decide:4≠0)]
   exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
    (by positivity))
 rw[max_eq_right hx]
 have hh:0≤(x-p)^2*(x^2+2*p*x+3*p^2):=by positivity
 linarith only[hh]

theorem contact_fourth(x:ℚ):
  4*(max 0 x)^3*x-3*(max 0 x)^4=fourth x:=by
 unfold fourth
 rcases le_total x 0 with hx|hx
 · rw[max_eq_left hx];ring
 rw[max_eq_right hx];ring

theorem fourth_chord(hp:1≤p)(hq:p≤q)(x:ℚ):
  (p-1)*(fourth (x-c)-fourth (x-q*c)) ≤
   (q-1)*(fourth (x-c)-fourth (x-p*c)):=by
 have hh:=mul_le_mul_of_nonneg_left
  (support_fourth (le_max_left 0 (x-p*c)) (x-c)) (sub_nonneg.mpr hq)
 have hg:=mul_le_mul_of_nonneg_left
  (support_fourth (le_max_left 0 (x-p*c)) (x-q*c)) (sub_nonneg.mpr hp)
 have he:=congrArg (fun t:ℚ=>(q-1)*t) (contact_fourth (x-p*c))
 linarith only[hh,hg,he]

theorem gross_chord(hp:1≤p)(hq:p≤q)(h z k c:ℚ)(N:ℕ):
  (p-1)*(gross h z (k+c) N-gross h z (k+q*c) N) ≤
   (q-1)*(gross h z (k+c) N-gross h z (k+p*c) N):=by
 unfold gross powers
 rw[←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum]
 refine sum_le_sum fun j _=> ?_
 have ht:=fourth_chord (c:=(j:ℚ)*c) hp hq (z-j*k)
 rw[show z-j*k-j*c=z-j*(k+c) by ring,
   show z-j*k-q*(j*c)=z-j*(k+q*c) by ring,
   show z-j*k-p*(j*c)=z-j*(k+p*c) by ring] at ht
 exact ht

end Aster71.Layers
end
end

/- AsterGrossSplit71 -/
section
/-! Singular samples of order at least m are paid for by a single quartic comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

theorem gross_tail(hc:0<c)(hd:0<d)(hp:1<p)(hq:p≤q)(ht:0≤t)
  (h₀:d*(gross h z (k+c) N-gross h z (k+p*c) N)≤t*c*(c+d)*p*(p-1)):
  d*(gross h z (k+c) N/(c+d)-q*gross h z (k+q*c) N/(c+q*d))≤t*c*q*(q-1):=by
 have hq':1≤q:=hp.le.trans hq
 have ha:=gross_pos h z (k+q*c) N
 have hb:gross h z (k+q*c) N/(c+d)≤q*gross h z (k+q*c) N/(c+q*d):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' ha) hc.le
  linarith only[hh]
 refine(mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd.le).trans ?_
 rw[←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
 have h₁:=mul_le_mul_of_nonneg_left (gross_chord hp.le hq h z k c N) hd.le
 have h₂:=mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq')
 have h₃:=mul_le_mul_of_nonneg_left hq
  (show 0≤t*c*(c+d)*(q-1)*(p-1) by
   have:=sub_nonneg.mpr hq'
   have:=sub_nonneg.mpr hp.le
   positivity)
 linarith only[h₁,h₂,h₃]

theorem split_price{A B:ℚ}(hc:0<c)(hd:0<d)(hq:1≤q)
  (h₀:d*(A/(c+d)-q*B/(c+q*d))≤t*c*q*(q-1)):
  A/c-q*d*B/(c*(c+q*d))≤A/(c+d)+(q-1)*q*t:=by
 have hp:0<c+q*d:=by positivity
 have hg:0<c+d:=by positivity
 have he:A/c-q*d*B/(c*(c+q*d))=A/(c+d)+d*(A/(c+d)-q*B/(c+q*d))/c:=by
  field_simp
  ring
 rw[he]
 exact add_le_add le_rfl ((div_le_iff₀ hc).mpr (by linarith only[h₀]))

theorem split_bound{l:ℕ}(hc:0<c)(hd:0<d)(hh:0<h)
  (hm:2≤ m)(ht:0≤t)
  (hs:∀e:ℕ,2≤e→e< m →
   d*(gross h z (k+c) N/(c+d)-e*gross h z (k+e*c) N/(c+e*d))≤t*c*e*((e:ℚ)-1))
  (hb:m≤l →
   d*(gross h z (k+c) N-gross h z (k+m*c) N)≤t*c*(c+d)*m*((m:ℚ)-1)):
  Bound h k c z d N l (gross h z (k+c) N/(c+d)) t:=by
 refine⟨ht,fun e he hl=>(bill_split he hc hd hh k z N).trans
  (split_price hc hd (by exact_mod_cast he) ?_)⟩
 rcases lt_or_ge e m with hem|hem
 · by_cases he':2≤e
   · exact hs e he' hem
   have he':e=1:=by omega
   simp[he']
 exact gross_tail hc hd (by exact_mod_cast (show 1< m from hm))
  (by exact_mod_cast hem) ht (hb (hem.trans hl))

end Aster71.Layers
end
end

/- AsterValid71 -/
section
/-! A uniform test over all sample multiplicity distributions. Anchor values can be combined without recomputing an interior optimum. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}

variable{A κ σ:ℚ}


def meanDebt{J:Type}(S:Finset J)(w:J→ℕ)(i j:ℕ):=
 (∑x∈S,debt j i (w x))/(S.card:ℚ)

def meanCell{J:Type}(h k c z d:ℚ)(S:Finset J)(w:J→ℕ)(i j:ℕ):=
 scaled h (z-i*k-j*c-d*meanDebt S w i j)

def meanBill{J:Type}(h k c z d:ℚ)(N:ℕ)(S:Finset J)(w:J→ℕ):=
 ∑i∈range N,∑j∈range 144500,meanCell h k c z d S w i (i+j+1)

theorem mean_bill_le{J:Type}(S:Finset J)(w:J→ℕ)(hS:S.Nonempty)
  (h k c z d:ℚ)(N:ℕ):
  (S.card:ℚ)*meanBill h k c z d N S w≤ ∑x∈S,bill h k c z d N (w x):=by
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 unfold bill row meanBill
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun i _=> ?_
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun j _=> ?_
 generalize i+j+1=l
 have he: ∑x∈S,(z-i*k-l*c-d*debt l i (w x)) =
   (S.card:ℚ)*(z-i*k-l*c-d*meanDebt S w i l):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,meanDebt]
  field_simp
 unfold meanCell cell scaled
 rw[←sum_div,←mul_div_assoc]
 exact div_le_div_of_nonneg_right (jensen _ _ _ he) (by positivity)

def Valid(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
  (∀x∈S,1≤w x∧w x≤ m) →
  d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
  A+meanBill h k c z d N S w<σ

theorem Bound.valid(hb:Bound h k c z d N m a t)
  (hd:0<d)(ht:A+a+κ*t/d<σ):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have hl:=sum_le_sum (s:=S) (fun x hx=>hb.2 _ (hw x hx).1 (hw x hx).2)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
 have h₀:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 have hu:=mul_le_mul_of_nonneg_right hbudget hb.1
 have h₁:(∑x∈S,((w x:ℚ)-1)*w x)*t≤S.card*(κ*t/d):=by
  rw[←mul_div_assoc,le_div_iff₀ hd]
  linarith only[hu]
 apply lt_of_mul_lt_mul_left _ h₀.le
 linarith only[hl,h₁,mul_lt_mul_of_pos_left ht h₀,mean_bill_le S w hS h k c z d N]

theorem strict_blend(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hr:r<z)(ht:t<z):p*r+q*t<z:=by
 have he:=congrArg (fun y=>y*z) hs
 rcases hp.eq_or_lt with hh|hh
 · subst p
   simp only[zero_add] at hs
   simpa[hs] using ht
 linarith only[he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]

variable{h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂:ℚ}

theorem Valid.blend(h₀:Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
  (h₃:Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (eA:A≤p*A₁+q*A₂):
  Valid h k c z d N m A κ σ:=by
 intro J S w hS hw hbudget
 have h₄:meanBill h k c z d N S w ≤
   p*meanBill h₁ k₁ c₁ z₁ d N S w+q*meanBill h₂ k₂ c₂ z₂ d N S w:=by
  unfold meanBill meanCell
  rw[mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _=> ?_
  rw[mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _=>scaled_chord hp hq hh ha hb eh ?_
  rw[ez,ek,ec]
  linarith only[congrArg (fun y=>y*d*meanDebt S w i (i+j+1)) hs]
 have h₅:=strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
 linarith only[h₄,h₅,eA]

end Aster71.Layers
end
end

/- AsterSupply71 -/
section
/-! Interface to physical interpolation. At each multiplicity
level retain the span of its physical rows and the sum of these ranks. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}

structure Supply(T:Finset J) (y:J→ Coord→E) (a w N:ℕ)
  (P:ℕ→MvPolynomial Coord E→ Prop)(σ:ℚ) where
 spaces:ℕ→ Submodule E (MvPolynomial Coord E)
 proper:∀j<N,Stage T y a w (j+1) (spaces j)
 rows:∀j<N,spaces j≤Submodule.span E {F | P (j+1) F}
 lower:σ≤((∑j∈range N,finrank E (spaces j):ℕ):ℚ)

namespace Supply
variable(h:Supply T y a w N P σ)
include h

theorem extra(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hc:IsRelPrime D H)
  (hs:(occupancy a w b u r t z N:ℚ)<σ):
  ∃j<N, ∃F,P (j+1) F∧ ¬H^(j+1)∣F:=by
 by_contra! ht
 have hh (j) (hj:j<N):∀F∈h.spaces j,H^(j+1)∣F:=by
  have hm:Submodule.span E {F | P (j+1) F} ≤
    (Ideal.span {H^(j+1)}).restrictScalars E:=
   Submodule.span_le.mpr (fun F hF=>Ideal.mem_span_singleton.mpr (ht j hj F hF))
  exact fun F hF=>Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
 apply hs.not_ge
 refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj=> ?_))
 exact(h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))

theorem layer[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:Tested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:Margin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  finrank E (h.spaces j) ≤
   roomAt a w b u r t z (j+1) +
   ∑i∈range (min (j+1) (depthBound a r z L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) S e i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.room.first,one_weight] at h₁
  rw[hd.model.room.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum]
 refine add_le_add le_rfl (sum_le_sum fun i _=> ?_)
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 exact hd.residual_bound hm hp (h.proper j hj) hS hD i

theorem account[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:Tested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:Margin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  σ≤occupancy a w b u r t z N +
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t z ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r z L) hn
 unfold meanBill occupancy
 exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))

end Supply
end Aster71.Layers
end
end

end
end
noncomputable section
namespace Aster71.Layers
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.all false
open Finset
open scoped Classical
variable{J:Type}{S:Finset J}{e:J→ℕ}
  {h k c z d:ℚ}{π N:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
def tiltCell(h k c z d:ℚ)(π:ℕ)(S:Finset J)(e:J→ℕ)(i j:ℕ):=
 scaled h (z-i*k-↑(min j (π*i))*c-d*meanDebt S e i j)

def tiltBill(h k c z d:ℚ)(π N:ℕ)(S:Finset J)(e:J→ℕ):=
 ∑i∈range N, ∑j∈range 144500,tiltCell h k c z d π S e i (i+j+1)

theorem tilt_cube_gain{x y δ:ℚ}(hxy:x≤y)(hd:0≤δ):
  cube (y-δ)-cube (x-δ)≤cube y-cube x:=by
 rcases le_total x 0 with hx|hx
 · have he:cube x=0:=by simp[cube,max_eq_left hx]
   rw[he,sub_zero]
   exact(sub_le_self _ (cube_pos _)).trans (cube_mono (sub_le_self _ hd))
 have hy:=hx.trans hxy
 rcases le_total δ x with he|he
 · simp only[cube,max_eq_right hx,max_eq_right hy,max_eq_right (sub_nonneg.mpr he),
    max_eq_right (sub_nonneg.mpr (he.trans hxy))]
   have ht:0≤y+x-δ:=by linarith
   linarith only[mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy)) ht]
 refine(sub_le_self _ (cube_pos _)).trans ((cube_mono (sub_le_sub_left he y)).trans ?_)
 simp only[cube,max_eq_right hx,max_eq_right hy,max_eq_right (sub_nonneg.mpr hxy)]
 linarith only[mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hxy)]

private def rowGap(y c:ℚ)(m j:ℕ):=
 cube (y-↑(min (j+1) m)*c)-cube (y-m*c)

private theorem rowGap_le(y:ℚ)(hc:0<c)(m L:ℕ):
  ∑j∈range L,rowGap y c m j≤tail y c-tail (y-m*c) c-m*cube (y-m*c):=by
 let T (j:ℕ):=tail (y-j*c) c
 have h₀ (j:ℕ):0≤rowGap y c m j:=
  sub_nonneg.mpr (cube_mono (sub_le_sub_left
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hc.le) y))
 have h₁: ∑j∈range L,rowGap y c m j≤ ∑j∈range m,rowGap y c m j:=by
  rcases le_total L m with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _=>h₀ j)
  apply le_of_eq
  symm
  refine sum_subset (range_mono h) fun j _ hj=> ?_
  rw[mem_range] at hj
  simp[rowGap,min_eq_right (show m≤j+1 by omega)]
 refine h₁.trans ((sum_le_sum (g:=fun j=>T j-T (j+1)-cube (y-m*c)) ?_).trans_eq ?_)
 · intro j hj
   have hj':j+1≤ m:=mem_range.mp hj
   rw[rowGap,min_eq_left hj']
   refine sub_le_sub ?_ le_rfl
   have hr:=right_end (y-↑(j+1)*c) hc
   rw[show y-↑(j+1)*c+c=y-j*c by push_cast;ring] at hr
   exact hr
 · rw[sum_sub_distrib,sum_range_sub',sum_const,nsmul_eq_mul]
   simp[T]

private theorem tilt_row_le(hc:0<c)(hd:0<d)(hp:1≤π)(h k z:ℚ)
  (S:Finset J)(e:J→ℕ)(i L:ℕ):
  (∑j∈range L,tiltCell h k c z d π S e i (i+j+1)) -
   (∑j∈range L,meanCell h (k+π*c) 0 z d S e i (i+j+1)) ≤
  (tail (z-i*(k+c)) c-tail (z-i*(k+π*c)) c -
   ↑(π-1:ℕ)*((i:ℚ)*cube (z-i*(k+π*c))))/(6*720*h^2):=by
 let m:=(π-1)*i
 let y:=z-i*(k+c)
 have hm:i+m=π*i:=by
  rw[show m=(π-1)*i from rfl,Nat.sub_mul,one_mul]
  have:=Nat.mul_le_mul_right i hp
  omega
 have hy:y-m*c=z-i*(k+π*c):=by
  dsimp[y,m]
  push_cast [Nat.cast_sub hp]
  ring
 have hb:=rowGap_le y hc m L
 rw[hy,show(m:ℚ)= ↑(π-1:ℕ)*i from Nat.cast_mul ..,mul_assoc (↑(π-1:ℕ):ℚ)] at hb
 refine le_trans ?_ (div_le_div_of_nonneg_right hb (by positivity:0≤6*720*h^2))
 rw[←sum_sub_distrib,sum_div]
 refine sum_le_sum fun j _=> ?_
 have hx:i+min (j+1) m=min (i+j+1) (π*i):=by omega
 have hx':z-i*k-↑(min (i+j+1) (π*i))*c=y-↑(min (j+1) m)*c:=by
  rw[←hx,Nat.cast_add]
  unfold y
  ring
 have ht:y-m*c≤y-↑(min (j+1) m)*c:=sub_le_sub_left
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hc.le) y
 have hd':0≤d*meanDebt S e i (i+j+1):=by
  unfold meanDebt debt
  positivity
 rw[tiltCell,meanCell,mul_zero,sub_zero,hx',←hy,scaled,scaled,←sub_div]
 exact div_le_div_of_nonneg_right (tilt_cube_gain ht hd') (by positivity)

theorem tiltBill_le(hh:0<h)(hk:0<k)(hc:0<c)(hd:0<d)
  (hp:1≤π)(hS:S.Nonempty):
  tiltBill h k c z d π N S e≤ meanBill h (k+π*c) 0 z d N S e +
   ((gross h z (k+c) N-gross h z (k+π*c) N)/c -
    ↑(π-1:ℕ)*premium h z (k+π*c) N):=by
 rw[←sub_le_iff_le_add',tiltBill,meanBill,←sum_sub_distrib]
 refine(sum_le_sum (s:=range N) (fun i _=>tilt_row_le hc hd hp h k z S e i 144500)).trans_eq ?_
 have ht:0<k+π*c:=by positivity
 simp only[←sum_div,sum_sub_distrib,←mul_sum,tail]
 rw[moment ht]
 unfold gross premium
 rw[show(∑i∈range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
   show(∑i∈range N,fourth (z-i*(k+π*c)))=powers z (k+π*c) N 4 from rfl]
 generalize powers z (k+c) N 4=F
 generalize powers z (k+π*c) N 4=G
 generalize powers z (k+π*c) N 3=H
 field_simp
<;>ring

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset
open scoped Classical
variable{h k z d q Δ t κ σ:ℚ}{γ N m e:ℕ}
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
def sharedCenter(k z q:ℚ)(γ i j:ℕ):ℚ:=
 z-i*k-q*(↑(j-i*(γ+1):ℕ):ℚ)

def sharedCell(h k z d q:ℚ)(γ e i j:ℕ):ℚ:=
 scaled h (sharedCenter k z q γ i j-d*debt j i e)

def sharedRow(h k z d q:ℚ)(γ N e i:ℕ):ℚ:=
 ∑x∈range N,sharedCell h k z d q γ e i (i+x+1)

def sharedBill(h k z d q:ℚ)(γ N e:ℕ):ℚ:=
 ∑i∈range N,sharedRow h k z d q γ 144500 e i

def sharedMeanCell{J:Type}(h k z d q:ℚ)(γ:ℕ)
  (S:Finset J)(w:J→ℕ)(i j:ℕ):ℚ:=
 scaled h (sharedCenter k z q γ i j-d*meanDebt S w i j)

def sharedMeanBill{J:Type}(h k z d q:ℚ)(γ N:ℕ)
  (S:Finset J)(w:J→ℕ):ℚ:=
 ∑i∈range N,∑x∈range 144500,sharedMeanCell h k z d q γ S w i (i+x+1)

def SharedValid(h k z d q:ℚ)(γ N m:ℕ)(κ σ:ℚ):Prop:=
 ∀{J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
  (∀x∈S,1≤w x∧w x≤ m) →
  d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
  sharedMeanBill h k z d q γ N S w<σ

theorem shared_mean_bill_le{J:Type}(S:Finset J)(w:J→ℕ)(hS:S.Nonempty)
  (h k z d q:ℚ)(γ N:ℕ):
  (S.card:ℚ)*sharedMeanBill h k z d q γ N S w≤ ∑x∈S,sharedBill h k z d q γ N (w x):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 unfold sharedBill sharedRow sharedMeanBill
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun i _=> ?_
 rw[mul_sum,sum_comm (s:=S)]
 refine sum_le_sum fun x _=> ?_
 generalize i+x+1=j
 let c:=sharedCenter k z q γ i j
 have he:(∑a∈S,(c-d*debt j i (w a)))=(S.card:ℚ)*(c-d*meanDebt S w i j):=by
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,meanDebt]
  field_simp
 unfold sharedMeanCell sharedCell scaled
 rw[←sum_div,←mul_div_assoc]
 exact div_le_div_of_nonneg_right (jensen _ _ _ he) (by positivity)

private theorem shared_row_one_eq(h k z d q:ℚ)(γ N i:ℕ):
  sharedRow h k z d q γ N 1 i =
   (∑x∈range N,excess (z-i*k) d q (i*γ) x)/(6*720*h^2):=by
 rw[sharedRow,sum_div]
 refine sum_congr rfl fun x _=> ?_
 have hγ:i+x+1-i*(γ+1)=x+1-i*γ:=by rw[Nat.mul_succ];omega
 have hdebt:debt (i+x+1) i 1= ↑x+1:=by
  unfold debt
  simp only[mul_one,show i+x+1-i=x+1 by omega,Nat.cast_add,Nat.cast_one]
 simp only[sharedCell,sharedCenter,hγ,scaled,excess,hdebt]
 congr 2
 ring

private theorem shared_row_one(hh:0<h)(hd:0<d)(hq:0≤q)(γ N i:ℕ):
  sharedRow h k z d q γ N 1 i≤fourth (z-i*k)/(24*720*h^2*d) -
   q*fourth (z-i*(k+γ*d))/(24*720*h^2*d*(d+q)):=by
 have hpos:0<d+q:=by positivity
 rw[shared_row_one_eq]
 refine(div_le_div_of_nonneg_right (splitTail_sum hd hpos (z-i*k) (i*γ) N) (by positivity)).trans_eq ?_
 rw[Nat.cast_mul,show z-i*k-d*((i:ℚ)*γ)=z-i*(k+γ*d) by ring]
 field_simp<;>ring

theorem shared_bill_one(hh:0<h)(hd:0<d)(hq:0≤q)(γ N:ℕ):
  sharedBill h k z d q γ N 1≤gross h z k N/d-q*gross h z (k+γ*d) N/(d*(d+q)):=by
 have hpos:0<d+q:=by positivity
 refine(sum_le_sum (s:=range N) (fun i _=>shared_row_one (k:=k) (z:=z) hh hd hq γ 144500 i)).trans_eq ?_
 rw[sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
 unfold gross
 rw[show(∑i∈range N,fourth (z-i*k))=powers z k N 4 from rfl,
  show(∑i∈range N,fourth (z-i*(k+γ*d)))=powers z (k+γ*d) N 4 from rfl]
 field_simp<;>ring

private theorem shared_bill_le(hq:0≤q):sharedBill h k z d q γ N e≤bill h k 0 z d N e:=by
 unfold sharedBill sharedRow bill row
 refine sum_le_sum fun i _=>sum_le_sum fun x _=> ?_
 unfold sharedCell sharedCenter cell scaled
 simp only[mul_zero,sub_zero]
 have hcost:(0:ℚ)≤q*(↑(i+x+1-i*(γ+1):ℕ):ℚ):=mul_nonneg hq (Nat.cast_nonneg _)
 exact div_le_div_of_nonneg_right (cube_mono (by linarith only[hcost])) (by positivity)

private theorem shared_bill_many(hh:0<h)(hk:0<k)(hd:0<d)(hq:0≤q)
  (he:1≤e):sharedBill h k z d q γ N e ≤
   ((e:ℚ)-1)*premium h z k N+(gross h z k N/d)/e:=by
 have he':(0:ℚ)<e:=Nat.cast_pos.mpr (by omega)
 have hB:basic h z k d N≤gross h z k N/d:=by
  unfold basic gross powers
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hd.le
  exact sum_le_sum (fun i _=>fourth_mono (by linarith only[hd]))
 have hOld:bill h k 0 z d N e≤((e:ℚ)-1)*premium h z k N+basic h z k d N*d/(e*d):=by
  simpa only[add_zero,zero_add] using bill_centered he (c:=0) le_rfl hd hh (by simpa using hk) z N
 refine(shared_bill_le hq).trans (hOld.trans ?_)
 rw[show basic h z k d N*d/(e*d)=basic h z k d N/e by field_simp<;>ring]
 exact add_le_add le_rfl (div_le_div_of_nonneg_right hB he'.le)

private theorem shared_many_charge{B C E:ℚ}(hb:0≤B)(ht:0≤t)
  (he:2≤E)(hΔ:Δ≤B/4)(hC:C^2≤2*B*t):
  (E-1)*C+B/E≤B-Δ+(E-1)*E*t:=by
 have hp:0<E:=by linarith only[he]
 have hC':C≤E*t+(B/2)/E:=square_bound ht (by positivity) hp.le hp (by
  calc
   C^2*E≤(2*B*t)*E:=mul_le_mul_of_nonneg_right hC hp.le
   _=4*(B/2)*t*E:=by ring)
 have hB:B/(2*E)≤B/4:=by
  rw[div_le_iff₀ (by positivity:0<2*E)]
  nlinarith only[mul_nonneg hb (sub_nonneg.mpr he)]
 have he₀:0≤E-1:=by linarith only[he]
 calc
  _≤(E-1)*(E*t+(B/2)/E)+B/E:=add_le_add (mul_le_mul_of_nonneg_left hC' he₀) le_rfl
  _=(E-1)*E*t+B/2+B/(2*E):=by field_simp<;>ring
  _≤_:=by linarith only[hB,hΔ]

theorem shared_valid(hh:0<h)(hk:0<k)(hd:0<d)(hq:0≤q)
  (ht:0≤t)(hΔ:Δ≤(gross h z k N/d)/4)
  (hdiscount:Δ≤q*gross h z (k+γ*d) N/(d*(d+q)))
  (hpremium:2≤ m→premium h z k N^2≤2*(gross h z k N/d)*t)
  (hbudget:gross h z k N/d-Δ+κ*t/d<σ):SharedValid h k z d q γ N m κ σ:=by
 intro J S w hS hw htotal
 let B:=gross h z k N/d
 have hb:0≤B:=div_nonneg (gross_pos ..) hd.le
 have hfee (e:ℕ) (he:1≤e) (hem:e≤ m):
   sharedBill h k z d q γ N e≤B-Δ+((e:ℚ)-1)*e*t:=by
  by_cases he':e=1
  · subst e
    simp only[Nat.cast_one,sub_self,zero_mul,add_zero]
    exact(shared_bill_one hh hd hq γ N).trans (sub_le_sub_left hdiscount _)
  have he₂:2≤e:=by omega
  exact(shared_bill_many hh hk hd hq he).trans
   (shared_many_charge hb ht (by exact_mod_cast he₂) hΔ (hpremium (he₂.trans hem)))
 have hl:=sum_le_sum (s:=S) (fun x hx=>hfee (w x) (hw x hx).1 (hw x hx).2)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS)
 have hu:=mul_le_mul_of_nonneg_right htotal ht
 have hcharge:(∑x∈S,((w x:ℚ)-1)*w x)*t≤S.card*(κ*t/d):=by
  rw[←mul_div_assoc,le_div_iff₀ hd]
  linarith only[hu]
 have hlimit:=mul_lt_mul_of_pos_left (show B-Δ+κ*t/d<σ from hbudget) hn
 apply lt_of_mul_lt_mul_left _ hn.le
 linarith only[hl,hcharge,hlimit,shared_mean_bill_le S w hS h k z d q γ N]

end
end Aster71.Layers
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable{J:Type}{S:Finset J}{e:J→ℕ}
  {h k c z d q:ℚ}{π γ N:ℕ}
def tiltSharedCell(h k c z d q:ℚ)(γ π:ℕ)(S:Finset J)(e:J→ℕ)(i j:ℕ):=
 scaled h (z-i*k-↑(min j (π*i))*c-q*↑(j-i*(γ+1):ℕ)-d*meanDebt S e i j)

def tiltSharedBill(h k c z d q:ℚ)(γ π N:ℕ)(S:Finset J)(e:J→ℕ):=
 ∑i∈range N, ∑j∈range 144500,tiltSharedCell h k c z d q γ π S e i (i+j+1)

private theorem tilt_shared_step(hc:0<c)(hq:0≤q)(i j:ℕ):
  tiltSharedCell h k c z d q γ π S e i j-sharedMeanCell h (k+π*c) z d q γ S e i j ≤
   tiltCell h k c z d π S e i j-meanCell h (k+π*c) 0 z d S e i j:=by
 have he:z-i*(k+π*c)≤z-i*k-↑(min j (π*i))*c:=by
  rw[show z-i*(k+π*c)=z-i*k-↑(π*i:ℕ)*c by push_cast;ring]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (min_le_right _ _)) hc.le) _
 unfold tiltSharedCell sharedMeanCell sharedCenter tiltCell meanCell scaled
 rw[mul_zero,sub_zero,←sub_div,←sub_div,
  sub_right_comm _ (q*↑(j-i*(γ+1):ℕ)),sub_right_comm (z-i*(k+π*c)) _ _]
 exact div_le_div_of_nonneg_right
  (tilt_cube_gain (sub_le_sub he le_rfl) (mul_nonneg hq (Nat.cast_nonneg _))) (by positivity)

theorem tiltSharedBill_le(hh:0<h)(hk:0<k)(hc:0<c)(hd:0<d)
  (hq:0≤q)(hp:1≤π)(hS:S.Nonempty):
  tiltSharedBill h k c z d q γ π N S e≤ sharedMeanBill h (k+π*c) z d q γ N S e +
   ((gross h z (k+c) N-gross h z (k+π*c) N)/c -
    ↑(π-1:ℕ)*premium h z (k+π*c) N):=by
 rw[←sub_le_iff_le_add']
 refine le_trans ?_ (sub_le_iff_le_add'.mpr
  (tiltBill_le (N:=N) (e:=e) (z:=z) hh hk hc hd hp hS))
 unfold tiltSharedBill sharedMeanBill tiltBill meanBill
 rw[←sum_sub_distrib,←sum_sub_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[←sum_sub_distrib,←sum_sub_distrib]
 exact sum_le_sum fun j _=>tilt_shared_step hc hq i (i+j+1)

end Aster71.Layers
end
