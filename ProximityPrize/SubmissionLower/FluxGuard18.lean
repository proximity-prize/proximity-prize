import ProximityPrize.SubmissionLower.AffineQuick
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! The quadratic conjugate over the first three coordinates. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n r t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
structure Frame(φ:MvPolynomial Coord E →ₐ[E] Φ) (H G A B Δ:Script):Prop where
 ker:Banner.principal φ H
 frac:Fractions φ.toRingHom
 sep:φ (pd 3 H)≠0
 top:H.degreeOf 3=2
 linear:G.degreeOf 3=1
 nz:φ G≠0
 coeff:active A 1
 coeffnz:φ A≠0
 mid:active B 2
 disc:active Δ 2
 sq:φ G^2=φ Δ
 form:G=A*TT+B
def Twins(φ:MvPolynomial Coord E →ₐ[E] Φ)(G:Script)(x y:Φ):Prop:=
 ∃a b d:Φ,a∈floorRing φ∧b∈floorRing φ∧d∈floorRing φ∧d≠0 ∧
  x*d=a+b*φ G∧y*d=a-b*φ G
variable(h:Frame φ H G A B Δ)
theorem self_twins(hx:x∈floorRing φ)(G:Script):Twins φ G x x:=
 ⟨x,0,1,hx,zero_mem _,one_mem _,one_ne_zero,by simp,by simp⟩
theorem flip_twins(φ:MvPolynomial Coord E →ₐ[E] Φ)(G:Script):
  Twins φ G (φ G) (-φ G):=
 ⟨0,1,1,zero_mem _,one_mem _,one_mem _,one_ne_zero,by simp,by simp⟩
namespace Twins
theorem symm(hx:Twins φ G x y):Twins φ G y x:=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 exact⟨a,-b,d,ha,neg_mem hb,hd,hn,by rw[h₂];ring,by rw[h₁];ring⟩
theorem add(hx:Twins φ G x y)(hz:Twins φ G z w):Twins φ G (x+z) (y+w):=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 refine⟨a*r+p*d,b*r+q*d,d*r,add_mem (mul_mem ha hr) (mul_mem hp hd),
  add_mem (mul_mem hb hr) (mul_mem hq hd),mul_mem hd hr,mul_ne_zero hn hn',?_,?_⟩
 · linear_combination r*h₁+d*h₃
 linear_combination r*h₂+d*h₄
include h
theorem unique(hx:Twins φ G x y)(hz:Twins φ G x z):y=z:=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 have hf:=disjoint_pair h.ker h.top h.linear
  (sub_mem (mul_mem hb hr) (mul_mem hq hd)) (sub_mem (mul_mem ha hr) (mul_mem hp hd))
  (by linear_combination d*h₃-r*h₁)
 apply mul_right_cancel₀ (mul_ne_zero hn hn')
 linear_combination r*h₂-d*h₄+hf.2-φ G*hf.1
theorem mul(hx:Twins φ G x y)(hz:Twins φ G z w):Twins φ G (x*z) (y*w):=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 refine⟨a*p+b*q*φ Δ,a*q+b*p,d*r,add_mem (mul_mem ha hp)
  (mul_mem (mul_mem hb hq) (floor_active φ h.disc)),add_mem (mul_mem ha hq) (mul_mem hb hp),
  mul_mem hd hr,mul_ne_zero hn hn',?_,?_⟩
 · rw[mul_mul_mul_comm,h₁,h₃,←h.sq];ring
 rw[mul_mul_mul_comm,h₂,h₄,←h.sq];ring
theorem inv(hx:Twins φ G x y):Twins φ G x⁻¹ y⁻¹:=by
 by_cases hn:x=0
 · subst x
   have hy:y=0:=unique h hx (self_twins (zero_mem _) G)
   rw[hy,inv_zero]
   exact self_twins (zero_mem _) _
 have hy:y≠0:=fun he=>hn (unique h (he ▸ hx.symm:Twins φ G 0 x)
  (self_twins (zero_mem _) G))
 obtain⟨a,b,d,ha,hb,hd,hd',h₁,h₂⟩:=hx
 have eq:a*a-b*b*φ Δ=(x*d)*(y*d):=by rw[h₁,h₂,←h.sq];ring
 refine⟨a*d,-(b*d),a*a-b*b*φ Δ,mul_mem ha hd,neg_mem (mul_mem hb hd),
  sub_mem (mul_mem ha ha) (mul_mem (mul_mem hb hb) (floor_active φ h.disc)),
  by rw[eq];exact mul_ne_zero (mul_ne_zero hn hd') (mul_ne_zero hy hd'),?_,?_⟩
 · rw[eq,←mul_assoc,←mul_assoc x⁻¹ x d,inv_mul_cancel₀ hn,one_mul,h₂];ring
 rw[eq,mul_comm (x*d),←mul_assoc,←mul_assoc y⁻¹ y d,inv_mul_cancel₀ hy,one_mul,h₁];ring
end Twins
namespace Frame
include h
theorem lift(x:Φ):∃y,Twins φ G x y:=by
 have ht (i:Coord):∃y,Twins φ G (axis φ i) y:=by
  by_cases hi:i=3
  · subst i
    have ha:=self_twins (floor_active φ (h.coeff.weaken (by decide:(1:Coord)≤2))) G
    have hb:=self_twins (neg_mem (floor_active φ h.mid)) G
    have hz:=Twins.mul h ((flip_twins φ G).add hb) (Twins.inv h ha)
    have hv:(φ G + -φ B)*(φ A)⁻¹=axis φ 3:=by
     rw[h.form,map_add,map_mul,add_neg_cancel_right,axis,mul_comm (φ A),mul_assoc,
      mul_inv_cancel₀ h.coeffnz,mul_one]
    rw[hv] at hz
    exact⟨_,hz⟩
  exact⟨_,self_twins (floor_axis φ (by omega:i≤2)) G⟩
 have hf (P:Script):∃y,Twins φ G (φ P) y:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact⟨_,self_twins (floor_active φ (kept_iff.mp (WeightCap.const e))) _⟩
  | add P Q hP hQ=>
   obtain⟨_,hp⟩:=hP
   obtain⟨_,hq⟩:=hQ
   rw[map_add]
   exact⟨_,hp.add hq⟩
  | mul_X P i ih=>
   obtain⟨_,hp⟩:=ih
   obtain⟨_,hq⟩:=ht i
   rw[map_mul]
   exact⟨_,Twins.mul h hp hq⟩
 obtain⟨P,Q,hq,hx⟩:=h.frac x
 obtain⟨_,hp⟩:=hf P
 obtain⟨_,hq'⟩:=hf Q
 have he:=Twins.mul h hp (Twins.inv h hq')
 change φ P=x*φ Q at hx
 change φ Q≠0 at hq
 rw[hx,mul_assoc,mul_inv_cancel₀ hq,mul_one] at he
 exact⟨_,he⟩
def flip(h:Frame φ H G A B Δ):Φ →+* Φ where
 toFun x:=(h.lift x).choose
 map_zero':=Twins.unique h (h.lift 0).choose_spec (self_twins (zero_mem _) _)
 map_one':=Twins.unique h (h.lift 1).choose_spec (self_twins (one_mem _) _)
 map_add' x y:=Twins.unique h (h.lift _).choose_spec
  ((h.lift x).choose_spec.add (h.lift y).choose_spec)
 map_mul' x y:=Twins.unique h (h.lift _).choose_spec
  (Twins.mul h (h.lift x).choose_spec (h.lift y).choose_spec)
theorem flip_low(hx:x∈floorRing φ):h.flip x=x:=
 Twins.unique h (h.lift x).choose_spec (self_twins hx G)
theorem flip_axis(hP:active P 2):h.flip (φ P)=φ P:=
 h.flip_low (floor_active φ hP)
theorem flip_G:h.flip (φ G)= -φ G:=
 Twins.unique h (h.lift _).choose_spec (flip_twins φ G)
theorem flip_flip(x:Φ):h.flip (h.flip x)=x:=
 Twins.unique h (h.lift _).choose_spec (h.lift x).choose_spec.symm
theorem flip_mobius(ht:Transcendental Z z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃a b c d:Φ,a∈Z∧b∈Z∧c∈Z∧d∈Z ∧
   h.flip z*(c*z+d)=a*z+b∧c*z+d≠0:=by
 have hw:h.flip (h.flip z)∈IntermediateField.adjoin Z {h.flip z}:=by
  refine IntermediateField.adjoin_induction (F:=Z)
   (motive:=fun y _=>h.flip y∈IntermediateField.adjoin Z {h.flip z})
   ?_ ?_ ?_ ?_ ?_ (hgen (h.flip z))
  · rintro _ rfl
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  · intro a
    rw[h.flip_low (floor_base (show algebraMap Z Φ a∈Z from a.property))]
    exact IntermediateField.algebraMap_mem _ _
  · intro a b _ _ ha hb
    rw[map_add];exact add_mem ha hb
  · intro a _ ha
    rw[map_inv₀];exact inv_mem ha
  intro a b _ _ ha hb
  rw[map_mul];exact mul_mem ha hb
 rw[h.flip_flip] at hw
 obtain⟨a,b,c,d,he,hn⟩:=mobius ht (hgen _) hw
 exact⟨a,b,c,d,a.property,b.property,c.property,d.property,he,hn⟩
end Frame
end Flux18
end Aster71.Plane
end
end
section
/-! Bounding the transverse conjugate difference via an ordinary-degree ribbon. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n r t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def Low(n:ℕ)(P:Script):=active P 2∧P.totalDegree≤n
theorem Low.mono(hP:Low n P)(h:n≤m):Low m P:=⟨hP.1,hP.2.trans h⟩
theorem Low.add(hP:Low n P)(hQ:Low n Q):Low n (P+Q):=
 ⟨kept_iff.mp ((kept_iff.mpr hP.1).add (kept_iff.mpr hQ.1)),
  total_of_cap ((WeightCap.of_total hP.2).add (WeightCap.of_total hQ.2))⟩
theorem Low.neg(hP:Low n P):Low n (-P):=
 ⟨kept_iff.mp ((kept_iff.mpr hP.1).neg),total_of_cap (WeightCap.of_total hP.2).neg⟩
theorem Low.mul(hP:Low n P)(hQ:Low m Q):Low (n+m) (P*Q):=
 ⟨mult_active hP.1 hQ.1,total_of_cap ((WeightCap.of_total hP.2).mul (WeightCap.of_total hQ.2))⟩
theorem Low.zero:Low n (0:Script):=⟨kept_iff.mp WeightCap.zero,by simp⟩
theorem Low.one:Low n (1:Script):=⟨kept_iff.mp WeightCap.one,by simp⟩
theorem Low.const(c:E):Low n (MvPolynomial.C c:Script):=
 ⟨kept_iff.mp (WeightCap.const c),by simp⟩
def Short(φ:Script →ₐ[E] Φ)(G:Script)(n:ℕ)(x:Φ):=
 ∃P Q:Script,Low n P∧Low n Q∧x=φ P+φ Q*φ G
structure Size(A B Δ:Script) (b:ℕ):Prop where
 coeff:A.totalDegree+1≤b
 mid:B.totalDegree≤b
 disc:Δ.totalDegree≤2*b
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)
namespace Short
theorem plain(φ:Script →ₐ[E] Φ)(G:Script)(hp:Low n P):Short φ G n (φ P):=
 ⟨P,0,hp,Low.zero,by simp⟩
theorem zero:Short φ G n 0:=⟨0,0,Low.zero,Low.zero,by simp⟩
theorem add(hx:Short φ G n x)(hy:Short φ G n y):Short φ G n (x+y):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 obtain⟨U,V,hU,hV,rfl⟩:=hy
 exact⟨_,_,hP.add hU,hQ.add hV,by rw[map_add,map_add];ring⟩
theorem neg(hx:Short φ G n x):Short φ G n (-x):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 exact⟨_,_,hP.neg,hQ.neg,by rw[map_neg,map_neg];ring⟩
theorem cast(hx:Short φ G n x)(m:ℕ):Short φ G n (x*(m:Φ)):=by
 induction m with
 | zero=>rw[Nat.cast_zero,mul_zero];exact zero
 | succ m ih=>rw[Nat.cast_succ,mul_add,mul_one];exact ih.add hx
theorem sign(hx:Short φ G n x)(m:ℕ):Short φ G n ((-1:Φ)^m*x):=by
 induction m with
 | zero=>simpa
 | succ m ih=>rw[pow_succ',mul_assoc,neg_one_mul];exact ih.neg
theorem sum{ι:Type}{S:Finset ι}{f:ι→Φ}
  (hx:∀i∈S,Short φ G n (f i)):Short φ G n (∑i∈S,f i):=by
 induction S using Finset.cons_induction with
 | empty=>rw[Finset.sum_empty];exact zero
 | cons i S hi ih=>
  rw[Finset.sum_cons]
  simp only[Finset.forall_mem_cons] at hx
  exact hx.1.add (ih hx.2)
include h
theorem flip(hx:Short φ G n x):Short φ G n (h.flip x):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 exact⟨_,_,hP,hQ.neg,by rw[map_add,map_mul,h.flip_axis hP.1,h.flip_axis hQ.1,h.flip_G,map_neg];ring⟩
theorem fixed[CharP Φ 2130706433](hx:Short φ G n x)(he:h.flip x=x):
  ∃P:Script,Low n P∧φ P=x:=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 rw[map_add,map_mul,h.flip_axis hP.1,h.flip_axis hQ.1,h.flip_G] at he
 have hn:(2:Φ)≠0:=by simpa using (CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide)
 refine⟨P,hP,mul_left_cancel₀ hn ?_⟩
 linear_combination he
include s
theorem mul(hx:Short φ G n x)(hy:Short φ G m y):
  Short φ G (n+m+2*b) (x*y):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 obtain⟨U,V,hU,hV,rfl⟩:=hy
 have hD:Low (2*b) Δ:=⟨h.disc,s.disc⟩
 refine⟨P*U+(Q*V)*Δ,P*V+Q*U,((hP.mul hU).mono (by omega)).add ((hQ.mul hV).mul hD),
  (((hP.mul hV).add (hQ.mul hU)).mono (by omega)),?_⟩
 simp only[map_add,map_mul,←h.sq]
 ring
theorem axis(i:Coord):Short φ G b (φ A*φ (MvPolynomial.X i)):=by
 by_cases hi:i=3
 · subst i
   have hB:Low b B:=⟨h.mid,s.mid⟩
   refine⟨_,1,hB.neg,Low.one,?_⟩
   rw[h.form,map_add,map_mul,map_neg,map_one]
   ring
 have hx:active (MvPolynomial.X i:Script) 2:=by
  intro j hj
  rw[mem_vars_iff_degreeOf_ne_zero,degreeOf_X] at hj
  split at hj<;>omega
 have hA:Low A.totalDegree A:=⟨h.coeff.weaken (by decide),le_rfl⟩
 have hi':Low 1 (MvPolynomial.X i:Script):=⟨hx,(totalDegree_X i).le⟩
 rw[←map_mul]
 exact plain _ _ ((hA.mul hi').mono s.coeff)
theorem expand_aux(hx:Short φ G (3*b*n) x)(hm:n≤m):
  Short φ G (3*b*m) (φ A^(m-n)*x):=by
 induction m,hm using Nat.le_induction with
 | base=>simpa
 | succ m hm ih=>
  have hA:Low b A:=⟨h.coeff.weaken (by decide),le_trans (Nat.le_succ _) s.coeff⟩
  rw[Nat.succ_sub hm,pow_succ',mul_assoc]
  convert mul h s (plain φ G hA) ih using 1<;>ring
theorem mon(ν:Coord →₀ ℕ)(e:E)(hn:((monomial ν e:Script)).totalDegree≤n):
  Short φ G (3*b*n) (φ A^n*φ (monomial ν e)):=by
 have he:∀P:Script,Short φ G (3*b*P.totalDegree) (φ A^P.totalDegree*φ P) →
   P.totalDegree≤n→ Short φ G (3*b*n) (φ A^n*φ P):=by
  intro P hx hp
  have hy:=expand_aux h s hx hp
  rwa[←mul_assoc,←pow_add,Nat.sub_add_cancel hp] at hy
 refine he _ ?_ hn
 refine MvPolynomial.induction_on_monomial
  (motive:=fun P:Script=>Short φ G (3*b*P.totalDegree) (φ A^P.totalDegree*φ P)) ?_ ?_ ν e
 · intro e
   rw[totalDegree_C,mul_zero,pow_zero,one_mul]
   exact plain _ _ (Low.const _)
 · intro P i ih
   by_cases hp:P=0
   · rw[hp,zero_mul,map_zero,mul_zero];exact zero
   rw[totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X,pow_succ,map_mul,mul_mul_mul_comm]
   convert mul h s ih (axis h s i) using 1<;>ring
theorem expand(hp:P.totalDegree≤n):Short φ G (3*b*n) (φ A^n*φ P):=by
 rw[P.as_sum,map_sum,Finset.mul_sum]
 refine sum fun ν hν=>mon h s _ _ ?_
 exact(totalDegree_monomial_le _ _).trans ((le_totalDegree hν).trans hp)
theorem ribbon_pair(hp:∀i≤m,x*z^i∈sheet φ (fun _=>1) (fun _=>1) n n):
  Short φ G (6*b*n+2*b) ((φ A^n*x)*h.flip (φ A^n*x)*(z-h.flip z)^m):=by
 have hv (i) (hi:i≤m):Short φ G (3*b*n) (φ A^n*x*z^i):=by
  obtain⟨P,hp,_,he⟩:=hp i hi
  rw[mul_assoc (φ A^n) x,←he]
  exact expand h s (total_of_cap hp)
 rw[sub_pow,Finset.mul_sum]
 apply sum
 intro i hi
 have hu:=flip h (hv (m-i) (by omega))
 rw[map_mul,map_pow] at hu
 have hr:=((mul h s (hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hu).sign
  (i+m)).cast (m.choose i)
 convert hr using 1<;>ring
end Short
namespace Frame
include h s
theorem pair_height[CharP Φ 2130706433]
  (hp:∀i≤2*m,x*z^i∈sheet φ (fun _=>1) (fun _=>1) n n)(hx:x≠0):
  ∃P Q:Script,Low (6*b*n+2*b) P∧Low (6*b*n+2*b) Q∧φ Q≠0 ∧
   φ P=φ Q*((z-h.flip z)^2)^m:=by
 let y:=φ A^n*x
 have hy:y≠0:=mul_ne_zero (pow_ne_zero n h.coeffnz) hx
 have hf:h.flip (y*h.flip y)=y*h.flip y:=by rw[map_mul,h.flip_flip,mul_comm]
 have ht:h.flip ((z-h.flip z)^2)=(z-h.flip z)^2:=by
  rw[map_pow,map_sub,h.flip_flip];ring
 have hp':=Short.ribbon_pair h s hp
 rw[pow_mul] at hp'
 obtain⟨P,hP,hp₀⟩:=Short.fixed h hp' (by
  change h.flip (y*h.flip y*_)=_
  rw[map_mul,hf,map_pow,ht])
 have ho:=Short.ribbon_pair h s (m:=0) (x:=x) (z:=z) (n:=n)
  (fun i hi=>hp i (by omega))
 rw[pow_zero,mul_one] at ho
 obtain⟨Q,hQ,hq₀⟩:=Short.fixed h ho hf
 refine⟨P,Q,hP,hQ,?_,by rw[hq₀];exact hp₀⟩
 rw[hq₀]
 exact mul_ne_zero hy ((map_ne_zero h.flip).mpr hy)
end Frame
end Flux18
end Aster71.Plane
end
end
section
/-! Fractional coordinates and a quadratic relation over the two-variable base. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
structure Fractional(φ:Script →ₐ[E] Φ) (G:Script) (z:Φ) (P Q W:Script):Prop where
 first:active P 2
 second:active Q 2
 last:active W 2
 qnz:φ Q≠0
 wnz:φ W≠0
 eval:z*φ W=φ P+φ Q*φ G
variable(h:Frame φ H G A B Δ)
namespace Frame
include h
theorem flip_ne[CharP Φ 2130706433](hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  h.flip z≠z:=by
 intro he
 have hv:h.flip (φ G)=φ G:=by
  refine IntermediateField.adjoin_induction (F:=Z) (motive:=fun y _=>h.flip y=y)
   ?_ ?_ ?_ ?_ ?_ (hgen (φ G))
  · rintro _ rfl;exact he
  · intro a
    exact h.flip_low (floor_base a.property)
  · intro a b _ _ ha hb
    rw[map_add,ha,hb]
  · intro a _ ha
    rw[map_inv₀,ha]
  intro a b _ _ ha hb
  rw[map_mul,ha,hb]
 rw[h.flip_G] at hv
 have hn:(2:Φ)≠0:=by simpa using (CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide)
 exact mul_ne_zero hn h.nz (by linear_combination -hv)
theorem exists_fractional(hn:h.flip z≠z):∃P Q W,Fractional φ G z P Q W:=by
 have ht:Twins φ G z (h.flip z):=(h.lift z).choose_spec
 obtain⟨x,y,t,hx,hy,ht,htn,hz,hf⟩:=ht
 have hyn:y≠0:=by
  intro he
  apply hn
  apply mul_right_cancel₀ htn
  rw[hf,hz,he,zero_mul,add_zero,sub_zero]
 obtain⟨P,U,hP,hU,hu,hp⟩:=chart_floor hx
 obtain⟨Q,V,hQ,hV,hv,hq⟩:=chart_floor hy
 obtain⟨W,J,hW,hJ,hj,hw⟩:=chart_floor ht
 have a:=hU.weaken (by decide:(1:Coord)≤2)
 have b:=hV.weaken (by decide:(1:Coord)≤2)
 have c:=hJ.weaken (by decide:(1:Coord)≤2)
 refine⟨P*V*J,Q*U*J,W*U*V,mult_active (mult_active hP b) c,
  mult_active (mult_active hQ a) c,mult_active (mult_active hW a) b,?_,?_,?_⟩
 · rw[map_mul,map_mul,hq]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero hyn hv) hu) hj
 · rw[map_mul,map_mul,hw]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero htn hj) hu) hv
 simp only[map_mul,hp,hq,hw]
 linear_combination φ U*φ V*φ J*hz
theorem fixed_relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃a b c:Φ,a∈Z∧b∈Z∧c∈Z∧(a≠0∨b≠0) ∧
   a*z*h.flip z+b*(z+h.flip z)=c:=by
 obtain⟨a,b,c,d,ha,hb,hc,hd,he,hdn⟩:=h.flip_mobius ht hgen
 have hs:=congrArg h.flip he
 rw[map_mul,map_add,map_mul,map_add,map_mul,h.flip_flip,h.flip_low (floor_base ha),
  h.flip_low (floor_base hb),h.flip_low (floor_base hc),h.flip_low (floor_base hd)] at hs
 have h₀:a+d=0:=(mul_eq_zero.mp (show(h.flip z-z)*(a+d)=0 by
  linear_combination he-hs)).resolve_left (sub_ne_zero.mpr hn)
 refine⟨c,d,b,hc,hd,hb,?_,?_⟩
 · by_contra! hcd
   exact hdn (by rw[hcd.1,hcd.2,zero_mul,add_zero])
 linear_combination he+z*h₀
theorem base_relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃L M N:Script,active L 1∧active M 1∧active N 1∧(L≠0∨M≠0) ∧
   φ L*z*h.flip z+φ M*(z+h.flip z)=φ N:=by
 obtain⟨a,b,c,ha,hb,hc,hnz,he⟩:=h.fixed_relation ht hn hgen
 obtain⟨P,U,hP,hU,hu,hp⟩:=chart_base ha
 obtain⟨Q,V,hQ,hV,hv,hq⟩:=chart_base hb
 obtain⟨W,J,hW,hJ,hj,hw⟩:=chart_base hc
 refine⟨P*V*J,Q*U*J,W*U*V,mult_active (mult_active hP hV) hJ,
  mult_active (mult_active hQ hU) hJ,mult_active (mult_active hW hU) hV,?_,?_⟩
 · rcases hnz with ha|hb
   · left
     have h₀:φ (P*V*J)≠0:=by
      rw[map_mul,map_mul,hp]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hu) hv) hj
     exact fun h=>h₀ (by rw[h,map_zero])
   right
   have h₀:φ (Q*U*J)≠0:=by
    rw[map_mul,map_mul,hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hv) hu) hj
   exact fun h=>h₀ (by rw[h,map_zero])
 simp only[map_mul,hp,hq,hw]
 linear_combination φ U*φ V*φ J*he
end Frame
namespace Fractional
variable(r:Fractional φ G z P Q W)
include r
theorem notzero:Q≠0∧W≠0:=
 ⟨fun hz=>r.qnz (by rw[hz,map_zero]),fun hz=>r.wnz (by rw[hz,map_zero])⟩
include h
theorem conjugate:h.flip z*φ W=φ P-φ Q*φ G:=by
 have he:=congrArg h.flip r.eval
 rw[map_mul,h.flip_axis r.last,map_add,map_mul,h.flip_axis r.first,h.flip_axis r.second,
  h.flip_G,mul_neg,←sub_eq_add_neg] at he
 exact he
theorem square:(z-h.flip z)^2*φ (W^2)=φ ((2*Q)^2*Δ):=by
 have he:(z-h.flip z)*φ W=2*φ Q*φ G:=by linear_combination r.eval-r.conjugate h
 rw[map_pow,←mul_pow,he,mul_pow,map_mul,map_pow,map_mul,map_ofNat,h.sq]
theorem relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃L M N:Script,active L 1∧active M 1∧active N 1∧(L≠0∨M≠0) ∧
   L*(P^2-Δ*Q^2)+2*M*P*W=N*W^2:=by
 obtain⟨L,M,N,hL,hM,hN,h₀,he⟩:=h.base_relation ht hn hgen
 refine⟨L,M,N,hL,hM,hN,h₀,low_injective h.ker h.sep ?_ ?_ ?_⟩
 · apply kept_iff.mp
   have ha:=kept_iff.mpr r.first
   have hb:=kept_iff.mpr r.second
   have hc:=kept_iff.mpr r.last
   have hd:=kept_iff.mpr h.disc
   have h₁:=kept_iff.mpr (hL.weaken (by decide:(1:Coord)≤2))
   have h₂:=kept_iff.mpr (hM.weaken (by decide:(1:Coord)≤2))
   have h₃:WeightCap (mask (2:Coord)) 0 (2:Script):=by
    simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)
   exact(h₁.mul ((ha.pow 2).sub (hd.mul (hb.pow 2)))).add (((h₃.mul h₂).mul ha).mul hc)
 · exact mult_active (hN.weaken (by decide)) (kept_iff.mp ((kept_iff.mpr r.last).pow 2))
 simp only[map_add,map_mul,map_sub,map_pow,map_ofNat,←h.sq]
 have hv:φ P^2-φ G^2*φ Q^2=z*φ W*(h.flip z*φ W):=by rw[r.eval,r.conjugate h];ring
 rw[hv]
 linear_combination φ W^2*he-φ M*φ W*r.eval-φ M*φ W*r.conjugate h
end Fractional
end Flux18
end Aster71.Plane
end
end
section
/-! Elementary orders of factors in the three free coordinates. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def Exact(F:Script)(n:ℕ)(P:Script):= ∃U:Script,P=F^n*U∧ ¬ F∣U
theorem prime_deg(hF:Prime F):0<F.totalDegree:=by
 by_contra! h
 obtain he:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
 have hn:F.coeff 0≠0:=fun h=>hF.ne_zero (he.trans (by rw[h,map_zero]))
 exact hF.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
theorem prime_dvd_deg(hF:Prime F)(hp:P≠0)(hd:F^n∣P):n≤P.totalDegree:=by
 induction n generalizing P with
 | zero=>omega
 | succ n ih=>
  obtain⟨Q,hQ⟩:=hd
  rw[pow_succ',mul_assoc] at hQ
  rw[hQ] at hp ⊢
  have hn:=right_ne_zero_of_mul hp
  have ht:=ih hn (dvd_mul_right ..)
  rw[totalDegree_mul_of_isDomain hF.ne_zero hn]
  have:=prime_deg hF
  omega
theorem prime_C(hF:Prime F){c:E}(hc:c≠0):¬ F∣MvPolynomial.C c:=by
 intro he
 have hn:(MvPolynomial.C c:Script)≠0:=(map_ne_zero_iff _ (C_injective Coord E)).mpr hc
 have h:=prime_dvd_deg (n:=1) hF hn (by rwa[pow_one])
 rw[totalDegree_C] at h
 omega
theorem prime_two[CharP E 2130706433](hF:Prime F):¬ F∣(2:Script):=by
 have hn:(2:E)≠0:=by simpa using (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
 simpa only[map_ofNat] using prime_C hF hn
namespace Exact
theorem get(hF:Prime F)(hp:P≠0):∃n,Exact F n P:=
 ⟨_,(FiniteMultiplicity.of_prime_left hF hp).exists_eq_pow_mul_and_not_dvd⟩
theorem lower(hp:Exact F n P):F^n∣P:=by
 obtain⟨U,hU,_⟩:=hp
 exact⟨U,hU⟩
theorem upper(hp:Exact F n P)(hF:Prime F)(hd:F^m∣P):m≤n:=by
 by_contra! hn
 obtain⟨U,hU,hu⟩:=hp
 have ht:=(pow_dvd_pow F (Nat.succ_le_of_lt hn)).trans hd
 rw[hU,pow_succ] at ht
 exact hu ((mul_dvd_mul_iff_left (pow_ne_zero n hF.ne_zero)).mp ht)
theorem zero(hp:¬ F∣P):Exact F 0 P:=⟨_,by rw[pow_zero,one_mul],hp⟩
theorem mul(hp:Exact F n P)(hq:Exact F m Q)(hF:Prime F):
  Exact F (n+m) (P*Q):=by
 obtain⟨U,rfl,hu⟩:=hp
 obtain⟨V,rfl,hv⟩:=hq
 exact⟨U*V,by rw[pow_add,mul_mul_mul_comm],fun h=>(hF.dvd_or_dvd h).elim hu hv⟩
theorem pow(hp:Exact F n P)(hF:Prime F)(m:ℕ):Exact F (n*m) (P^m):=by
 obtain⟨U,rfl,hu⟩:=hp
 exact⟨U^m,by rw[mul_pow,pow_mul],fun h=>hu (hF.dvd_of_dvd_pow h)⟩
theorem compare(hp:Exact F n P)(hq:Exact F m Q)(hF:Prime F)(hu:U≠0)
  (he:P*U=Q*V):m≤n+U.totalDegree:=by
 obtain⟨a,ha⟩:=get hF hu
 have hv:F^m∣P*U:=by rw[he];exact dvd_mul_of_dvd_left hq.lower _
 exact((hp.mul ha hF).upper hF hv).trans
  (Nat.add_le_add_left (prime_dvd_deg hF hu ha.lower) n)
end Exact
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)(r:Fractional φ G z P Q W)
theorem low_mul(hP:active P 2)(hQ:active Q 2):active (P*Q) 2:=mult_active hP hQ
theorem low_pow(hP:active P 2)(n:ℕ):active (P^n) 2:=
 kept_iff.mp ((kept_iff.mpr hP).pow n)
include h s r
theorem Fractional.price[CharP E 2130706433][CharP Φ 2130706433]
  (hn:h.flip z≠z)(hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)
  (hF:Prime F)(hΔ:Exact F 1 Δ)(hq:Exact F i Q)(hw:Exact F j W):
  2*i+1≤2*j+12*b*t∧2*j≤2*i+1+12*b*t:=by
 obtain⟨c,hc⟩:=hr
 have hh (n:ℕ):
   (2*i+1)*n≤(2*j)*n+(6*b*(2*n*t+c)+2*b) ∧
   (2*j)*n≤(2*i+1)*n+(6*b*(2*n*t+c)+2*b):=by
  obtain⟨d,hd,hd'⟩:=hc (2*n)
  obtain⟨U,V,hU,hV,hv,hu⟩:=h.pair_height s (z:=z) (m:=n) (n:=2*n*t+c)
   (fun i hi=>hd' i (hi.trans (Nat.le_mul_of_pos_right _ hm))) hd
  have hv':V≠0:=fun e=>hv (by rw[e,map_zero])
  have hu':U≠0:=fun e=>mul_ne_zero hv
   (pow_ne_zero n (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hn)))) (hu.symm.trans (by rw[e,map_zero]))
  have hs:active (2:Script) 2:=kept_iff.mp (by
   simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E))
  have he:(W^2)^n*U=((2*Q)^2*Δ)^n*V:=by
   apply low_injective h.ker h.sep
    (low_mul (low_pow (low_pow r.last _) _) hU.1)
    (low_mul (low_pow (low_mul (low_pow (low_mul hs r.second) _) h.disc) _) hV.1)
   rw[map_mul,map_mul,map_pow φ (W^2),map_pow φ ((2*Q)^2*Δ),hu,←r.square h,mul_pow]
   ring
  have he₁:=(hw.pow hF 2).pow hF n
  have he₂:=((((Exact.zero (prime_two hF)).mul hq hF).pow hF 2).mul hΔ hF).pow hF n
  rw[zero_add,mul_comm i 2] at he₂
  rw[mul_comm j 2] at he₁
  exact⟨(he₁.compare he₂ hF hu' he).trans (Nat.add_le_add_left hU.2 _),
   (he₂.compare he₁ hF hv' he.symm).trans (Nat.add_le_add_left hV.2 _)⟩
 constructor
 · refine natural_coeff (c:=6*b*c+2*b) fun n=> ?_
   convert (hh n).1 using 1<;>ring
 refine natural_coeff (c:=6*b*c+2*b) fun n=> ?_
 convert (hh n).2 using 1<;>ring
end Flux18
end Aster71.Plane
end
end
section
/-! The derivative of the trace cannot create a pole along a vertical divisor. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B D₀₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
theorem keeps(hf:dx F=0)(hP:F^n∣P):F^n∣dx P:=by
 obtain⟨U,rfl⟩:=hP
 rw[pderiv_mul,Derivation.leibniz_pow,hf,smul_zero,smul_zero,zero_mul,zero_add]
 exact dvd_mul_right ..
def cross(P W:Script):Script:=dx P*W-P*dx W
theorem cross_drop[CharP E 2130706433](hF:Prime F)(hf:dx F=0)
  (hQ:F^i∣Q)(hW:F^j∣W)(hΔ:F∣Δ)(hn:W≠0)
  (hL:dx L=0)(hM:dx M=0)(hN:dx N=0)(hl:L≠0∨M≠0)
  (h:L*(P^2-Δ*Q^2)+2*M*P*W=N*W^2):
  F^(i+j)∣cross P W:=by
 let Y₀:=L*P+M*W
 let D₀:=(dx (Δ*Q^2))*W-2*(Δ*Q^2)*dx W
 have h₀:=congrArg dx h
 have htwo:dx (2:Script)=0:=by
  rw[show(2:Script)=1+1 by norm_num,map_add,Derivation.map_one_eq_zero,add_zero]
 simp only[map_add,map_sub,pderiv_mul,htwo,hL,hM,hN,zero_mul,mul_zero,zero_add,add_zero] at h₀
 have hP:dx (P^2)=2*P*dx P:=by rw[sq,pderiv_mul];ring
 have hW':dx (W^2)=2*W*dx W:=by rw[sq,pderiv_mul];ring
 rw[hP,hW'] at h₀
 have he:2*Y₀*cross P W=L*D₀:=by
  unfold Y₀ cross D₀
  rw[pderiv_mul]
  linear_combination W*h₀-2*dx W*h
 have hu:L*cross P W=dx Y₀*W-Y₀*dx W:=by
  unfold cross Y₀
  rw[map_add,pderiv_mul,pderiv_mul,hL,hM]
  ring
 by_cases hv:cross P W=0
 · rw[hv];exact dvd_zero _
 have hy:Y₀≠0:=by
  intro hY
  rw[hY,map_zero,zero_mul,zero_mul,sub_zero] at hu
  have hL':=(mul_eq_zero.mp hu).resolve_right hv
  unfold Y₀ at hY
  rw[hL',zero_mul,zero_add] at hY
  exact hl.elim (fun h=>h hL') (fun h=>mul_ne_zero h hn hY)
 obtain⟨r,hr⟩:=Exact.get hF hy
 obtain⟨t,ht⟩:=Exact.get hF hv
 have hQ':F^(1+i*2)∣Δ*Q^2:=by
  rw[pow_add,pow_one,pow_mul]
  exact mul_dvd_mul hΔ (pow_dvd_pow_of_dvd hQ 2)
 have hC:F^(1+i*2+j)∣D₀:=by
  rw[pow_add _ _ j]
  exact dvd_sub (mul_dvd_mul (keeps hf hQ') hW)
   (mul_dvd_mul (dvd_mul_of_dvd_right hQ' _) (keeps hf hW))
 have hd:F^(r+j)∣ L*cross P W:=by
  rw[hu,pow_add]
  exact dvd_sub (mul_dvd_mul (keeps hf hr.lower) hW)
   (mul_dvd_mul hr.lower (keeps hf hW))
 have hd':F^((1+i*2+j)+(r+j))∣2*Y₀*(cross P W)^2:=by
  rw[pow_add _ _ (r+j),show(2:Script)*Y₀*(cross P W)^2=D₀*(L*cross P W) by
   linear_combination cross P W*he]
  exact mul_dvd_mul hC hd
 have ht':=(((Exact.zero (prime_two hF)).mul hr hF).mul (ht.pow hF 2) hF).upper hF hd'
 exact(pow_dvd_pow F (show i+j≤t by omega)).trans ht.lower
end Flux18
end Aster71.Plane
end
end
section
/-! The odd component of the stationary equation. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B D₀₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
theorem Frame.chain(h:Frame φ H G A B Δ)(hf:Flow φ d₀ δ)(hp:active P 2):
  φ A*δ (φ P)=φ (transportD d₀ A B P)+φ G*φ (dx P):=by
 rewrite [hf.short_chain hp,transportD_apply,map_sub,map_mul,map_mul,h.form,map_add,map_mul]
 ring
theorem Frame.rise(h:Frame φ H G A B Δ)(hf:Flow φ d₀ δ):
  2*φ Δ*(φ A*δ (φ G))=φ G*(φ (transportD d₀ A B Δ)+φ G*φ (dx Δ)):=by
 have hu:=congrArg δ h.sq
 rw[pow_two,δ.leibniz,smul_eq_mul] at hu
 rw[←h.chain hf h.disc]
 linear_combination φ G*φ A*hu-2*φ A*δ (φ G)*h.sq
theorem low_zero:active (0:Script) 2:=kept_iff.mp WeightCap.zero
theorem low_add(hP:active P 2)(hQ:active Q 2):active (P+Q) 2:=
 kept_iff.mp ((kept_iff.mpr hP).add (kept_iff.mpr hQ))
theorem low_sub(hP:active P 2)(hQ:active Q 2):active (P-Q) 2:=
 kept_iff.mp ((kept_iff.mpr hP).sub (kept_iff.mpr hQ))
theorem low_two:active (2:Script) 2:=
 kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E))
theorem Frame.low_transport(h:Frame φ H G A B Δ)(d:Derivation ℤ E E)(hp:active P 2):
  active (transportD d A B P) 2:=
 low_sub (low_mul (h.coeff.weaken (by decide)) hp.shifted) (low_mul h.mid (active_pd hp))
private theorem odd_formula{a b d e f g l p q t u v x s:Φ}
  (h:s^2=d)(hv:2*d*v=s*(e+s*f))
  (he:t*(a+s*b+(g+s*l)*s+q*v)-(p+q*s)*(u+s*x)=0):
  (2*d*(b*t-p*x+(t*g-q*u))+t*q*e)*s+
   (2*d*(t*a-p*u+d*(t*l-q*x))+t*q*d*f)=0:=by
 linear_combination 2*d*he-t*q*hv-(2*d*(t*l-q*x)+t*q*f)*h
theorem Fractional.odd(h:Frame φ H G A B Δ)(r:Fractional φ G z P Q W)
  (hf:Flow φ d₀ δ)(hz:δ z=0):
  2*Δ*(cross P W+(W*transportD d₀ A B Q-Q*transportD d₀ A B W)) +
   W*Q*transportD d₀ A B Δ=0:=by
 let U₀:=transportD d₀ A B
 have h₀:φ W*(φ (U₀ P)+φ G*φ (dx P)+(φ (U₀ Q)+φ G*φ (dx Q))*φ G+
   φ Q*(φ A*δ (φ G)))-(φ P+φ Q*φ G)*(φ (U₀ W)+φ G*φ (dx W))=0:=by
  unfold U₀
  rw[←h.chain hf r.first,←h.chain hf r.second,←h.chain hf r.last,←r.eval]
  have hu:=congrArg δ r.eval
  rw[δ.leibniz,hz,smul_zero,add_zero,map_add,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hu
  linear_combination -φ W*φ A*hu
 have he:=odd_formula h.sq (h.rise hf) h₀
 let V₀:=2*Δ*(cross P W+(W*U₀ Q-Q*U₀ W))+W*Q*U₀ Δ
 let V₁:=2*Δ*(W*U₀ P-P*U₀ W+Δ*(W*dx Q-Q*dx W))+W*Q*Δ*dx Δ
 have hV₀:active V₀ 2:=low_add
  (low_mul (low_mul low_two h.disc) (low_add (low_sub (low_mul (active_pd r.first) r.last)
   (low_mul r.first (active_pd r.last))) (low_sub
    (low_mul r.last (h.low_transport d₀ r.second))
    (low_mul r.second (h.low_transport d₀ r.last)))))
  (low_mul (low_mul r.last r.second) (h.low_transport d₀ h.disc))
 have hV₁:active V₁ 2:=low_add
  (low_mul (low_mul low_two h.disc) (low_add (low_sub
   (low_mul r.last (h.low_transport d₀ r.first)) (low_mul r.first (h.low_transport d₀ r.last)))
   (low_mul h.disc (low_sub (low_mul r.last (active_pd r.second))
    (low_mul r.second (active_pd r.last))))))
  (low_mul (low_mul (low_mul r.last r.second) h.disc) (active_pd h.disc))
 have he₁:φ V₀*φ G+φ V₁=0:=by
  simp only[V₀,V₁,cross,map_mul,map_ofNat,map_add,map_sub]
  exact he
 have hg:=disjoint_pair h.ker h.top h.linear (floor_active φ hV₀) (floor_active φ hV₁) he₁
 exact low_injective h.ker h.sep hV₀ low_zero (by rw[hg.1,map_zero])
end Flux18
end Aster71.Plane
end
end
section
/-! Vertical prime divisors in the discriminant. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem principal_part(D:Derivation ℤ (Script) (Script))(F U:Script)(i:ℕ):
  F*D (F^i*U)=F^i*((i:Script)*U*D F+F*D U):=by
 cases i with
 | zero=>simp
 | succ i=>
  rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
   Nat.succ_sub_one,pow_succ]
  ring
theorem prime_cast[CharP E 2130706433](hF:Prime F)(hi:i≠j)
  (h₁:i<j+2130706433)(h₂:j< i+2130706433):¬ F∣(i:Script)-j:=by
 have he:(i:E)-(j:E)≠0:=by
  rcases lt_or_gt_of_ne hi with hm|hm
  · have hp:((j-i:ℕ):E)≠0:=(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
     (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw[Nat.cast_sub hm.le] at hp
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hp))
  rw[←Nat.cast_sub hm.le]
  exact(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
 simpa only[map_sub,map_natCast] using prime_C hF he
theorem odd_dvd[CharP E 2130706433](D:Derivation ℤ (Script) (Script))
  (hF:Prime F)(hΔ:Exact F 1 Δ)(hq:Exact F i Q)(hw:Exact F j W)
  (hJ:F^(i+j)∣J)(hp:2*i+1<2*j+2130706433)(hp':2*j<2*i+1+2130706433)
  (he:2*Δ*(J+(W*D Q-Q*D W))+W*Q*D Δ=0):F∣D Δ:=by
 obtain⟨T,hT,ht⟩:=hΔ
 rw[pow_one] at hT
 obtain⟨U,hU,hu⟩:=hq
 obtain⟨V,hV,hv⟩:=hw
 obtain⟨J₀,hJ₀⟩:=hJ
 subst Q W Δ J
 have ha:2*T*(F*(F^(i+j)*J₀)+((F^j*V)*(F*D (F^i*U))-
   (F^i*U)*(F*D (F^j*V))))+(F^j*V)*(F^i*U)*(F*D T+T*D F)=0:=by
  rw[D.leibniz F T,smul_eq_mul,smul_eq_mul] at he
  linear_combination he
 rw[principal_part D F U i,principal_part D F V j] at ha
 have hb:V*U*T*((↑(2*i+1):Script)-↑(2*j))*D F =
   F*(-(2*T*(J₀+(V*D U-U*D V))+V*U*D T)):=by
  apply mul_left_cancel₀ (pow_ne_zero (i+j) hF.ne_zero)
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_add] at ha ⊢
  linear_combination ha
 have hc:F∣D F:=(hF.dvd_or_dvd (show F∣V*U*T*((↑(2*i+1):Script)-↑(2*j))*D F
  from ⟨_,hb⟩)).resolve_left (by
   rw[hF.dvd_mul,hF.dvd_mul,hF.dvd_mul]
   exact not_or_intro (not_or_intro (not_or_intro hv hu) ht)
    (prime_cast hF (by omega) hp hp'))
 rw[D.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right hc _)
theorem no_vertical[CharP E 2130706433][CharP Φ 2130706433]
  (h:Frame φ H G A B Δ)(s:Size A B Δ b)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hs:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(hp:12*b*t<2130706433)
  (hF:Prime F)(hfv:pd 2 F=0)(hΔ:Exact F 1 Δ):
  F∣transportD d₀ A B Δ:=by
 have hgen:=hf.generated h.frac hz hs
 have hn:=h.flip_ne hgen
 obtain⟨P,Q,W,r⟩:=h.exists_fractional hn
 obtain⟨i,hi⟩:=Exact.get hF r.notzero.1
 obtain⟨j,hj⟩:=Exact.get hF r.notzero.2
 obtain⟨hh,h₀⟩:=r.price h s hn hr hm hF hΔ hi hj
 obtain⟨L,M,N,hL,hM,hN,hl,he⟩:=r.relation h ht hn hgen
 have ht₀:=hΔ.lower
 rw[pow_one] at ht₀
 have hx:=cross_drop hF hfv hi.lower hj.lower ht₀ r.notzero.2
  (hL.silent (by decide:(1:Coord)<2)) (hM.silent (by decide:(1:Coord)<2))
  (hN.silent (by decide:(1:Coord)<2)) hl he
 exact odd_dvd _ hF hΔ hi hj hx (by omega) (by omega) (r.odd h hf hz)
end Flux18
end Aster71.Plane
end
end
section
/-! A common part of the two logarithmic derivative numerators. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
/-- Remove the largest common factor of all three polynomials. -/
theorem peel_three(Δ U V:Script):
  ∃W R P Q:Script,Δ=W*R∧U=P*R∧V=Q*R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 obtain⟨J,W,P,hW,hP,hp⟩:=peel Δ U
 obtain⟨R,L,Q,hL,hQ,hq⟩:=peel J V
 refine⟨W*L,R,P*L,Q,by rw[hW,hL];ring,by rw[hP,hL];ring,by rw[hQ];ring,?_⟩
 intro F hF hW' hP' hQ'
 have hn:¬F∣L:=fun h=>hF.not_isUnit (hq h hQ')
 exact hF.not_isUnit (hp ((hF.dvd_or_dvd hW').resolve_right hn)
  ((hF.dvd_or_dvd hP').resolve_right hn))
theorem derivative_order(D:Derivation ℤ (Script) (Script))
  (hd:F^(n+2)∣Δ):F^(n+1)∣D Δ:=by
 obtain⟨P,rfl⟩:=hd
 rw[D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,
  show n+2-1=n+1 by omega]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _)
theorem peel_square(hΔ:Δ≠0)
  (h₁:∀F:Script,Prime F→Exact F 1 Δ→F∣U∧F∣V)
  (h₂:∀(F:Script)(n:ℕ),F^(n+2)∣Δ→F^(n+1)∣U∧F^(n+1)∣V):
  ∃W R P Q:Script,Δ=W*R∧U=P*R∧V=Q*R∧W∣R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 obtain⟨W,R,P,Q,hW,hP,hQ,hg⟩:=peel_three Δ U V
 refine⟨W,R,P,Q,hW,hP,hQ,?_,hg⟩
 have hn:W*R≠0:=hW ▸ hΔ
 apply(UniqueFactorizationMonoid.dvd_iff_multiplicity_le
  (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)).mpr
 intro F hF
 have hm:Exact F (multiplicity F W) W:=
  (FiniteMultiplicity.of_prime_left hF (left_ne_zero_of_mul hn)).exists_eq_pow_mul_and_not_dvd
 have hn':Exact F (multiplicity F R) R:=
  (FiniteMultiplicity.of_prime_left hF (right_ne_zero_of_mul hn)).exists_eq_pow_mul_and_not_dvd
 let i:=multiplicity F W
 let j:=multiplicity F R
 change Exact F i W at hm
 change Exact F j R at hn'
 change i≤j
 by_contra! he
 have hd:Exact F (i+j) Δ:=hW.symm ▸ hm.mul hn' hF
 have hv:F^(j+1)∣U∧F^(j+1)∣V:=by
  by_cases hi:2≤ i
  · exact h₂ F j ((pow_dvd_pow _ (show j+2≤ i+j by omega)).trans hd.lower)
  rw[show j+1=1 by omega,pow_one]
  exact h₁ F hF (by rwa[show i+j=1 by omega] at hd)
 have hm₀:F∣W:=by
  have:=(pow_dvd_pow F (show 1≤ i by omega)).trans hm.lower
  rwa[pow_one] at this
 obtain⟨R₀,hR,hr⟩:=hn'
 have car (S:Script) (hs:F^(j+1)∣S*R):F∣S:=by
  rw[pow_succ,hR,mul_left_comm S] at hs
  exact(hF.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero j hF.ne_zero)).mp hs)).resolve_right hr
 exact hg F hF hm₀ (car P (hP ▸ hv.1)) (car Q (hQ ▸ hv.2))
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)
include h s
theorem Frame.peel_acceleration[CharP E 2130706433][CharP Φ 2130706433]
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hs:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(hp:12*b*t<2130706433)
  (he:Δ=B^2-A*C₀):
  ∃W R P Q:Script,Δ=W*R ∧
   A*pathD d₀ Δ-B*pd 2 Δ=P*R∧pathD d₀ Δ*B-pd 2 Δ*C₀=Q*R∧W∣R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 have hn:Δ≠0:=fun he=>pow_ne_zero 2 h.nz (h.sq.trans (by rw[he,map_zero]))
 obtain⟨T,hT,htn,hd⟩:=hf.clear_transport7 h.ker h.frac h.sep hz ht hs
  h.coeff h.mid h.disc h.nz h.sq h.form
 apply peel_square hn
 · intro F hF hΔ
   have hi:=hΔ.lower
   rw[pow_one] at hi
   have hu:F∣A*pathD d₀ Δ-B*pd 2 Δ:=by
    rcases hF.dvd_or_dvd (hi.trans hd) with h|ht'
    · exact hF.dvd_of_dvd_pow h
    obtain⟨U,hU⟩:=ht'
    have hh:T=F*U:=hU
    have hx:active F 1:=by
     intro i hi'
     have hv:=mem_vars_iff_degreeOf_ne_zero.mp hi'
     apply hT
     rw[mem_vars_iff_degreeOf_ne_zero,hh,degreeOf_mul_eq hF.ne_zero
      (right_ne_zero_of_mul (show F*U≠0 by rwa[←hh]))]
     omega
    exact no_vertical h s hf hz ht hs hr hm hp hF (hx.silent (by decide)) hΔ
   refine⟨hu,?_⟩
   by_cases ha:F∣A
   · have hb:F∣B:=hF.dvd_of_dvd_pow (show F∣B^2 by
      rw[he] at hi
      exact(dvd_sub_left (dvd_mul_of_dvd_left ha C₀)).mp hi)
     have hc:F∣pd 2 Δ:=by
      rw[he,map_sub,pow_two,pderiv_mul,pderiv_mul,h.coeff.silent (by decide:(1:Coord)<2),
       zero_mul,zero_add]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hb _))
       (dvd_mul_of_dvd_left ha _)
     exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hc _)
   have h₀:A*(pathD d₀ Δ*B-pd 2 Δ*C₀) =
     B*(A*pathD d₀ Δ-B*pd 2 Δ)+Δ*pd 2 Δ:=by linear_combination -pd 2 Δ*he
   exact(hF.dvd_or_dvd (show F∣A*(pathD d₀ Δ*B-pd 2 Δ*C₀) from
    h₀.symm ▸ dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left hi _))).resolve_left ha
 intro F n hF
 have h₀:=derivative_order (pathD d₀) hF
 have h₁:=derivative_order ((pd 2).restrictScalars ℤ) hF
 exact⟨dvd_sub (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _),
  dvd_sub (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _)⟩
end Flux18
end Aster71.Plane
end
end
section
/-! Residues along divisors through the lower coordinates. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
local notation "XX" => (MvPolynomial.X 2 : Script)
theorem axis_le(hd:F∣A)(hn:A≠0)(i:Coord):F.degreeOf i≤A.degreeOf i:=by
 obtain⟨P,rfl⟩:=hd
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 omega
theorem first_prime(hA:A.degreeOf 1≠0):∃F:Script,Prime F∧F∣A∧F.degreeOf 1≠0:=by
 induction A using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hA (degreeOf_zero _)).elim
 | h₂ A h=>
  have hn:A.degreeOf 1≤(1:Script).degreeOf 1:=axis_le h.dvd one_ne_zero 1
  exact(hA (by simpa using hn)).elim
 | h₃ A F ha hf ih=>
  by_cases hh:F.degreeOf 1=0
  · rw[degreeOf_mul_eq hf.ne_zero ha,hh,zero_add] at hA
    obtain⟨Q,hq,hd,ht⟩:=ih hA
    exact⟨Q,hq,dvd_mul_of_dvd_right hd _,ht⟩
  exact⟨F,hf,dvd_mul_right ..,hh⟩
section
variable{S:Type} [CommRing S]
def reduce(f:Script →+* S):Script →+* Polynomial S:=
 eval₂Hom ((Polynomial.C.comp f).comp MvPolynomial.C)
  (fun i:Coord=>if i=2 then Polynomial.X else Polynomial.C (f (MvPolynomial.X i)))
theorem reduce_X(f:Script →+* S)(i:Coord):
  reduce f (MvPolynomial.X i) =
   if i=2 then Polynomial.X else Polynomial.C (f (MvPolynomial.X i)):=by
 unfold reduce
 exact eval₂_X ..
theorem restore(f:Script →+* S):
  (Polynomial.evalRingHom (f XX)).comp (reduce f)=f:=by
 refine MvPolynomial.ringHom_ext (fun a=> ?_) (fun i=> ?_)
 · change Polynomial.eval (f XX) (reduce f (MvPolynomial.C a))=_
   rw[reduce,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,Polynomial.eval_C]
 change Polynomial.eval (f XX) (reduce f (MvPolynomial.X i))=_
 rw[reduce_X]
 split
 · subst i
   exact Polynomial.eval_X
 exact Polynomial.eval_C
theorem reduce_free(f:Script →+* S)(hp:P.degreeOf 2=0):
  reduce f P=Polynomial.C (f P):=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun ν hν=> ?_
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod,map_mul,map_prod,map_mul,map_prod]
 congr 1
 · rw[reduce,eval₂Hom_C]
   rfl
 refine Finset.prod_congr rfl fun i hi=> ?_
 have hn:i≠2:=by
  intro h
  subst i
  exact mem_vars_iff_degreeOf_ne_zero.mp ((mem_vars_iff_mem_support _).mpr ⟨_,hν,hi⟩) hp
 rw[map_pow,map_pow,map_pow,reduce_X,if_neg hn]
theorem reduce_linear[CharP E 2130706433][IsDomain S](f:Script →+* S)
  (hp:P.degreeOf 2≤1)(hn:f (dx P)≠0):
  (reduce f P).natDegree=1:=by
 have hd:(dx P).degreeOf 2=0:=by
  have:=degreeOf_pderiv_le_sub_one 2 P
  omega
 have hs:(P-XX*dx P).degreeOf 2=0:=by
  have hl:(P-XX*dx P).degreeOf 2≤1:=by
   refine(degreeOf_sub_le ..).trans (max_le hp ((degreeOf_mul_le ..).trans ?_))
   rw[degreeOf_X_self,hd]
  by_contra h
  apply partial_drop (by omega:(P-XX*dx P).degreeOf 2<2130706433) h
  have hh:dx (dx P)=0:=
   pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hd)
  rw[map_sub,pderiv_mul,pderiv_X_self,hh,mul_zero,one_mul,add_zero,sub_self]
 have he:reduce f P=Polynomial.C (f (P-XX*dx P))+Polynomial.X*Polynomial.C (f (dx P)):=by
  rw[←reduce_free f hs,←reduce_free f hd,map_sub,map_mul,reduce_X,if_pos rfl,sub_add_cancel]
 have hX:(Polynomial.X*Polynomial.C (f (dx P))).natDegree=1:=by
  rw[Polynomial.natDegree_X_mul (Polynomial.C_ne_zero.mpr hn),Polynomial.natDegree_C]
 rw[he,Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw[Polynomial.natDegree_C,hX];decide),hX]
end
theorem odd_residue[CharP E 2130706433](hF:Prime F)
  (hfx:F.degreeOf 2=0)(hf:F∣A)
  (ht:P.degreeOf 2≤1)(ht':¬F∣dx P)
  (he:W^2*P=B^2-A*C₀):F∣W:=by
 let I:Ideal (Script):=Ideal.span {F}
 letI:I.IsPrime:=(Ideal.span_singleton_prime hF.ne_zero).mpr hF
 let f:=Ideal.Quotient.mk I
 have hzero (U:Script):f U=0↔F∣U:=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 have hφ:reduce f F=0:=by rw[reduce_free f hfx,(hzero F).mpr dvd_rfl,map_zero]
 have hA:reduce f A=0:=by
  obtain⟨Q,rfl⟩:=hf
  rw[map_mul,hφ,zero_mul]
 have hp:(reduce f P).natDegree=1:=reduce_linear f ht ((hzero _).not.mpr ht')
 have hv:=congrArg (reduce f) he
 rw[map_mul,map_pow,map_sub,map_pow,map_mul,hA,zero_mul,sub_zero] at hv
 by_contra hw
 have hw':reduce f W≠0:=by
  intro h
  have h₀:=DFunLike.congr_fun (restore f) W
  rw[RingHom.comp_apply,h,map_zero] at h₀
  exact hw ((hzero _).mp h₀.symm)
 have hn:reduce f P≠0:=by intro h;rw[h,Polynomial.natDegree_zero] at hp;omega
 have hy:=congrArg Polynomial.natDegree hv
 rw[Polynomial.natDegree_mul (pow_ne_zero _ hw') hn,Polynomial.natDegree_pow,
  Polynomial.natDegree_pow,hp] at hy
 omega
theorem incompatible(hF:Prime F)(hfx:F.degreeOf 2=0)(hf:F∣A)
  (hW:F∣W)(hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*pathD d₀ Δ-B*dx Δ=U*Q)
  (hv:pathD d₀ Δ*B-dx Δ*C₀=V*Q):
  F∣U∧F∣V:=by
 have hΔ:F∣Δ:=by rw[hd'];exact dvd_mul_of_dvd_left hW _
 have hb:F∣B:=hF.dvd_of_dvd_pow (show F∣B^2 by
  rw[he] at hΔ
  exact(dvd_sub_left (dvd_mul_of_dvd_left hf C₀)).mp hΔ)
 have hq:=right_ne_zero_of_mul (show W*Q≠0 by rwa[←hd'])
 obtain⟨j,hj⟩:=Exact.get hF hq
 have ht:F^(j+1)∣Δ:=by
  rw[hd',pow_succ',mul_comm _ (F^j)]
  rw[mul_comm W]
  exact mul_dvd_mul hj.lower hW
 have hx:F^(j+1)∣dx Δ:=keeps
  (pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hfx)) ht
 have hz:F^j∣pathD d₀ Δ:=by
  cases j with
  | zero=>rw[pow_zero];exact one_dvd _
  | succ j=>exact derivative_order _ ht
 have hu':F^(j+1)∣U*Q:=by
  rw[←hu]
  exact dvd_sub (by rw[pow_succ'];exact mul_dvd_mul hf hz)
   (dvd_mul_of_dvd_right hx _)
 have hv':F^(j+1)∣V*Q:=by
  rw[←hv]
  exact dvd_sub (by rw[pow_succ];exact mul_dvd_mul hz hb)
   (dvd_mul_of_dvd_left hx _)
 obtain⟨Q₀,hQ,hQ₀⟩:=hj
 have h₀ (S:Script) (hs:F^(j+1)∣S*Q):F∣S:=by
  rw[hQ,pow_succ,mul_left_comm S] at hs
  exact(hF.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero j hF.ne_zero)).mp hs)).resolve_right hQ₀
 exact⟨h₀ U hu',h₀ V hv'⟩
theorem residue_bound[CharP E 2130706433]
  (ha:active A 1)(han:A≠0)
  (hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*pathD d₀ Δ-B*dx Δ=U*Q)
  (hv:pathD d₀ Δ*B-dx Δ*C₀=V*Q)
  (hmin:∀F:Script,Prime F→F∣W→F∣U→F∣V→False)
  (hq:W∣Q)(hdeg:W.degreeOf 2<Q.degreeOf 2)
  (hΔ:Δ.weightedTotalDegree Fin.val≤2*u-6)(h₀:7≤u):
  A.weightedTotalDegree Fin.val=0∨W.weightedTotalDegree Fin.val≤u-5:=by
 by_cases hA:A.degreeOf 1=0
 · left
   exact univariate_degree (by
    intro i hi
    have hi':=ha i hi
    by_contra hh
    have h₁:i=1:=by omega
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (h₁.symm ▸ hA))
 right
 by_contra! hw
 obtain⟨F,hF,hf,hfn⟩:=first_prime hA
 have hfx:F.degreeOf 2=0:=by
  have hx:A.degreeOf 2=0:=by
   by_contra h
   have:=ha 2 (mem_vars_iff_degreeOf_ne_zero.mpr h)
   contradiction
  exact Nat.eq_zero_of_le_zero ((axis_le hf han 2).trans hx.le)
 obtain⟨T,hT⟩:=hq
 have hwq:W*Q≠0:=hd' ▸ hd
 have hW:=left_ne_zero_of_mul hwq
 have hQ:=right_ne_zero_of_mul hwq
 have ht:T≠0:=right_ne_zero_of_mul (show W*T≠0 by rwa[←hT])
 rw[hd',weightedTotalDegree_mul _ _ _ hW hQ,hT,weightedTotalDegree_mul _ _ _ hW ht] at hΔ
 rw[hT,degreeOf_mul_eq hW ht] at hdeg
 have hc:T.weightedTotalDegree Fin.val≤2:=by omega
 have hx:T.degreeOf 2=1:=by have:=val_bound T;omega
 have hdx:dx T≠0:=partial_drop (by omega) (by omega)
 have hs:¬F∣dx T:=by
  intro hf'
  have hh:(dx T).weightedTotalDegree Fin.val≤0:=
   Finset.sup_le_iff.mpr ((show WeightCap Fin.val 2 T from Finset.sup_le_iff.mp hc).pd 2)
  have h₁:=val_axis (dx T) 1
  change 1*_≤_ at h₁
  have:=axis_le hf' hdx 1
  omega
 have hy:W^2*T=B^2-A*C₀:=by rw[pow_two,mul_assoc,←hT,←hd',he]
 have hm:=odd_residue hF hfx hf hx.le hs hy
 obtain⟨h₁,h₂⟩:=incompatible hF hfx hf hm hd hd' he hu hv
 exact hmin F hF hm h₁ h₂
end Flux18
end Aster71.Plane
end
end
section
/-! Refining the weighted degree by the X₂-degree resolves ties in a square. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def bias(i:Coord):ℕ:=16*i.val+if i=2 then 1 else 0
theorem bias_eq(ν:Coord →₀ ℕ):
  Finsupp.weight bias ν=16*Finsupp.weight Fin.val ν+ν 2:=by
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,bias,smul_eq_mul]
 omega
theorem bias_low(P:Script):
  16*P.weightedTotalDegree Fin.val≤P.weightedTotalDegree bias:=by
 by_cases h:P=0
 · simp[h,weightedTotalDegree]
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr h)
  (Finsupp.weight Fin.val)
 rw[weightedTotalDegree,he]
 have:=highest bias P ν hν
 rw[bias_eq] at this
 omega
theorem bias_high(P:Script):
  P.weightedTotalDegree bias≤16*P.weightedTotalDegree Fin.val+P.degreeOf 2:=by
 refine cap_equiv.mpr fun ν hν=> ?_
 rw[bias_eq]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ (highest Fin.val P ν hν))
  (le_degreeOf_of_mem_support _ hν)
theorem bias_linear(hx:P.degreeOf 2=1)(hp:P.weightedTotalDegree Fin.val≤2):
  P.weightedTotalDegree bias=33:=by
 have hu:=bias_high P
 have hn:P≠0:=fun h=>by rw[h,degreeOf_zero] at hx;omega
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun μ=>μ 2)
 rw[degreeOf_eq_sup,he] at hx hu
 have hm:=highest bias P ν hν
 rw[bias_eq] at hm
 have hs:Finsupp.weight Fin.val ν=ν 1+2*ν 2+3*ν 3:=by
  rw[Finsupp.weight_eq_sum]
  simp[Fin.sum_univ_succ,smul_eq_mul]
  omega
 omega
theorem bias_strict(hn:Q.weightedTotalDegree bias<P.weightedTotalDegree bias):
  P.weightedTotalDegree bias=(P+Q).weightedTotalDegree bias:=by
 have hu:(P+Q-Q).weightedTotalDegree bias≤ max ((P+Q).weightedTotalDegree bias)
   (Q.weightedTotalDegree bias):=
  cap_equiv.mpr ((cap_equiv.mp (le_max_left _ _)).sub (cap_equiv.mp (le_max_right _ _)))
 rw[add_sub_cancel_right] at hu
 exact le_antisymm ((le_max_iff.mp hu).resolve_right hn.not_ge)
  (cap_equiv.mpr ((cap_equiv.mp le_rfl).add (cap_equiv.mp hn.le)))
theorem square_bias(hA:A.weightedTotalDegree Fin.val=0)(hc:WeightCap Fin.val u C₀)
  (hB:W^2*P=B^2-A*C₀)(hn:W≠0)(h₀:7≤u)(hx:P.degreeOf 2=1)
  (hP:P.weightedTotalDegree Fin.val≤2):
  W.weightedTotalDegree Fin.val≤u-5:=by
 by_contra! hw
 have hp:P≠0:=fun h=>by rw[h,degreeOf_zero] at hx;omega
 have hh:(W^2*P).weightedTotalDegree bias=2*W.weightedTotalDegree bias+33:=by
  rw[weightedTotalDegree_mul _ _ _ (pow_ne_zero 2 hn) hp,pow_two,
   weightedTotalDegree_mul _ _ _ hn hn,bias_linear hx hP,two_mul]
 have hz:(A*C₀).weightedTotalDegree bias<(W^2*P).weightedTotalDegree bias:=by
  have ha:A.weightedTotalDegree bias≤0:=by
   have:=bias_high A
   have:=val_bound A
   omega
  have hc':=bias_high C₀
  have h₁:=val_bound C₀
  have h₂:C₀.weightedTotalDegree Fin.val≤u:=cap_equiv.mpr hc
  have ht:=bias_low W
  apply lt_of_le_of_lt (show(A*C₀).weightedTotalDegree bias≤0+C₀.weightedTotalDegree bias from
   cap_equiv.mpr ((cap_equiv.mp ha).mul (cap_equiv.mp le_rfl)))
  omega
 have he:=bias_strict hz
 rw[show W^2*P+A*C₀=B^2 by rw[hB,sub_add_cancel],hh] at he
 by_cases hb:B=0
 · simp[hb,weightedTotalDegree] at he
 rw[pow_two B,weightedTotalDegree_mul bias B B hb hb] at he
 omega
theorem improved_cost[CharP E 2130706433]
  (ha:active A 1)(han:A≠0)(hc:WeightCap Fin.val u C₀)
  (hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*pathD d₀ Δ-B*pd 2 Δ=U*Q)
  (hv:pathD d₀ Δ*B-pd 2 Δ*C₀=V*Q)
  (hmin:∀F:Script,Prime F→F∣W→F∣U→F∣V→False)
  (hq:W∣Q)(hdeg:W.degreeOf 2<Q.degreeOf 2)
  (hΔ:Δ.weightedTotalDegree Fin.val≤2*u-6)(h₀:7≤u):
  W.weightedTotalDegree Fin.val≤u-5:=by
 rcases residue_bound ha han hd hd' he hu hv hmin hq hdeg hΔ h₀ with hA|hA
 · by_contra! hw
   obtain⟨T,hT⟩:=hq
   have hwq:W*Q≠0:=hd' ▸ hd
   have hW:=left_ne_zero_of_mul hwq
   have hQ:=right_ne_zero_of_mul hwq
   have ht:T≠0:=right_ne_zero_of_mul (show W*T≠0 by rwa[←hT])
   rw[hd',weightedTotalDegree_mul _ _ _ hW hQ,hT,weightedTotalDegree_mul _ _ _ hW ht] at hΔ
   rw[hT,degreeOf_mul_eq hW ht] at hdeg
   have h₁:T.weightedTotalDegree Fin.val≤2:=by omega
   have hx:T.degreeOf 2=1:=by have:=val_bound T;omega
   have hy:W^2*T=B^2-A*C₀:=by rw[pow_two,mul_assoc,←hT,←hd',he]
   exact hw.not_ge (square_bias hA hc hy hW h₀ hx h₁)
 exact hA
end Flux18
end Aster71.Plane
end
end
section
/-! Improved speed of a quadratic chart with a small stationary generator. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{v:ℕ}
def discr(H:Script):=middle H^2-pd 3 (pd 3 H)*rootPart H
theorem how_active[CharP E 2130706433]
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤39):
  active (middle H) 2∧active (rootPart H) 2:=by
 obtain⟨h₄,h₅,h₆⟩:=quad_ranges (WeightCap.of_total hb) (by decide)
 have hb':active (middle H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
  rw[middle,map_sub,pderiv_mul,ha.silent (show(1:Coord)<3 by decide)]
  simp
 refine⟨hb',derivative_axis (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
 simp only[rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(1:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem disc_bound{w:Coord→ℕ}(hw:WeightCap w b H)(hh:2*w 3≤b):
  WeightCap w (2*b-2*w 3) (discr H):=by
 obtain⟨ha,hb,hc⟩:=quad_ranges hw hh
 exact((hb.pow 2).mono (by omega)).sub ((ha.mul hc).mono (by omega))
theorem package[CharP E 2130706433](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:2≤b)(hu:b≤39):
  Frame φ H (pd 3 H) (pd 3 (pd 3 H)) (middle H) (discr H) ∧
  Size (pd 3 (pd 3 H)) (middle H) (discr H) b ∧
  discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H):=by
 have he:discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H):=by unfold discr rootPart middle;ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ (pd 3 H)^2=φ (discr H):=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:(pd 3 H).degreeOf 3=1:=by
  have:=degree_if_partial ha₀
  have:=degreeOf_pderiv_le_sub_one 3 H
  omega
 obtain⟨hB,hC⟩:=how_active ha (hb.trans hu)
 have hAn:=low_ne hp hH (ha.weaken (by decide:(1:Coord)≤2)) ha₀
 have hΔ:=low_sub (low_pow hB 2) (low_mul (ha.weaken (by decide)) hC)
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hd₁:(pd 3 (pd 3 H)).totalDegree≤b-2:=total_of_cap ha₁
 have hd₂:(middle H).totalDegree≤b-1:=total_of_cap hb₁
 have hd₃:(discr H).totalDegree≤2*b-2:=total_of_cap (disc_bound (WeightCap.of_total hb) hl)
 exact⟨⟨hp,hφ,hH,hd,hg,hH,ha,hAn,hB,hΔ,he',by unfold middle;ring⟩,
  ⟨by omega,by omega,by omega⟩,he⟩
theorem cost_gap(hΔ:Δ=W*Q)(hn:Δ≠0)(hd:W∣Q)
  (hg:W.degreeOf 2<Q.degreeOf 2)
  (h₀:Δ.totalDegree≤2*b-2)
  (h₁:Δ.weightedTotalDegree Fin.val≤2*u-6)
  (hs:6≤u)(he:v=1∨v=2∧Δ.degreeOf 2%2=0):
  W.totalDegree≤b-2∧W.weightedTotalDegree Fin.val≤u-3-v:=by
 obtain⟨P,hP⟩:=hd
 rw[hΔ] at hn h₀ h₁ he
 have hW:=left_ne_zero_of_mul hn
 have hQ:=right_ne_zero_of_mul hn
 rw[hP] at hQ
 have hR:=right_ne_zero_of_mul hQ
 have hQ':=right_ne_zero_of_mul hn
 rw[degreeOf_mul_eq hW hQ',hP,degreeOf_mul_eq hW hR] at he
 rw[hP,degreeOf_mul_eq hW hR] at hg
 rw[totalDegree_mul_of_isDomain hW hQ',hP,totalDegree_mul_of_isDomain hW hR] at h₀
 rw[weightedTotalDegree_mul _ _ _ hW hQ',hP,weightedTotalDegree_mul _ _ _ hW hR] at h₁
 have:=degreeOf_le_totalDegree P 2
 have:=val_bound P
 omega
theorem quick[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)(ha₀:pd 3 (pd 3 H)≠0)
  (ha:active (pd 3 (pd 3 H)) 1)(hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:6≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433)
  (he:v=1∨v=2∧((discr H).degreeOf 2%2=0∨7≤u)):
  ∃R V,Quick d₀ H R V (2*b-4) (2*u-8-v):=by
 obtain⟨h,s,heq⟩:=package hp hφ hH hd ha₀ ha hb (by omega) hh
 obtain⟨W,Q,U,V,hW,hu,hv,hwq,hsharp⟩:=h.peel_acceleration s hf hz ht hx hr hm ht₀ (C₀:=rootPart H) rfl
 let A₀:=pd 3 (pd 3 H)
 let B₀:=middle H
 let Δ₀:=discr H
 have hn:discr H≠0:=fun e=>pow_ne_zero 2 hH (h.sq.trans (by rw[e,map_zero]))
 have hn':W*Q≠0:=hW ▸ hn
 have hl':active (W*Q) 2:=hW ▸ h.disc
 have hdeg:=hf.half hp hφ hH hz ht hx hH hl' (W:=1)
  (kept_iff.mp WeightCap.one) one_ne_zero (h.sq.trans (congrArg φ hW))
  (quadratic_out hp hd h.linear) (by rwa[mul_one])
 have hdeg':1≤Δ₀.degreeOf 2:=by
  unfold Δ₀
  rw[hW,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
  omega
 have h₀:Δ₀.totalDegree≤2*b-2:=
  total_of_cap (disc_bound (WeightCap.of_total hb) (by change 2*1≤b;omega))
 have h₁:Δ₀.weightedTotalDegree Fin.val≤2*u-6:=
  Finset.sup_le_iff.mpr (disc_bound hw hs)
 have hvv:v≤2:=by omega
 obtain⟨hWb,hWu⟩:W.totalDegree≤b-2∧W.weightedTotalDegree Fin.val≤u-3-v:=by
  rcases he with he|⟨he,he' | he'⟩
  · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inl he)
  · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inr ⟨he,he'⟩)
  have hwb:=(cost_gap hW hn hwq hdeg h₀ h₁ hs (v:=1) (Or.inl rfl)).1
  have hwu:=improved_cost h.coeff ha₀ (quad_ranges hw hs).2.2 hn hW rfl hu hv hsharp hwq hdeg h₁ he'
  exact⟨hwb,by omega⟩
 let L:=2*A₀*(W*1)
 let N:=numerator d₀ A₀ B₀ 1 W U V
 have hL:active L 2:=low_mul
  (low_mul low_two (h.coeff.weaken (by decide))) (by rw[mul_one];exact(low_factor hl' hn').1)
 have he':Δ₀=W*(1*Q):=by rw[one_mul];exact hW
 have hu':U*(1*Q)=A₀*pathD d₀ Δ₀-B₀*pd 2 Δ₀:=by rw[one_mul];exact hu.symm
 have hv':Q*V=pathD d₀ Δ₀*B₀-pd 2 Δ₀*rootPart H:=by rw[mul_comm];exact hv.symm
 have hm':φ N=φ L*δ (φ TT):=
  hf.velocity7 h.coeff h.coeffnz h.mid h.disc h.sq h.form h.nz rfl he' hu' hv'
 refine⟨L,N,hL,?_,?_,rapid_nonzero he' heq,rapid_contact hp hH hf hm'⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
   have ha':WeightCap (fun _=>1) (b-2) (W*1):=by rw[mul_one];exact WeightCap.of_total hWb
   exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha'
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change b-2+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg'.trans (degreeOf_le_totalDegree Δ₀ 2)) (after_one 3)
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges hw hs
 have ha':WeightCap Fin.val (u-3-v) (W*1):=by rw[mul_one];exact Finset.sup_le_iff.mp hWu
 exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha' hs (by decide:(2:Coord).val+1=(3:Coord).val)
  (by change u-3-v+(u-6)+1≤_;omega) (Nat.zero_le _)
  (by have:=val_bound Δ₀;change 2≤_;omega) (after_index 3)
end Flux18
end Aster71.Plane
end
end
section
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem second_ne_zero[CharP E 2130706433](hd:H.degreeOf 3=2):pd 3 (pd 3 H)≠0:=by
 intro h
 have hb:H.degreeOf 3≤1:=by
  rw[degreeOf_le_iff]
  intro m hm
  by_contra! he
  have hu:=le_degreeOf_of_mem_support 3 hm
  have h₁:Finsupp.single 3 1≤ m:=
   Finsupp.single_le_iff.mpr (by omega)
  obtain⟨ν,rfl⟩:=exists_add_of_le h₁
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu he
  have h₂:Finsupp.single 3 1≤ν:=
   Finsupp.single_le_iff.mpr (by omega)
  obtain⟨ν,rfl⟩:=exists_add_of_le h₂
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu he
  have hz:ν 3=0:=by omega
  have hv:=congrArg (fun F:Script=>F.coeff ν) h
  change (pd 3 (pd 3 H)).coeff ν=_ at hv
  rw[coeff_pderiv,coeff_pderiv] at hv
  have hv':(2:E)≠0:=by
   rw[show(2:E)=(↑(2:ℕ)) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433]
   decide
  have hv₀:H.coeff (ν+Finsupp.single 3 1+Finsupp.single 3 1)≠0:=
   mem_support_iff.mp (by simpa only[add_comm,add_left_comm,add_assoc] using hm)
  exact(mul_ne_zero hv₀ hv') (by simpa[hz,one_add_one_eq_two] using hv)
 omega
theorem speed[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:7≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433):
  ∃R V,Quick d₀ H R V (2*b-4) (2*u-10):=by
 obtain⟨c,_,hc⟩:=Slope18.affine_cost hp (Slope18.affine_integral hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:WeightCap (Slope18.scale (c+3)) ((c+3)*2) H:=cap_equiv.mp hc
  have cap₀:WeightCap (Slope18.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[Slope18.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[Slope18.scale_eq] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=quick hp hφ hH hd (second_ne_zero hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=2) (.inr ⟨rfl,.inr hs⟩)
 rwa[show 2*u-8-2=2*u-10 by omega] at hv
def BoundedDouble(φ:Script →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(b:ℕ):=
 ∀{z:Φ} {m t:ℕ},δ z=0→Transcendental (base φ 2) z→Ribbon φ (fun _=>1) z m t →
  0<m→12*b*t<2130706433 →
  ∃v:Fin 2→Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {z}) v
theorem speed_or_double[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:Follows φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:7≤u):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-10))∨BoundedDouble φ δ b:=by
 by_cases hq:∃R V,Quick d₀ H R V (2*b-4) (2*u-10)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (speed hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
end Flux18
end Aster71.Plane
end
end
section
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{r k l p:ℕ}{h:Polynomial Φ}
def Safe(φ:Script →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(q:ℕ):=
 ∀{a w l n k:ℕ} {h:Polynomial Φ},a≤4000000→ q*n<6*2*(k+1) →
   h≠0→h∈Banner.roof φ l a w (n+1)→Guarded E δ h k
theorem BoundedDouble.guard[CharP Φ 2130706433](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pd 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hb:H.totalDegree≤b)(hh:b≤39)
  (hm:BoundedDouble φ δ b):Safe φ δ (Banner.width H):=by
 intro a w l n k h ha hu hne hr f hf he hk i
 have hv:H.totalDegree<2130706433:=by omega
 have ht:12*b*a<2130706433:=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) ha) (by decide)
 have ht₀:H.totalDegree*a<2130706433:=lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega:H.totalDegree≤12*b)) ht
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hne hf hr i) (copies_pos hf) ht₀ ?_ hz
 by_contra hx
 obtain⟨v,hi⟩:=hm hz hx (ribbon_total hφ hne hf hr i) (copies_pos hf) ht
 have hc:Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hne hf (last_cap hr) i) (trans_block hx hi)
 change 2*copies h f*(2*3)≤_ at hw
 rw[show 2*copies h f*(2*3)=6*2*copies h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (6*2) hk).trans hw)
theorem speed_or_guard[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:Follows φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:7≤u):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-10))∨Safe φ δ (Banner.width H):=
 (speed_or_double hp hφ hn hd hdeg hb hl hh hw hs).imp_right
  (BoundedDouble.guard hp hφ hn hd hb hh)
end Flux18
end Aster71.Plane
end
end
