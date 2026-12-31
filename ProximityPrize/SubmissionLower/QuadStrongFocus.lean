import ProximityPrize.SubmissionLower.QuadClear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadStrong
import ProximityPrize.SubmissionLower.QuadCompress
import ProximityPrize.SubmissionLower.QuadFocusPlus
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Finset Aster71.Plane.QuadTaylor
variable{k:Type} [Field k]

private theorem swap_sums{ι M:Type} [AddCommMonoid M](s:Finset ι)
  (u:ℕ→ℕ→ℕ→ι→M):
  (∑t∈s, ∑a∈range 251, ∑b∈range 2, ∑j∈range 360,u a b j t) =
  ∑a∈range 251, ∑b∈range 2, ∑j∈range 360, ∑t∈s,u a b j t:=by
 rw[sum_comm]
 refine sum_congr rfl fun a _=> ?_
 rw[sum_comm]
 refine sum_congr rfl fun b _=> ?_
 rw[sum_comm]

private def grid(P:Form k)(a b j:ℕ):Polynomial k:=
 ∑t∈P.support,if t 1=a∧t 2=b∧t 3=j then
  Polynomial.C (P.coeff t)*Polynomial.X^t 0 else 0

private theorem grid_sum(P:Form k)
  (hP:degreeOf 1 P≤250∧degreeOf 2 P≤1∧degreeOf 3 P≤359):
  P= ∑a∈range 251, ∑b∈range 2, ∑j∈range 360,
   insertTime (grid P a b j)*(MvPolynomial.X 1)^a *
   (MvPolynomial.X 2)^b*(MvPolynomial.X 3)^j:=by
 classical
 simp only[grid,map_sum,sum_mul]
 rw[←swap_sums]
 conv_lhs=>rw[P.as_sum]
 refine sum_congr rfl fun t ht=> ?_
 have h₁:=(monomial_le_degreeOf 1 ht).trans hP.1
 have h₂:=(monomial_le_degreeOf 2 ht).trans hP.2.1
 have h₃:=(monomial_le_degreeOf 3 ht).trans hP.2.2
 rw[sum_eq_single_of_mem (t 1) (mem_range.mpr (show t 1<251 by omega))]
 · rw[sum_eq_single_of_mem (t 2) (mem_range.mpr (show t 2<2 by omega))]
   · rw[sum_eq_single_of_mem (t 3) (mem_range.mpr (show t 3<360 by omega))]
     · rw[if_pos ⟨rfl,rfl,rfl⟩,map_mul,map_pow,insert_C,insert_X,
        monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp)]
       simp[Fin.prod_univ_four,mul_assoc]
     · intro j _ h
       simp[Ne.symm h]
   · intro b _ h
     simp[Ne.symm h]
 · intro a _ h
   simp[Ne.symm h]

private theorem restore_var(i:Fin 3):
  restore (MvPolynomial.X i.succ:Form k)=(MvPolynomial.X i:Aux k):=by
 rw[restore,eval₂Hom_X',Fin.cons_succ]

theorem strong_grid(P:Form k)
  (hP:degreeOf 1 P≤250∧degreeOf 2 P≤1∧degreeOf 3 P≤359):
  ∃R:ℕ→ℕ→ℕ→ Polynomial k,
   (∀z yy,sample z yy P= ∑a∈range 251, ∑b∈range 2, ∑j∈range 360,
    R a b j*yy^a*yy.derivative^b*(Polynomial.C z)^j) ∧
   ∀(D:Type) [CommRing D] (ν:Polynomial k →+* D) (x y v:D),
    eval₂Hom ν ![y,v,x] (restore P) =
     ∑b∈range 2,v^b*(∑a∈range 251,y^a * ∑j∈range 360,ν (R a b j)*x^j):=by
 refine⟨grid P,?_,?_⟩
 · intro z yy
   conv_lhs=>rw[grid_sum P hP]
   simp only[map_sum,map_mul,map_pow,sample_time,sample_X]
   rfl
 · intro D _ ν x y v
   have h1:restore (MvPolynomial.X 1:Form k)=(MvPolynomial.X 0:Aux k):=
    restore_var 0
   have h2:restore (MvPolynomial.X 2:Form k)=(MvPolynomial.X 1:Aux k):=
    restore_var 1
   have h3:restore (MvPolynomial.X 3:Form k)=(MvPolynomial.X 2:Aux k):=
    restore_var 2
   conv_lhs=>rw[grid_sum P hP]
   simp only[map_sum,map_mul,map_pow,restore_time,h1,h2,h3,eval₂Hom_C,eval₂Hom_X',mul_sum]
   rw[sum_comm]
   refine sum_congr rfl fun b _=>sum_congr rfl fun a _=>sum_congr rfl fun j _=> ?_
   change ν (grid P a b j)*y^a*v^b*x^j=v^b*(y^a*(ν (grid P a b j)*x^j))
   ring

end Aster71.Plane.Quad
end
end
section
set_option maxHeartbeats 780000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open Polynomial Finset
variable{Φ k:Type} [Field Φ][Field k]
variable{U V:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}

theorem Pencil.strong_levels[CharP Φ 2130706433]
  (ν:Polynomial k →+* Φ)(R:ℕ→ℕ→ℕ→ Polynomial k)
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p,δ (ν p)=ν p.derivative)(hc:∀p,ν p∈F)
  {y v:Φ}(hy:y∈F)(hv:v∈F)(hy':δ y=v)(hv':δ v∉F)
  (hp:Pencil U V (pack v (fun b=>pack y (fun a=>stripe ν (R a b)) 250) 1)):
  ∀a<251, ∀b<2,Pencil U V (stripe ν (R a b)):=by
 have hn (m:ℕ) (hm:m≤250):(m:Φ)+1≠0:=by
  rw[←Nat.cast_add_one,ne_eq,CharP.cast_eq_zero_iff Φ 2130706433]
  exact fun h=>(show m+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)
 have hy₀:y∈stable F δ:=⟨hy,by rw[hy'];exact hv⟩
 have hv₀:δ y∉stable F δ:=by
  rw[hy']
  exact fun h=>hv' h.2
 have h₀ (p:Polynomial k):ν p∈stable F δ:=⟨hc p,by rw[hd];exact hc _⟩
 have h₁ (p:Polynomial k):ν p∈stable (stable F δ) δ:=
  ⟨h₀ p,by rw[hd];exact h₀ _⟩
 have hb (b i:ℕ):
   (pack y (fun a=>stripe ν (R a b)) 250).coeff i∈stable F δ:=by
  rw[pack_coeff]
  exact(stable F δ).sum_mem fun j _=>
   mul_mem (pow_mem hy₀ _) (stripe_mem ν _ h₀ i)
 intro a ha b hbl
 have hA:=hp.unpack hU hV hv hv' (fun j hj=>hn j (by omega))
  (fun b _ i=>hb b i) b (by omega)
 exact hA.unpack (quiet_stable hU) (quiet_stable hV) hy₀ hv₀
  (fun j hj=>hn j (by omega)) (fun a _ i=>stripe_mem ν _ h₁ i) a (by omega)

end Aster71.Plane.Quad
end
namespace Aster71.Plane.Quad

open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors

variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]

local notation "ν" => algebraMap (Polynomial k) E
variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}

local notation "ξ" => algebraMap E Φ

open IsLocalRing
local notation "pc" => Polynomial.C
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem strong_rows[CharP k 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (MvPolynomial.X 0)∈F)(hv:φ (MvPolynomial.X 1)∈F)
  (hy':δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1))(hv':δ (φ (MvPolynomial.X 1))∉F)
  (β:k):
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R)
   (U' V':Polynomial (ResidueField R)),
   U'.natDegree≤ max U.natDegree V.natDegree ∧
   V'.natDegree≤ max U.natDegree V.natDegree ∧
   ∀P:Form k,Boxed P 250 1 359→Marked φ U V P→ PencilRowsOf 132163 360 250 1 ι β U' V' P:=by
 have hi:Function.Injective κ:=
  (algebraMap E Φ).injective.comp (IsFractionRing.injective ..)
 obtain⟨R,ι,U',V',hu,hv₁,hs⟩:=specialize_pencil β κ hi hU hV hd
 refine⟨R,ι,U',V',hu,hv₁,?_⟩
 intro P hP hp
 obtain⟨L,hL,hJ⟩:=strong_grid P hP
 refine⟨L,hL,?_⟩
 intro a ha b hb n hn
 refine hs (L a b) 360 n ?_ ?_
 · clear * - hn
   induction n with
   | zero=>simp
   | succ n ih=>
    rw[Nat.factorial_succ,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw[ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun h=>(show n+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)
 have hcap (p:Polynomial k):κ p∈F:=hc _
 have haux:Pencil U V (pack (φ (MvPolynomial.X 1)) (fun b=>
   pack (φ (MvPolynomial.X 0)) (fun a=>stripe κ (L a b)) 250) 1):=by
  have hx:=hJ (Polynomial Φ) (Polynomial.C.comp κ) Polynomial.X (pc (φ (MvPolynomial.X 0))) (pc (φ (MvPolynomial.X 1)))
  unfold Marked at hp
  rw[clockGrid,hx] at hp
  simpa only[pack,stripe,←map_pow,RingHom.comp_apply] using hp
 exact Pencil.strong_levels κ L hU hV hd hcap hy hv hy' hv' haux a ha b hb

end Aster71.Plane.Quad
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor Rank
variable{Φ k:Type} [Field Φ][Field k]{U V:Polynomial Φ}
variable{P Q:Form k}
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
variable{ι:k →+* Φ}{x y v a:Φ}
theorem focus_free(ι:k →+* Φ)(x y v:Φ){R:Form k}(hr:degreeOf 3 R=0):
  ∃c:Φ,focus ι x y v R=pc c:=by
 let h:=eval₂Hom ι ![x,y,v,(0:Φ)]
 refine⟨h R,?_⟩
 have ha:Polynomial.C.comp h=eval₂Hom (Polynomial.C.comp ι) ![pc x,pc y,pc v,0]:=by
  ext i
  · simp[h]
  · fin_cases i<;>simp[h]
 change _=(Polynomial.C.comp h) R
 rw[ha]
 apply eval₂Hom_congr' rfl _ rfl
 intro i hi _
 have h':i≠3:=fun h=>mem_vars_iff_degreeOf_ne_zero.mp (h ▸ hi) hr
 fin_cases i<;>first | rfl | exact False.elim (h' rfl)


theorem span_focus
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)(ha:a∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hc₀:∀c,δ (ι c)=0)(hx₀:δ x=1)(hy₀:δ y=v)(hv₀:δ v=a)
  (hp:Pencil U V (focus ι x y v P))(hq:Pencil U V (focus ι x y v Q))
  (hi:∀R:Form k,R≠0→focus ι x y v R≠0)
  {L:Form k}(hl:AlgebraSpan P Q L):Pencil U V (focus ι x y v L):=by
 have aux (R:Form k) (h:Pencil U V (focus ι x y v R)):
   Pencil U V (focus ι x y v (side R))∧Pencil U V (focus ι x y v (pderiv 2 R)):=by
  have hh:=h.differentiate hU hV (hδ _)
  rw[focus_derivative hT h₀ hc₀ hx₀ hy₀ hv₀] at hh
  exact Pencil.separate hU hV ha (focus_coeff hc hx hy hv _) (focus_coeff hc hx hy hv _) hh
 induction hl with
 | of_left=>exact hp
 | of_right=>exact hq
 | add _ _ h₁ h₂=>rw[map_add];exact h₁.add h₂
 | sub _ _ h₁ h₂=>rw[map_sub];exact h₁.sub h₂
 | deriv _ h=>exact(aux _ h).2
 | side_step _ h=>exact(aux _ h).1
 | mul_left hr _ h=>
  obtain⟨c,he⟩:=focus_free ι x y v hr
  rw[map_mul,he]
  exact h.scale c
 | cancel_left hr hn _ h=>
  obtain⟨c,he⟩:=focus_free ι x y v hr
  have hc:c≠0:=fun hz=>hi _ hn (by rw[he,hz,map_zero])
  have h':=h.scale c⁻¹
  rw[map_mul,he,←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'
  exact h'

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem strong_of_marked[CharP k 2130706433][CharP Φ 2130706433]{f:Polynomial Φ}
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (MvPolynomial.X 0)∈F)(hv:φ (MvPolynomial.X 1)∈F)(ha:φ (MvPolynomial.X 2)∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1))(hv₀:δ (φ (MvPolynomial.X 1))=φ (MvPolynomial.X 2))
  (hp:Marked φ U V P)(hq:Marked φ U V Q)
  (hinj:Function.Injective (frontMap φ))(hm:f.Monic)
  (ht:¬∀i,IsAlgebraic F (f.coeff i))
  (hu:U.natDegree≤359)(hv':V.natDegree≤359):StrongRows P Q:=by
 have hp':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) P):=by
  rw[focus_back];exact hp
 have hq':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) Q):=by
  rw[focus_back];exact hq
 have hh:∀F:Form k,AlgebraSpan P Q F→Marked φ U V F:=by
  intro G hG
  unfold Marked
  rw[←focus_back]
  exact span_focus hU hV (ι:=RingHom.comp κ pc) (fun c=>hc _)
   (x:=κ Polynomial.X) (hc _) hy hv ha hT h₀ hδ
   (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
   (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ hp' hq'
   (fun D hn e=>mk_focus_ne hc hy hv hinj hm ht hn (by rw[e,map_zero])) hG
 intro β
 obtain⟨R,ι,A,B,hA,hB,hrows⟩:=
  strong_rows hU hV hd hc hy hv hy₀ (by rw[hv₀];exact ha) β
 have hmax:=max_le hu hv'
 by_cases h:A=0
 · subst A
   refine⟨_,inferInstance,ι,1,B,one_ne_zero,by simp,hB.trans hmax,?_⟩
   intro G hG h₁ h₂ h₃
   obtain⟨L,hL,haux⟩:=hrows G ⟨h₁,h₂,h₃⟩ (hh _ hG)
   refine⟨L,hL,fun a ha b hb n hn=> ?_⟩
   obtain⟨c,d,e,h₄⟩:=haux a ha b hb n hn
   exact⟨0,0,e,by simpa using h₄⟩
 exact⟨_,inferInstance,ι,A,B,h,hA.trans hmax,hB.trans hmax,fun G hG h₁ h₂ h₃=>
  hrows G ⟨h₁,h₂,h₃⟩ (hh _ hG)⟩
end Aster71.Plane.Quad
end
