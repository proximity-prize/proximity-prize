import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.BevelSelectD
import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.Arc177
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.LowRows107
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
section
namespace Aster71.Bevel.Tilt
def Tidal(b u r χ:ℕ):= ∃a w z p l d c,Swell.Tilt.CardD b u a w z p r l d c ∧
 MapReady b u a w z p 2 r l d c χ
end Aster71.Bevel.Tilt
end
section
set_option autoImplicit false
-- QuadEdge
section
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem edge_four(h:lineX α^m∣tube α β H)(hm:n+2≤ m)(hn:n+4≤14)
  (ho:Raw.index H≤6):
  Sharp α β (pd 2 (pd 2 H)) 2 (n+2) ∧
   Sharp α β (pd 3 H) 3 (n+3):=by
 have s11_:Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+2):=front (r:=2) (n:=(n+2)) (partial_local 1 (partial_local 1 h)) (by omega)
 have s_:Sharp α β (H) 6 (n+4):=front (r:=6) (n:=(n+4)) h (by omega)
 have s_0:Sharp α β (pd 0 (H)) 6 (n+3):=Sharp.down (n:=(n+3)) (r:=6) s_ ho (by omega)
 have s_00:Sharp α β (pd 0 (pd 0 (H))) 6 (n+2):=Sharp.down (n:=(n+2)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s1_:Back α (pd 1 (tube α β (H))) 4 (n+3):=front (r:=4) (n:=(n+3)) (partial_local 1 h) (by omega)
 have s_2:Sharp α β (pd 2 (H)) 4 (n+3):=back2_ (r:=4) (n:=(n+3)) s1_ s_0
 have s_02:Sharp α β (pd 0 (pd 2 (H))) 4 (n+2):=Sharp.down (n:=(n+2)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_20:Sharp α β (pd 2 (pd 0 (H))) 4 (n+2):=by rw[pderiv_comm 2 0 (H)];exact s_02
 have s1_0:Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+2):=merge2 (r:=4) (n:=(n+2)) s_00 s_20
 have s1_2:Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+2):=nb13 (r:=2) (n:=(n+2)) s11_ s1_0
 have s_22:Sharp α β (pd 2 (pd 2 (H))) 2 (n+2):=back2_ (r:=2) (n:=(n+2)) s1_2 s_02
 have s2_:Back α (pd 2 (tube α β (H))) 3 (n+3):=front (r:=3) (n:=(n+3)) (partial_local 2 h) (by omega)
 have s_3:Sharp α β (pd 3 (H)) 3 (n+3):=back3_ (r:=3) (n:=(n+3)) s2_ s_0
 exact⟨s_22,s_3⟩
theorem fourth_extract(h:lineX α^m∣tube α β H)(hm:n+2≤ m)(hn:n+4≤14)
  (ho:Raw.index H≤6)(hz:fourth H=0):
  lineX α∣tube α β (iter 0 (n+2) (pd 3 (pd 3 H))):=by
 obtain⟨ha,hb⟩:=edge_four h hm hn ho
 obtain⟨hc,hd⟩:=edge (n:=n+1) h hm hn ho
 have h₂:Raw.index (pd 2 H)≤4:=index_lo 2 ho
 have h₂₂:Raw.index (pd 2 (pd 2 H))≤2:=index_lo 2 h₂
 have h₂₂₂:Raw.index (pd 2 (pd 2 (pd 2 H)))≤0:=index_lo 2 h₂₂
 have h₃:Raw.index (pd 3 H)≤3:=index_lo 3 ho
 have h₂₃:Raw.index (pd 2 (pd 3 H))≤1:=index_lo 2 h₃
 have ea:=(at_top h₂₂ (show n+2≤14 by omega) (by omega)).mp (ha _ le_rfl)
 have eb:=(at_top h₃ (show n+3≤14 by omega) (by omega)).mp (hb _ le_rfl)
 have ec:=(at_top h₂₂₂ (show n+1≤14 by omega) (by omega)).mp (hc _ le_rfl)
 have ed:=(at_top h₂₃ (show n+1+1≤14 by omega) (by omega)).mp (hd _ le_rfl)
 rw[Nat.add_sub_cancel] at ea eb ed
 rw[Nat.sub_zero,iter_zero] at ec
 rw[fourth] at hz
 have eq:=congrArg (fun P:Form k=>tube α β (iter 0 n P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0] at eq
 apply strip_unit (small_unit (n:=216) Dp Dp)
 rw[Nat.cast_ofNat,eq_neg_of_add_eq_zero_right eq]
 exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add
  (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _))
  (dvd_mul_of_dvd_right eb _)) (dvd_mul_of_dvd_right ed _))
theorem fourth_flat(h:lineX α^m∣tube α β H)(hm:n≤m)(hm₄:4≤m)
  (hn:n+2≤14)(ho:Raw.index H≤6)(hz:fourth H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤n):
  lineX α∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 rw[←pow_one (lineX α)]
 apply lift_dvd (β:=β) hr hd (by omega)
 intro j hj
 rw[pow_one]
 by_cases he:j<2
 · have ht:=(at_top hr (show j≤14 by omega) (Nat.zero_le j)).mp
    (from_order (partial_drop (partial_drop h)) (by omega))
   simpa only[Nat.sub_zero,iter_zero] using ht
 obtain⟨i,rfl⟩:∃i,j=i+2:=⟨j-2,by omega⟩
 exact fourth_extract h (hj.trans hm) (by omega) ho hz
end Triple
end Aster71.Contact
end
end
-- QuadToll
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem row11(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+2+2≤4+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+(-4)*pair α β (pd 0 (pd 2 (H))) n 4+4*pair α β (pd 2 (pd 2 (H))) n 2:=by
 have hd:lineX α^(n+2+2)∣lineX α^4*iter 0 n (pd 1 (pd 1 (tube α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b22,e22⟩:=twice (α:=α) (β:=β) n 2 (pd 2 (pd 2 (H))) ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))
 apply clean_row (H:=1*b00+(-4)*b02+4*b22) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  naP7,naS9,naT0,zero4 2 2 2 2 ho Dp Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+(-4)*lineX α^2*e02+4*lineX α^2*e22
theorem nz8j(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+4+2≤2+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) n 6+(-8)*pair α β (pd 0 (pd 0 (pd 0 (pd 2 (H))))) n 4+24*pair α β (pd 0 (pd 0 (pd 2 (pd 2 (H))))) n 2+(-32)*pair α β (pd 0 (pd 2 (pd 2 (pd 2 (H))))) n 0:=by
 have hd:lineX α^(n+4+2)∣lineX α^2*iter 0 n (pd 1 (pd 1 (pd 1 (pd 1 (tube α β H))))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h)))))
 obtain⟨b0000,e0000⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (pd 0 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b0002,e0002⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 0 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b0022,e0022⟩:=twice (α:=α) (β:=β) n 2 (pd 0 (pd 0 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))
 obtain⟨b0222,e0222⟩:=twice (α:=α) (β:=β) n 0 (pd 0 (pd 2 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(2:Coord).val≤0))).trans (by decide:0-(0:Coord).val≤0))
 apply clean_row (H:=1*b0000+(-8)*b0002+24*b0022+(-32)*b0222) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  naP7,naS9,naT0,zero4 2 2 2 2 ho Dp Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 4]
 linear_combination 1*lineX α^4*e0000+(-8)*lineX α^4*e0002+24*lineX α^4*e0022+(-32)*lineX α^4*e0222
theorem fourth_row9(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:fourth H=0):
  lineX α^2∣tube α β (iter 0 7 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=9) ho h (by omega)
 obtain⟨b1,e1⟩:=row1 (n:=8) ho h (by omega)
 obtain⟨b11,e11⟩:=row11 (n:=7) ho h (by omega)
 obtain⟨b1111,e1111⟩:=nz8j (n:=5) ho h (by omega)
 obtain⟨b2,e2⟩:=row2 (n:=8) ho h (by omega)
 obtain⟨b111,e111⟩:=row111 (n:=6) ho h (by omega)
 obtain⟨b12,e12⟩:=row12 (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=8) ho h (by omega)
 obtain⟨b112,e112⟩:=row112 (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=7) ho h (by omega)
 obtain⟨b13,e13⟩:=row13 (n:=7) ho h (by omega)
 rw[fourth] at hz
 have ecrest:=congrArg (fun P:Form k=>tube α β (iter 0 5 P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
  Nat.reduceAdd] at ecrest
 rw[show pd 1 (pd 1 (pd 2 (pd 2 H)))=iter 1 2 (pd 2 (pd 2 H)) by rfl,
  show pd 1 (pd 1 (pd 1 (pd 3 H)))=iter 1 3 (pd 3 H) by rfl] at ecrest
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one,show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 1=7 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 2=28 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e11 e1111 e2 e111 e12 e3 e112 e22 e13
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨9*b+(-20)*b1+(-84)*b11+(-14)*b1111+(-96)*b2+112*b111+336*b12+69*b3+(-168)*b112+(-44)*b22+(-120)*b13,?_⟩
 linear_combination 9*e+(-20)*e1+(-84)*e11+(-14)*e1111+(-96)*e2+112*e111+336*e12+69*e3+(-168)*e112+(-44)*e22+(-120)*e13+14*ecrest
theorem twice_fourth(h:lineX α^m∣tube α β H)(hm:9≤ m)
  (ho:Raw.index H≤6)(hz:fourth H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤7):
  lineX α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 refine lift_dvd (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=7
 · rw[hj₁]
   exact fourth_row9 ho h hm hz
 by_cases hj₂:j=6
 · rw[hj₂]
   exact twice8 ho h hm
 exact twice_low hr (partial_drop (partial_drop h)) (by omega)
end Triple
end Aster71.Contact
end
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
section QuadraticContact
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem second_identity:
  36*(lineX α*tube α β (pd 3 (pd 3 H))) =
  lineX α*pd 2 (pd 2 (tube α β H)) -
  2*pd 2 (pd 3 (tube α β H)) +
  lineX α^7*tube α β (pd 0 (pd 0 H)):=by
 simp only[jet2,jet3,map_add,pderiv_mul,numeral,lp,zero_mul,zero_add,pderiv_comm]
 ring1
variable[CharP k 2130706433]
theorem second_drop(h:lineX α^m∣tube α β H):
  lineX α^(min m 7-1)∣tube α β (pd 3 (pd 3 H)):=by
 apply cancel_line (m:=min m 7) (w:=1)
 rw[pow_one]
 apply strip_unit (small_unit (n:=36) Dp Dp)
 rw[Nat.cast_ofNat,second_identity]
 have h':=dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 7)) h
 exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h')) _)
  (dvd_mul_of_dvd_right (partial_local 2 (partial_local 3 h')) _))
  (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 7)) (dvd_mul_right ..))
theorem second_ne(ht:Clipped.endWeight H=2):
  pd 3 (pd 3 H)≠0:=by
 rw[Clipped.endWeight_eq] at ht
 have hx:∃x∈H.support,1<x 3:=by
  by_contra! h
  have:=(degreeOf_le_iff.mpr h:H.degreeOf 3≤1)
  omega
 obtain⟨x,hx,h⟩:=hx
 have h₂:=(le_degreeOf_of_mem_support 3 hx).trans ht.le
 obtain⟨y,rfl⟩:=lower_term (show 0<x 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
 obtain⟨z,rfl⟩:=lower_term (show 0<y 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h₂
 have hz:z 3=0:=by omega
 intro he
 have hzero:=congrArg (fun f:Form k=>f.coeff z) he
 have hunit:(1:Polynomial k)+1≠0:=by
  have h₀:(2:k)≠0:=by
   exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  rw[one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
  exact Polynomial.C_ne_zero.mpr h₀
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
  Nat.cast_zero,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
theorem second_height(hn:pd 3 (pd 3 H)≠0)(d:ℕ):
  altitude d (pd 3 (pd 3 H))+2*d≤altitude d H:=by
 have hn':pd 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have:=partial_height 3 hn d
 have:=partial_height 3 hn' d
 omega
end Triple
end Aster71.Contact
end
end QuadraticContact
section TripleReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.second_reserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∀M,M≤7→(M-1)*178295+2*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 intro M hM
 let F:=pd 3 (pd 3 H)
 have hn:F≠0:=second_ne ht
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 have drop (i:Coord) (F:Form k):(pd i F).totalDegree≤F.totalDegree:=by
  apply Finset.sup_le
  intro x hx
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he
  have hl:(x+Finsupp.single i 1).degree≤F.totalDegree:=
   le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree] at hl
  exact(Nat.le_add_right _ _).trans hl
 have hb:F.totalDegree≤251:=
  (drop 3 _).trans ((drop 3 _).trans (hh.toAtom.degree g.seed))
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
 have hr:=roots_bound (J:=J) (μ:=fun i=>min (μ i) 7-1) (grid_inj ρ) hne
  (fun i hi=>read_order (hs i hi) (second_drop (hp i).divides))
 have hsum:(M-1)*178295≤(∑i∈J,(M-μ i)) + ∑i∈J,(min (μ i) 7-1):=by
  rw[←hc,mul_comm (M-1),←smul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by omega)
 have hfull:=sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i=>M-μ i) (fun _=>Nat.zero_le _)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add hfull ((Nat.add_le_add_right (hr.trans hdeg) _).trans (second_height hn _))
end Aster71.Swell
end
end TripleReserve
end
-- TripleCost
section
section TripleCost
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem flat_crest(hu:Raw.index H≤6)(hd:H.totalDegree≤251):
  (crest H).totalDegree≤251∧Raw.index (crest H)≤0:=by
 have drop (i:Coord) (F:Form k):(pd i F).totalDegree≤F.totalDegree:=by
  apply Finset.sup_le
  intro x hx
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he
  have hl:(x+Finsupp.single i 1).degree≤F.totalDegree:=
   le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree] at hl
  exact(Nat.le_add_right _ _).trans hl
 have hd' (i j q:Coord):(pd i (pd j (pd q H))).totalDegree≤251:=
  (drop i _).trans ((drop j _).trans ((drop q H).trans hd))
 have hb (i j q:Coord) (hv:i.val+j.val+q.val=6):
   pd i (pd j (pd q H))∈box k 251 0 0:=by
  have ht:=index_lo i (index_lo j (index_lo q hu))
  exact full_box.mpr ⟨hd' _ _ _,by omega⟩
 apply full_box.mp
 unfold crest
 have step (i j q:Coord) (hv:i.val+j.val+q.val=6) (t:ℕ):
   (t:Form k)* pd i (pd j (pd q H))∈box k 251 0 0:=by
  induction t with
  | zero=>rw[Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
  | succ t ih=>rw[Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
 exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
  (by simpa only[Nat.cast_ofNat] using step 2 2 2 Dp 8)
  (by simpa only[Nat.cast_ofNat] using step 1 2 3 Dp 72))
  (by simpa only[Nat.cast_ofNat] using step 0 3 3 Dp 108))
theorem crest_height{P:Polynomial k}(hp:P.natDegree≤d)
  (hn:eval (state P) (crest H)≠0):
  (eval (state P) (crest H)).natDegree+3*d≤altitude d H:=by
 have term (i j q:Coord) (n:ℕ):
   (eval (state P) ((n:Form k)*pd i (pd j (pd q H)))).natDegree≤altitude d H-3*d:=by
  by_cases he:pd i (pd j (pd q H))=0
  · simp[he]
  have he':pd j (pd q H)≠0:=fun h=>he (by rw[h,map_zero])
  have he'':pd q H≠0:=fun h=>he' (by rw[h,map_zero])
  have h₀:=partial_height i he d
  have h₁:=partial_height j he' d
  have h₂:=partial_height q he'' d
  have h₃:=read_degree hp (pd i (pd j (pd q H)))
  rw[map_mul,map_natCast]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw[←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega
 have hm:3*d≤altitude d H:=by
  by_contra! he
  have hz (i j q:Coord):pd i (pd j (pd q H))=0:=by
   by_contra hv
   have h₁:pd j (pd q H)≠0:=fun h=>hv (by rw[h,map_zero])
   have h₂:pd q H≠0:=fun h=>h₁ (by rw[h,map_zero])
   have:=partial_height i hv d
   have ha:=partial_height j h₁ d
   have hb:=partial_height q h₂ d
   omega
  exact hn (by simp only[crest,hz,mul_zero,add_zero,neg_zero,map_zero])
 apply(Nat.le_sub_iff_add_le hm).mp
 rw[crest,map_neg,Polynomial.natDegree_neg,map_add,map_add]
 exact(Polynomial.natDegree_add_le ..).trans (max_le
  ((Polynomial.natDegree_add_le ..).trans (max_le
   (by simpa only[Nat.cast_ofNat] using term 2 2 2 8)
   (by simpa only[Nat.cast_ofNat] using term 1 2 3 72)))
  (by simpa only[Nat.cast_ofNat] using term 0 3 3 108))
end Triple
end Aster71.Contact
end
end TripleCost
section TripleReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
theorem Trace.crest_reserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)(hn:crest H≠0)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(M:ℕ)(hM:M≤8):
  (M-2)*178295+3*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hb,hw⟩:=flat_crest hu.le (hh.toAtom.degree g.seed)
 have hd:¬ H∣crest H:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) (crest H)≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=crest_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 have hr:=roots_bound (J:=J) (μ:=fun i=>min (μ i) 8-2) (grid_inj ρ) hne
  (fun i hi=>read_order (hs i hi) (crest_drop hu.le (hp i).divides))
 have hsum:(M-2)*178295≤(∑i∈J,(M-μ i)) + ∑i∈J,(min (μ i) 8-2):=by
  rw[←hc,mul_comm (M-2),←smul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by omega)
 have hfull:=sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i=>M-μ i) (fun _=>Nat.zero_le _)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)
end Aster71.Swell
end
end TripleReserve
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
-- TripleHigh
section
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem twice_ne(ht:Clipped.endWeight H=2):
  pd 3 (pd 3 H)≠0:=by
 rw[Clipped.endWeight_eq] at ht
 have hx:∃x∈H.support,1<x 3:=by
  by_contra! h
  have:=(degreeOf_le_iff.mpr h:H.degreeOf 3≤1)
  omega
 obtain⟨x,hx,h⟩:=hx
 have h₂:=(le_degreeOf_of_mem_support 3 hx).trans ht.le
 obtain⟨y,rfl⟩:=lower_term (show 0<x 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
 obtain⟨z,rfl⟩:=lower_term (show 0<y 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h₂
 have hz:z 3=0:=by omega
 intro he
 have hzero:=congrArg (fun f:Form k=>f.coeff z) he
 have hunit:(1:Polynomial k)+1≠0:=by
  have h₀:(2:k)≠0:=by
   exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  rw[one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
  exact Polynomial.C_ne_zero.mpr h₀
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
  Nat.cast_zero,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
theorem twice_height(hn:pd 3 (pd 3 H)≠0)(d:ℕ):
  altitude d (pd 3 (pd 3 H))+2*d≤altitude d H:=by
 have hn':pd 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have:=partial_height 3 hn d
 have:=partial_height 3 hn' d
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem twice_high(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H=2)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:8≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=twice_ne ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply line_coeff.mp _ x
   rw[pow_one]
   exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.ceiling d _ x hx
 rw[hx'] at he'
 have hs:=twice_height hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end Aster71.Contact
end
end
-- QuadLow
section
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem fourth_high(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H=2)(hz:fourth H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:8≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=twice_ne ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply line_coeff.mp _ x
   rw[pow_one]
   exact fourth_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.ceiling d _ x hx
 rw[hx'] at he'
 have hs:=twice_height hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end Aster71.Contact
end
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.fourth_low_reserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)(hz:fourth H=0)
  (hl:(pd 3 (pd 3 H)).totalDegree≤7)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  2*262144+5*178295+2*(131071+D.natDegree) ≤
   (∑i,(9-μ i))+altitude (131071+D.natDegree) H:=by
 let F:=pd 3 (pd 3 H)
 have hn:F≠0:=twice_ne ht
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hl.trans (by decide:7≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz'
 have hdeg:=read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-7) 2
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply read_order (hs i hi)
   simpa only[Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
  have hdiv:lineX (grid ρ i)^min (μ i-7) 2∣F:=by
   by_cases h9:9≤μ i
   · rw[min_eq_right (by omega:2≤μ i-7)]
     exact twice_fourth (hp i).divides h9 hu.le hz hl
   by_cases h8:8≤μ i
   · rw[show min (μ i-7) 2=1 by omega,pow_one]
     exact fourth_flat (hp i).divides (by omega:7≤μ i) (by omega) Dp hu.le hz hl
   rw[show min (μ i-7) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+5*178295≤(∑i,(9-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then 5 else (0:ℕ))=5*178295:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=twice_height hn _
 omega
end Aster71.Swell
end
end
end
-- TripleFloor
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem floor6w(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:7≤ m)  :
  lineX α^2∣tube α β (iter 0 4 (pd 3 (pd 3 H))):=by
 obtain⟨b22,e22⟩:=row22 (n:=4) ho h (by omega)
 obtain⟨b23,e23⟩:=row23 (n:=4) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 0=1 by decide,
  show Nat.choose 4 2=6 by decide,
  show Nat.choose 4 3=4 by decide,
  show Nat.choose 4 5=0 by decide,
  show Nat.choose 4 6=0 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e22 e23
 apply strip_unit (small_unit (n:=36) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨1*b22+(-2)*b23,?_⟩
 linear_combination 1*e22+(-2)*e23
theorem floor7t(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:7≤ m)(hz:crest H=0):
  lineX α^2∣tube α β (iter 0 5 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=7) ho h (by omega)
 obtain⟨b1,e1⟩:=row1 (n:=6) ho h (by omega)
 obtain⟨b2,e2⟩:=row2 (n:=6) ho h (by omega)
 obtain⟨b111,e111⟩:=row111 (n:=4) ho h (by omega)
 obtain⟨b12,e12⟩:=row12 (n:=5) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=6) ho h (by omega)
 obtain⟨b112,e112⟩:=row112 (n:=4) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=5) ho h (by omega)
 obtain⟨b13,e13⟩:=row13 (n:=5) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:Form k=>tube α β (iter 0 4 P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 1=4 by decide,
  show Nat.choose 4 2=6 by decide,
  show Nat.choose 4 3=4 by decide,
  show Nat.choose 4 4=1 by decide,
  show Nat.choose 4 5=0 by decide,
  show Nat.choose 4 6=0 by decide,
  show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply strip_unit (small_unit (n:=2268) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨2*b+(-21)*b1+(-42)*b2+35*b111+210*b12+49*b3+(-105)*b112+(-42)*b22+(-126)*b13,?_⟩
 linear_combination 2*e+(-21)*e1+(-42)*e2+35*e111+210*e12+49*e3+(-105)*e112+(-42)*e22+(-126)*e13+35*ecrest
theorem floor7w(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)  :
  lineX α^2∣tube α β (iter 0 5 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=5) ho h (by omega)
 obtain⟨b23,e23⟩:=row23 (n:=5) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 0=1 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
 apply strip_unit (small_unit (n:=756) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨(-1)*b+7*b3+21*b22+(-42)*b23,?_⟩
 linear_combination (-1)*e+7*e3+21*e22+(-42)*e23
theorem floor8t(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)(hz:crest H=0):
  lineX α^2∣tube α β (iter 0 6 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=8) ho h (by omega)
 obtain⟨b1,e1⟩:=row1 (n:=7) ho h (by omega)
 obtain⟨b2,e2⟩:=row2 (n:=7) ho h (by omega)
 obtain⟨b111,e111⟩:=row111 (n:=5) ho h (by omega)
 obtain⟨b12,e12⟩:=row12 (n:=6) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=7) ho h (by omega)
 obtain⟨b112,e112⟩:=row112 (n:=5) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=6) ho h (by omega)
 obtain⟨b13,e13⟩:=row13 (n:=6) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:Form k=>tube α β (iter 0 5 P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply strip_unit (small_unit (n:=504) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨1*b+(-6)*b1+(-10)*b2+7*b111+42*b12+10*b3+(-21)*b112+(-7)*b22+(-21)*b13,?_⟩
 linear_combination 1*e+(-6)*e1+(-10)*e2+7*e111+42*e12+10*e3+(-21)*e112+(-7)*e22+(-21)*e13+7*ecrest
theorem crest_twice7(h:lineX α^m∣tube α β H)(hm:7≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤5):
  lineX α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 refine lift_dvd (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=5
 · rw[hj₁]
   exact floor7t ho h hm hz
 by_cases hj₂:j=4
 · rw[hj₂]
   exact floor6w ho h hm
 exact twice_low hr (partial_drop (partial_drop h)) (by omega)
theorem crest_twice8(h:lineX α^m∣tube α β H)(hm:8≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤6):
  lineX α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 refine lift_dvd (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=6
 · rw[hj₁]
   exact floor8t ho h hm hz
 by_cases hj₂:j=5
 · rw[hj₂]
   exact floor7w ho h hm
 exact twice_low hr (partial_drop (partial_drop h)) (by omega)
end Triple
end Aster71.Contact
end
end
-- TripleBudget
section
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem high_floor(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H=2)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:3≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=twice_ne ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply line_coeff.mp _ x
   rw[pow_one]
   exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.ceiling d _ x hx
 rw[hx'] at he'
 have hs:=twice_height hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end Aster71.Contact
end
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.floor_reserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (M:ℕ)(hm:7≤M)(hu':M≤8)(hb:H.totalDegree≤M+2)(hd₀:600<D.natDegree):
  (if M=7 then 1286491 else 1447192) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 have short:=τ.short
 by_cases hz:crest H=0
 case neg=>
  have:=τ.crest_reserve g hh hu hz hp M hu'
  split<;>omega
 let F:=pd 3 (pd 3 H)
 have hd:F.totalDegree≤M:=(degree_step 3 (degree_step 3 hb)).trans (by omega)
 by_cases hhigh:M-1≤F.totalDegree
 · have hh':=high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
    (show(pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
    (131071+D.natDegree)
   have ha:=sum_le_sum (s:=univ) (fun i _=>Nat.sub_le_sub_right hd (μ i))
   refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
   have hv:=Nat.mul_le_mul (le_refl (131071+D.natDegree))
    (show M+1≤F.totalDegree+2 by omega)
   rw[Nat.mul_add,mul_comm _ M] at hv
   interval_cases M<;>split<;>omega
 have hl:F.totalDegree≤M-2:=by omega
 have hn:F≠0:=twice_ne ht
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hl.trans (by omega:M-2≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz'
 have hdeg:=read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-(M-2)) 2
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply read_order (hs i hi)
   simpa only[Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
  have hdiv:lineX (grid ρ i)^min (μ i-(M-2)) 2∣F:=by
   by_cases h9:M≤μ i
   · rw[min_eq_right (by omega:2≤μ i-(M-2))]
     interval_cases M
     · exact crest_twice7 (hp i).divides h9 hu.le hz hl
     exact crest_twice8 (hp i).divides h9 hu.le hz hl
   by_cases h8:M-1≤μ i
   · rw[show min (μ i-(M-2)) 2=1 by omega,pow_one]
     exact crest_flat (hp i).divides (by omega:M-2≤μ i) (by omega) (by omega) hu.le hz hl
   rw[show min (μ i-(M-2)) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+(M-4)*178295≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then M-4 else (0:ℕ))=(M-4)*178295:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=twice_height hn _
 split<;>omega
end Aster71.Swell
end
end
section
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
theorem flat_jet_iter{F:Form k}{α β:k}(hr:Raw.index F≤0)
  (h:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-j)∣tube α β (iter 0 j F):=by
 induction j generalizing F m with
 | zero=>simpa only[iter_zero,Nat.sub_zero] using h
 | succ j ih=>
  have step:=partial_local 0 h
  rw[jet0,gone (i:=1) (lt_of_le_of_lt hr Dp),map_zero,add_zero] at step
  have hh:=ih (index_lo 0 hr) (cancel_line step)
  rw[Nat.sub_sub,Nat.add_comm 1] at hh
  rw[iter_next]
  exact hh
end Aster71.Swell
end
end SpotBalance
end
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
structure QBase(H F:Form k) (n:ℕ):Prop where
 mem:F∈box k 10 0 0
 cost:∀(P:Polynomial k) d,P.natDegree≤d→eval (state P) F≠0 →
   (eval (state P) F).natDegree+n*d≤altitude d H
structure HugeStep(H F:Form k) (n w:ℕ):Prop where
 size:F.totalDegree≤12-n
 index:Raw.index F≤w
 height:∀d,F≠0→altitude d F+n*d≤altitude d H
theorem HugeStep.start(hu:Raw.index H=6)(hb:H.totalDegree≤12):HugeStep H H 0 6:=
 ⟨hb,hu.le,fun d _=>by simp⟩
theorem HugeStep.step(h:HugeStep H F n w)(i:Coord):HugeStep H (pd i F) (n+1) (w-i.val):=by
 refine⟨(degree_step i h.size).trans (by omega),index_lo i h.index,?_⟩
 intro d hn
 have ht:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 have:=partial_height i hn d
 rw[Nat.add_mul,one_mul];omega
theorem HugeStep.base(h:HugeStep H F (n+2) 0):QBase H F (n+2):=by
 refine⟨full_box.mpr ⟨h.size.trans (by omega),h.index⟩,?_⟩
 intro P d hp hn
 have hh:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 exact(Nat.add_le_add_right (read_degree hp F) _).trans hh
theorem Trace.collectWide(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (hbase:QBase H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)
  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178295+(M-κ-n)*83849+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178295+(M-κ-n)*83849≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178295:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178295+(M-κ-n)*83849=(M-κ-n)*262144+min (M-κ) n*178295 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _
end Aster71.Swell
end
end SpotBalance
end
end
