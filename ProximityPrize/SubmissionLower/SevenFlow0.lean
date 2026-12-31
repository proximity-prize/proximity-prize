import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.Arc025
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
-- TripleCap
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TripleCap
set_option autoImplicit false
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
open Aster71.Bevel

theorem two_rows(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hj:j≤5)(hm:j+5≤ m):
  lineX α^2∣tube α β (iter 0 j (iter 1 6 H)):=by
 obtain⟨B,hB⟩:=rowbase (n:=j+6) ho h (by omega)
 obtain⟨G,hG⟩:=row3 (n:=j+5) ho h (by omega)
 interval_cases j
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
   apply strip_unit (small_unit (n:=1) Dp Dp)
   refine⟨1*B-6*G,?_⟩
   linear_combination 1*hB-6*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=7) Dp Dp)
   refine⟨2*B-7*G,?_⟩
   linear_combination 2*hB-7*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=28) Dp Dp)
   refine⟨3*B-8*G,?_⟩
   linear_combination 3*hB-8*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=84) Dp Dp)
   refine⟨4*B-9*G,?_⟩
   linear_combination 4*hB-9*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=42) Dp Dp)
   refine⟨1*B-2*G,?_⟩
   linear_combination 1*hB-2*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=462) Dp Dp)
   refine⟨6*B-11*G,?_⟩
   linear_combination 6*hB-11*hG

theorem six_shape(ho:Raw.index H≤6)(hs:topSlope H≤n+12):
  Raw.index (iter 1 6 H)≤0∧(iter 1 6 H).totalDegree≤n:=by
 have hw (j:ℕ):
   Raw.index (iter 1 j H)≤6-j∧topSlope (iter 1 j H)≤n+12-2*j:=by
  induction j with
  | zero=>simpa only[iter_zero,mul_zero,Nat.sub_zero] using And.intro ho hs
  | succ j ih=>
   rw[iter_more]
   have he:=(weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
    (Nat.sub_le_sub_right ih.2 _)
   rw[show slope 1=2 by decide] at he
   constructor
   · exact(index_lo 1 ih.1).trans (by simp;omega)
   · exact he.trans (by omega)
 exact⟨(hw 6).1,(slope_range _).1.trans ((hw 6).2.trans (by omega))⟩

theorem six_coord(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤5)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m):lineX α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=six_shape ho hs
 exact lift_dvd (β:=β) hi hd (by omega)
  (fun j hj=>two_rows ho h (by omega) (by omega))

end Triple
end Aster71.Contact
end
end TripleCap

section TripleGran
set_option autoImplicit false
set_option maxHeartbeats 800000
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
open Aster71.Bevel

theorem iter_coeff_div(i:Coord)(hh:y i+n<2130706433)
  (h:localX α^m∣(iter i n H).coeff y):
  localX α^m∣H.coeff (y+Finsupp.single i n):=by
 induction n generalizing H with
 | zero=>simpa only[iter_zero,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[iter_next] at h
  have he:=ih (by omega) h
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
   ←Finsupp.single_add] at he
  have hu:IsUnit (((y i+n:ℕ):Polynomial k)+1):=by
   have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
   simpa only[map_natCast,Nat.cast_add_one,map_add,map_one] using
    (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
  obtain⟨a,ha⟩:=hu.exists_right_inv
  have ht:=dvd_mul_of_dvd_left he a
  rwa[mul_assoc,ha,mul_one] at ht

theorem six_coeff(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤5)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m)(hx:x 1=6):
  localX α^2∣H.coeff x:=by
 have he:=six_coord ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)

end Triple
end Aster71.Contact
end
end TripleGran

section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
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


variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open Aster71.Bevel

theorem slope_four(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:8≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':topSlope H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega

end Triple
end Aster71.Contact
end
end TripleFour
end
section
-- SlopeJet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SlopeJet
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
def triad(α β:k)(H:Form k)(n:ℕ):ℕ→Form k
 | 0=>term α β H n 0
 | 1=>term α β H n 1+lineX α*term α β H n 0
 | r+2=>term α β H n (r+2)+lineX α*term α β H n (r+1)+lineX α^2*term α β H n r

theorem triad_step:
  triad α β (pd 0 H) n (r+1)+triad α β (pd 1 H) n r =
   triad α β H (n+1) (r+1):=by
 cases r with
 | zero=>rw[triad,triad,triad,←term_step,term_base];ring
 | succ r=>
  cases r with
  | zero=>rw[triad,triad,triad,←term_step,←term_step,term_base];ring
  | succ r=>
   rw[triad,triad,triad,←term_step,←term_step,←term_step]
   ring

theorem thrice(n r:ℕ)(H:Form k)(ho:Raw.index H≤r):
  ∃B:Form k,lineX α^r*iter 0 n (tube α β H) =
   lineX α^n*(triad α β H n r+lineX α^3*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[triad,term]⟩
  | succ r=>
   cases r with
   | zero=>exact⟨0,by simp[triad,term]⟩
   | succ r=>
    cases r with
    | zero=>exact⟨0,by simp[triad,term]⟩
    | succ r=>
     refine⟨lineX α^r*tube α β H,?_⟩
     simp[triad,term,Nat.choose_eq_zero_of_lt,pow_succ]
     ring
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=index_lo 0 ho
  rw[iter_jet]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho Dp)
   obtain⟨B,hB⟩:=ih 0 _ h0
   refine⟨B,?_⟩
   simp only[h1,map_zero,iter_null,pow_zero,one_mul,add_zero,triad,term_base] at hB ⊢
   rw[hB,pow_succ' (lineX α) n,mul_assoc]
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(index_lo 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show lineX α^(r+1)*(lineX α*iter 0 n (tube α β (pd 0 H))) =
    lineX α*(lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
    hB,pow_succ' (lineX α) r,mul_assoc,hC,←triad_step,pow_succ' (lineX α) n]
   ring

theorem wide_clean(h:lineX α^(n+3)∣F)
  (e:F=lineX α^n*(G+lineX α^3*H)):lineX α^3∣G:=by
 rw[e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
 exact(dvd_add_left (dvd_mul_right _ _)).mp h

theorem widebase(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+0+3≤6+m):lineX α^3 ∣
   1*triad α β (H) n 6:=by
 have hd:lineX α^(n+0+3)∣lineX α^6*iter 0 n (tube α β H):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
 obtain⟨b,e⟩:=thrice (α:=α) (β:=β) n 6 (H) ho
 apply wide_clean (H:=1*b) hd
 linear_combination 1*lineX α^0*e
theorem wide3(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+1+3≤3+m):lineX α^3 ∣
   1*triad α β (pd 0 (H)) n 6:=by
 have hd:lineX α^(n+1+3)∣lineX α^3*iter 0 n (pd 3 (tube α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
 obtain⟨b0,e0⟩:=thrice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))
 apply wide_clean (H:=1*b0) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  shift20,shift30,shift32,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 1]
 linear_combination 1*lineX α^1*e0

end Triple
end Aster71.Contact
end
end SlopeJet

section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
open Aster71.Bevel
theorem five_double(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  lineX α^2∣tube α β (iter 0 4 (iter 1 5 H)):=by
 obtain⟨B,hB⟩:=widebase (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=wide3 (n:=8) ho h (by omega)
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 4=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
 apply strip_unit (small_unit (n:=126) Dp Dp)
 refine⟨5*B-9*G,?_⟩
 apply mul_left_cancel₀ (lineX_ne α)
 linear_combination 5*hB-9*hG

theorem mixed_double(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  lineX α^2∣tube α β (iter 0 4 (iter 1 4 (pd 2 H))):=by
 obtain⟨B,hB⟩:=rowbase (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=row1 (n:=8) ho h (by omega)
 obtain⟨U,hU⟩:=row13 (n:=7) ho h (by omega)
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 3=35 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 refine⟨8*B-45*G+72*U,?_⟩
 linear_combination 8*hB-45*hG+72*hU

theorem five_single(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)(hz₀:iter 0 3 (iter 1 6 H)=0)(hj:j≤1):
  lineX α∣tube α β (iter 0 j (iter 0 4 (iter 1 5 H))):=by
 have hz':iter 0 4 (iter 1 6 H)=0:=by rw[iter_more,hz₀,map_zero]
 interval_cases j
 · rw[iter_zero]
   have hz:=hz₀
   obtain⟨B,hB⟩:=rowbase (n:=9) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=126) Dp Dp)
   refine⟨B,?_⟩
   apply mul_left_cancel₀ (lineX_ne α)
   linear_combination hB
 · rw[iter_one,←iter_more]
   have hz:=hz'
   obtain⟨B,hB⟩:=rowbase (n:=10) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 10 6=210 by decide,
    show Nat.choose 10 5=252 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=252) Dp Dp)
   refine⟨B,?_⟩
   apply mul_left_cancel₀ (lineX_ne α)
   linear_combination hB

theorem mixed_single(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)(hz₀:iter 0 3 (iter 1 6 H)=0)(hj:j≤1):
  lineX α∣tube α β (iter 0 j (iter 0 4 (iter 1 4 (pd 2 H)))):=by
 have hz':iter 0 4 (iter 1 6 H)=0:=by rw[iter_more,hz₀,map_zero]
 interval_cases j
 · rw[iter_zero]
   have hz:=hz₀
   obtain⟨B,hB⟩:=row1 (n:=8) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=140) Dp Dp)
   refine⟨56*tube α β (iter 0 4 (iter 1 5 H)) -
    112*tube α β (iter 0 5 (iter 1 3 (pd 2 H)))-lineX α*B,?_⟩
   linear_combination -hB
 · rw[iter_one,←iter_more]
   have hz:=hz'
   obtain⟨B,hB⟩:=row1 (n:=9) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 9 3=84 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=252) Dp Dp)
   refine⟨126*tube α β (iter 0 5 (iter 1 5 H)) -
    168*tube α β (iter 0 6 (iter 1 3 (pd 2 H)))-lineX α*B,?_⟩
   linear_combination -hB


end Triple
end Aster71.Contact
end
end SlopeRows

-- SlopeShape

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
open Aster71.Bevel

theorem iter_source(i:Coord)(hn:iter i n F≠0):F≠0:=by
 induction n with
 | zero=>exact hn
 | succ n ih=>
  apply ih
  intro he
  rw[iter_more,he,map_zero] at hn
  exact hn rfl

theorem iter_cost(i:Coord)(hn:iter i n F≠0)(d:ℕ):
  altitude d (iter i n F)+n*d≤altitude d F:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[iter_more] at hn ⊢
  have h:=ih (fun he=>hn (by rw[he,map_zero]))
  rw[Nat.succ_mul]
  have:=partial_height i hn d
  omega

theorem iter_slope(i:Coord)(n:ℕ)(H:Form k):
  topSlope (iter i n H)≤topSlope H-n*Bevel.slope i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[iter_more,Nat.succ_mul,←Nat.sub_sub]
  exact(weightedTotalDegree_pderiv_le_sub Bevel.slope i _).trans (Nat.sub_le_sub_right ih _)

theorem linear_shape(hs:topSlope F≤1):Raw.index F≤0∧F.totalDegree≤1:=by
 refine⟨?_,(slope_range F).1.trans hs⟩
 apply Finset.sup_le
 intro x hx
 have h:Finsupp.weight Bevel.slope x≤1:=(Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs
 change ord x≤0
 rw[ord_eq]
 rw[slope_eq,deg_eq] at h
 omega

theorem nonzero_after(i:Coord)(hh:y i+n<2130706433)
  (h:H.coeff (y+Finsupp.single i n)≠0):
  (iter i n H).coeff y≠0:=by
 induction n generalizing H with
 | zero=>simpa only[iter_zero,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[iter_next]
  apply ih (by omega)
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
  apply mul_ne_zero h
  have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  simpa only[map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
   (Polynomial.C_ne_zero.mpr hv)

theorem six_left(hx:x∈H.support)(h₀:x 0=3)(h₁:x 1=6)(h₂:x 2=0)(h₃:x 3=0):
  iter 0 3 (iter 1 6 H)≠0:=by
 have he:x=(0:Shape)+Finsupp.single 0 3+Finsupp.single 1 6:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
 intro hz
 exact hh (by simp[hz])

theorem five_left(hx:x∈H.support)(h₀:x 0=5)(h₁:x 1=5)(h₂:x 2=0)(h₃:x 3=0):
  iter 0 4 (iter 1 5 H)≠0:=by
 have he:x=Finsupp.single 0 1+Finsupp.single 0 4+Finsupp.single 1 5:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
 intro hz
 exact hh (by simp[hz])

theorem mixed_left(hx:x∈H.support)(h₀:x 0=5)(h₁:x 1=4)(h₂:x 2=1)(h₃:x 3=0):
  iter 0 4 (iter 1 4 (pd 2 H))≠0:=by
 have he:x=Finsupp.single 0 1+Finsupp.single 0 4 +
   Finsupp.single 1 4+Finsupp.single 2 1:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
 rw[iter_one] at hh
 intro hz
 exact hh (by simp[hz])

end Triple
end Aster71.Contact
end
end
section
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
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
open Aster71.Bevel
namespace LineEight
theorem to_flat_dvd{α β:k}(hs:topSlope F≤0)
  (h:lineX α^m∣tube α β F):lineX α^m∣F:=by
 have hi:=(linear_shape (show topSlope F≤1 by omega)).1
 have hd:=(slope_range F).1.trans hs
 refine lift_dvd (β:=β) hi hd Dp ?_
 intro j hj
 rw[show j=0 by omega,iter_zero]
 exact h

def cut(x:Shape)(H:Form k):=
 iter 0 (x 0) (iter 1 (x 1) (iter 2 (x 2) (iter 3 (x 3) H)))

theorem cut_cost(hn:cut x H≠0)(d:ℕ):
  altitude d (cut x H)+x.degree*d≤altitude d H:=by
 unfold cut at *
 have h₁:=iter_source 0 hn
 have h₂:=iter_source 1 h₁
 have h₃:=iter_source 2 h₂
 have v₀:=iter_cost 0 hn d
 have v₁:=iter_cost 1 h₁ d
 have v₂:=iter_cost 2 h₂ d
 have v₃:=iter_cost 3 h₃ d
 simp only[deg_eq,add_mul]
 omega

theorem step_mem(i:Coord)(n:ℕ)(h:x∈(iter i n H).support):
  x+Finsupp.single i n∈H.support:=by
 induction n generalizing H with
 | zero=>simpa using h
 | succ n ih=>
  rw[iter_next] at h
  have hh:=mem_support_iff.mp (ih h)
  rw[coeff_pderiv,add_assoc,←Finsupp.single_add] at hh
  exact mem_support_iff.mpr (left_ne_zero_of_mul hh)

theorem cut_flat(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree)
  (hi:Raw.index H=6):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=fun z:Shape=>ord z) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega

theorem cut_ne(hx:x∈H.support)(hd:x.degree≤16):cut x H≠0:=by
 have hu:x=(0:Shape)+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1) +
   Finsupp.single 2 (x 2)+Finsupp.single 3 (x 3):=by ext i;fin_cases i<;>simp
 have hn:=mem_support_iff.mp hx
 rw[hu] at hn
 rw[deg_eq] at hd
 have he:=nonzero_after 0 (by simp;omega) (nonzero_after 1 (by simp;omega)
  (nonzero_after 2 (by simp;omega) (nonzero_after 3 (by simp;omega) hn)))
 intro h
 unfold cut at h
 rw[h] at he
 exact he rfl

theorem two_zero(ht:Clipped.endWeight H≤1):pd 3 (pd 3 H)=0:=by
 by_contra hz
 obtain⟨x,hx⟩:=support_nonempty.mpr hz
 have h:=step_mem 3 2 (H:=H) (x:=x) hx
 have hl:=(Finset.le_sup (f:=Finsupp.weight Clipped.tag) h).trans ht
 rw[Clipped.tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at hl
 omega

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

theorem budget(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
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
local notation "pd" => MvPolynomial.pderiv (R:=Polynomial k) (σ:=Fin 4)
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
-- Fix the types of the ring operations throughout these identities.
local infixl:65 (priority := high) " + " => @HAdd.hAdd (Form k) (Form k) (Form k) _
local infixl:70 (priority := high) " * " => @HMul.hMul (Form k) (Form k) (Form k) _
local infixr:80 (priority := high) " ^ " => @HPow.hPow (Form k) ℕ (Form k) _
-- PD and PL record derivative indices from the outside in.
local notation "PD00" t:max => (pd 0 (pd 0 t))
local notation "PD000" t:max => (pd 0 (pd 0 (pd 0 t)))
local notation "PD0000" t:max => (pd 0 (pd 0 (pd 0 (pd 0 t))))
local notation "PD0001" t:max => (pd 0 (pd 0 (pd 0 (pd 1 t))))
local notation "PD0002" t:max => (pd 0 (pd 0 (pd 0 (pd 2 t))))
local notation "PD001" t:max => (pd 0 (pd 0 (pd 1 t)))
local notation "PD002" t:max => (pd 0 (pd 0 (pd 2 t)))
local notation "PD01" t:max => (pd 0 (pd 1 t))
local notation "PD11" t:max => (pd 1 (pd 1 t))
local notation "PD12" t:max => (pd 1 (pd 2 t))
local notation "PD13" t:max => (pd 1 (pd 3 t))
local notation "PD22" t:max => (pd 2 (pd 2 t))
local notation "PD3" t:max => (pd 3 t)
-- End of the local derivative notation.
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (PD3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (PD3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (PD3 F):=pderiv_comm _ _ _
private theorem kill11111111(hi:Raw.index H≤7):(PD11 (PD11 (PD11 (PD11 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi))))))) Dp)
private theorem kill1111112(hi:Raw.index H≤7):(pd 1 (PD11 (PD11 (PD12 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi)))))) Dp)
private theorem kill111122(hi:Raw.index H≤7):(PD11 (PD11 (PD22 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi))))) Dp)
private theorem kill11222(hi:Raw.index H≤7):(pd 1 (PD12 (PD22 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem kill2222(hi:Raw.index H≤7):(PD22 (PD22 H))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem kill111113(hi:Raw.index H≤7):(PD11 (PD11 (PD13 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi))))) Dp)
theorem expand0(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (T H)) =
  (1)*z^0*T (pd 1 H) +
  (1)*z^1*T (pd 0 H):=by
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (T H)) =
  (-2)*z^0*T (pd 2 H) +
  (1)*z^2*T (pd 0 H):=by
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand2(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 2 (T H)) =
  (6)*z^0*T (PD3 H) +
  (1)*z^3*T (pd 0 H):=by
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand3(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD3 (T H)) =
  (1)*z^4*T (pd 0 H):=by
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (T H)) =
  (1)*z^0*T (PD11 H) +
  (2)*z^1*T (PD01 H) +
  (1)*z^2*T (PD00 H):=by
 rw[expand0 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (T H)) =
  (-2)*z^0*T (PD12 H) +
  (-2)*z^1*T (pd 0 (pd 2 H)) +
  (1)*z^2*T (PD01 H) +
  (1)*z^3*T (PD00 H):=by
 rw[expand1 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand02(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (pd 2 (T H))) =
  (6)*z^0*T (PD13 H) +
  (6)*z^1*T (pd 0 (PD3 H)) +
  (1)*z^3*T (PD01 H) +
  (1)*z^4*T (PD00 H):=by
 rw[expand2 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand03(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD3 (T H))) =
  (1)*z^4*T (PD01 H) +
  (1)*z^5*T (PD00 H):=by
 rw[expand3 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand11(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (T H)) =
  (4)*z^0*T (PD22 H) +
  (-4)*z^2*T (pd 0 (pd 2 H)) +
  (1)*z^4*T (PD00 H):=by
 rw[expand1 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand12(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD12 (T H)) =
  (6)*z^2*T (pd 0 (PD3 H)) +
  (-2)*z^3*T (pd 0 (pd 2 H)) +
  (1)*z^5*T (PD00 H):=by
 rw[expand2 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand13(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD13 (T H)) =
  (-2)*z^4*T (pd 0 (pd 2 H)) +
  (1)*z^6*T (PD00 H):=by
 rw[expand3 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand22(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD22 (T H)) =
  (12)*z^3*T (pd 0 (PD3 H)) +
  (1)*z^6*T (PD00 H):=by
 rw[expand2 α β hi ht hm]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand23(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 2 (PD3 (T H))) =
  (6)*z^4*T (pd 0 (PD3 H)) +
  (1)*z^7*T (PD00 H):=by
 rw[expand3 α β hi ht hm]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand33(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD3 (PD3 (T H))) =
  (1)*z^8*T (PD00 H):=by
 rw[expand3 α β hi ht hm]
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand000(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (T H)) =
  (1)*z^0*T (pd 1 (PD11 H)) +
  (3)*z^1*T (pd 0 (PD11 H)) +
  (3)*z^2*T (PD001 H) +
  (1)*z^3*T (PD000 H):=by
 rw[expand00 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand001(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD001 (T H)) =
  (-2)*z^0*T (pd 1 (PD12 H)) +
  (-4)*z^1*T (pd 0 (PD12 H)) +
  (1)*z^2*T (pd 0 (PD11 H)) +
  (-2)*z^2*T (PD002 H) +
  (2)*z^3*T (PD001 H) +
  (1)*z^4*T (PD000 H):=by
 rw[expand01 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand002(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD002 (T H)) =
  (6)*z^0*T (PD11 (PD3 H)) +
  (12)*z^1*T (PD01 (PD3 H)) +
  (1)*z^3*T (pd 0 (PD11 H)) +
  (6)*z^2*T (PD00 (PD3 H)) +
  (2)*z^4*T (PD001 H) +
  (1)*z^5*T (PD000 H):=by
 rw[expand02 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand003(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD3 (T H))) =
  (1)*z^4*T (pd 0 (PD11 H)) +
  (2)*z^5*T (PD001 H) +
  (1)*z^6*T (PD000 H):=by
 rw[expand03 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand011(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD11 (T H))) =
  (4)*z^0*T (pd 1 (PD22 H)) +
  (4)*z^1*T (pd 0 (PD22 H)) +
  (-4)*z^2*T (pd 0 (PD12 H)) +
  (-4)*z^3*T (PD002 H) +
  (1)*z^4*T (PD001 H) +
  (1)*z^5*T (PD000 H):=by
 rw[expand11 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand012(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD12 (T H))) =
  (6)*z^2*T (PD01 (PD3 H)) +
  (-2)*z^3*T (pd 0 (PD12 H)) +
  (6)*z^3*T (PD00 (PD3 H)) +
  (-2)*z^4*T (PD002 H) +
  (1)*z^5*T (PD001 H) +
  (1)*z^6*T (PD000 H):=by
 rw[expand12 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand013(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD3 (T H))) =
  (-2)*z^4*T (pd 0 (PD12 H)) +
  (-2)*z^5*T (PD002 H) +
  (1)*z^6*T (PD001 H) +
  (1)*z^7*T (PD000 H):=by
 rw[expand13 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand022(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD22 (T H))) =
  (12)*z^3*T (PD01 (PD3 H)) +
  (12)*z^4*T (PD00 (PD3 H)) +
  (1)*z^6*T (PD001 H) +
  (1)*z^7*T (PD000 H):=by
 rw[expand22 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand023(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (pd 2 (PD3 (T H)))) =
  (6)*z^4*T (PD01 (PD3 H)) +
  (6)*z^5*T (PD00 (PD3 H)) +
  (1)*z^7*T (PD001 H) +
  (1)*z^8*T (PD000 H):=by
 rw[expand23 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand033(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD3 (PD3 (T H)))) =
  (1)*z^8*T (PD001 H) +
  (1)*z^9*T (PD000 H):=by
 rw[expand33 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand111(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD11 (T H))) =
  (-8)*z^0*T (pd 2 (PD22 H)) +
  (12)*z^2*T (pd 0 (PD22 H)) +
  (-6)*z^4*T (PD002 H) +
  (1)*z^6*T (PD000 H):=by
 rw[expand11 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand112(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD12 (T H))) =
  (4)*z^3*T (pd 0 (PD22 H)) +
  (6)*z^4*T (PD00 (PD3 H)) +
  (-4)*z^5*T (PD002 H) +
  (1)*z^7*T (PD000 H):=by
 rw[expand12 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand113(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (PD3 (T H))) =
  (4)*z^4*T (pd 0 (PD22 H)) +
  (-4)*z^6*T (PD002 H) +
  (1)*z^8*T (PD000 H):=by
 rw[expand13 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand122(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD22 (T H))) =
  (12)*z^5*T (PD00 (PD3 H)) +
  (-2)*z^6*T (PD002 H) +
  (1)*z^8*T (PD000 H):=by
 rw[expand22 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand123(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD12 (PD3 (T H))) =
  (6)*z^6*T (PD00 (PD3 H)) +
  (-2)*z^7*T (PD002 H) +
  (1)*z^9*T (PD000 H):=by
 rw[expand23 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand133(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD13 (PD3 (T H))) =
  (-2)*z^8*T (PD002 H) +
  (1)*z^10*T (PD000 H):=by
 rw[expand33 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand222(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 2 (PD22 (T H))) =
  (18)*z^6*T (PD00 (PD3 H)) +
  (1)*z^9*T (PD000 H):=by
 rw[expand22 α β hi ht hm]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand223(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD22 (PD3 (T H))) =
  (12)*z^7*T (PD00 (PD3 H)) +
  (1)*z^10*T (PD000 H):=by
 rw[expand23 α β hi ht hm]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0000(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD0000 (T H)) =
  (1)*z^0*T (PD11 (PD11 H)) +
  (4)*z^1*T (PD01 (PD11 H)) +
  (6)*z^2*T (PD00 (PD11 H)) +
  (4)*z^3*T (PD0001 H) +
  (1)*z^4*T (PD0000 H):=by
 rw[expand000 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0001(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD0001 (T H)) =
  (-2)*z^0*T (PD11 (PD12 H)) +
  (-6)*z^1*T (PD01 (PD12 H)) +
  (1)*z^2*T (PD01 (PD11 H)) +
  (-6)*z^2*T (PD00 (PD12 H)) +
  (3)*z^3*T (PD00 (PD11 H)) +
  (-2)*z^3*T (PD0002 H) +
  (3)*z^4*T (PD0001 H) +
  (1)*z^5*T (PD0000 H):=by
 rw[expand001 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0002(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD0002 (T H)) =
  (6)*z^0*T (PD11 (PD13 H)) +
  (18)*z^1*T (PD01 (PD13 H)) +
  (1)*z^3*T (PD01 (PD11 H)) +
  (18)*z^2*T (PD00 (PD13 H)) +
  (3)*z^4*T (PD00 (PD11 H)) +
  (6)*z^3*T (PD000 (PD3 H)) +
  (3)*z^5*T (PD0001 H) +
  (1)*z^6*T (PD0000 H):=by
 rw[expand002 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0003(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (PD3 (T H))) =
  (1)*z^4*T (PD01 (PD11 H)) +
  (3)*z^5*T (PD00 (PD11 H)) +
  (3)*z^6*T (PD0001 H) +
  (1)*z^7*T (PD0000 H):=by
 rw[expand003 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0011(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD11 (T H))) =
  (4)*z^0*T (PD11 (PD22 H)) +
  (8)*z^1*T (PD01 (PD22 H)) +
  (-4)*z^2*T (PD01 (PD12 H)) +
  (4)*z^2*T (PD00 (PD22 H)) +
  (-8)*z^3*T (PD00 (PD12 H)) +
  (1)*z^4*T (PD00 (PD11 H)) +
  (-4)*z^4*T (PD0002 H) +
  (2)*z^5*T (PD0001 H) +
  (1)*z^6*T (PD0000 H):=by
 rw[expand011 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0012(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD12 (T H))) =
  (6)*z^2*T (PD01 (PD13 H)) +
  (-2)*z^3*T (PD01 (PD12 H)) +
  (12)*z^3*T (PD00 (PD13 H)) +
  (-4)*z^4*T (PD00 (PD12 H)) +
  (1)*z^5*T (PD00 (PD11 H)) +
  (6)*z^4*T (PD000 (PD3 H)) +
  (-2)*z^5*T (PD0002 H) +
  (2)*z^6*T (PD0001 H) +
  (1)*z^7*T (PD0000 H):=by
 rw[expand012 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0013(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD13 (T H))) =
  (-2)*z^4*T (PD01 (PD12 H)) +
  (-4)*z^5*T (PD00 (PD12 H)) +
  (1)*z^6*T (PD00 (PD11 H)) +
  (-2)*z^6*T (PD0002 H) +
  (2)*z^7*T (PD0001 H) +
  (1)*z^8*T (PD0000 H):=by
 rw[expand013 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0022(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD22 (T H))) =
  (12)*z^3*T (PD01 (PD13 H)) +
  (24)*z^4*T (PD00 (PD13 H)) +
  (1)*z^6*T (PD00 (PD11 H)) +
  (12)*z^5*T (PD000 (PD3 H)) +
  (2)*z^7*T (PD0001 H) +
  (1)*z^8*T (PD0000 H):=by
 rw[expand022 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0023(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD002 (PD3 (T H))) =
  (6)*z^4*T (PD01 (PD13 H)) +
  (12)*z^5*T (PD00 (PD13 H)) +
  (1)*z^7*T (PD00 (PD11 H)) +
  (6)*z^6*T (PD000 (PD3 H)) +
  (2)*z^8*T (PD0001 H) +
  (1)*z^9*T (PD0000 H):=by
 rw[expand023 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0033(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD3 (PD3 (T H)))) =
  (1)*z^8*T (PD00 (PD11 H)) +
  (2)*z^9*T (PD0001 H) +
  (1)*z^10*T (PD0000 H):=by
 rw[expand033 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0111(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD11 (T H))) =
  (-8)*z^0*T (PD12 (PD22 H)) +
  (-8)*z^1*T (pd 0 (pd 2 (PD22 H))) +
  (12)*z^2*T (PD01 (PD22 H)) +
  (12)*z^3*T (PD00 (PD22 H)) +
  (-6)*z^4*T (PD00 (PD12 H)) +
  (-6)*z^5*T (PD0002 H) +
  (1)*z^6*T (PD0001 H) +
  (1)*z^7*T (PD0000 H):=by
 rw[expand111 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0112(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD12 (T H))) =
  (4)*z^3*T (PD01 (PD22 H)) +
  (4)*z^4*T (PD00 (PD22 H)) +
  (6)*z^4*T (PD00 (PD13 H)) +
  (-4)*z^5*T (PD00 (PD12 H)) +
  (6)*z^5*T (PD000 (PD3 H)) +
  (-4)*z^6*T (PD0002 H) +
  (1)*z^7*T (PD0001 H) +
  (1)*z^8*T (PD0000 H):=by
 rw[expand112 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0113(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD13 (T H))) =
  (4)*z^4*T (PD01 (PD22 H)) +
  (4)*z^5*T (PD00 (PD22 H)) +
  (-4)*z^6*T (PD00 (PD12 H)) +
  (-4)*z^7*T (PD0002 H) +
  (1)*z^8*T (PD0001 H) +
  (1)*z^9*T (PD0000 H):=by
 rw[expand113 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0122(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD22 (T H))) =
  (12)*z^5*T (PD00 (PD13 H)) +
  (-2)*z^6*T (PD00 (PD12 H)) +
  (12)*z^6*T (PD000 (PD3 H)) +
  (-2)*z^7*T (PD0002 H) +
  (1)*z^8*T (PD0001 H) +
  (1)*z^9*T (PD0000 H):=by
 rw[expand122 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0123(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD12 (PD3 (T H)))) =
  (6)*z^6*T (PD00 (PD13 H)) +
  (-2)*z^7*T (PD00 (PD12 H)) +
  (6)*z^7*T (PD000 (PD3 H)) +
  (-2)*z^8*T (PD0002 H) +
  (1)*z^9*T (PD0001 H) +
  (1)*z^10*T (PD0000 H):=by
 rw[expand123 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0133(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD3 (PD3 (T H)))) =
  (-2)*z^8*T (PD00 (PD12 H)) +
  (-2)*z^9*T (PD0002 H) +
  (1)*z^10*T (PD0001 H) +
  (1)*z^11*T (PD0000 H):=by
 rw[expand133 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0222(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (pd 2 (PD22 (T H)))) =
  (18)*z^6*T (PD00 (PD13 H)) +
  (18)*z^7*T (PD000 (PD3 H)) +
  (1)*z^9*T (PD0001 H) +
  (1)*z^10*T (PD0000 H):=by
 rw[expand222 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand0223(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD22 (PD3 (T H)))) =
  (12)*z^7*T (PD00 (PD13 H)) +
  (12)*z^8*T (PD000 (PD3 H)) +
  (1)*z^10*T (PD0001 H) +
  (1)*z^11*T (PD0000 H):=by
 rw[expand223 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1111(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (PD11 (T H))) =
  (-32)*z^2*T (pd 0 (pd 2 (PD22 H))) +
  (24)*z^4*T (PD00 (PD22 H)) +
  (-8)*z^6*T (PD0002 H) +
  (1)*z^8*T (PD0000 H):=by
 rw[expand111 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1112(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (PD12 (T H))) =
  (-8)*z^3*T (pd 0 (pd 2 (PD22 H))) +
  (12)*z^5*T (PD00 (PD22 H)) +
  (6)*z^6*T (PD000 (PD3 H)) +
  (-6)*z^7*T (PD0002 H) +
  (1)*z^9*T (PD0000 H):=by
 rw[expand112 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1113(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (PD13 (T H))) =
  (-8)*z^4*T (pd 0 (pd 2 (PD22 H))) +
  (12)*z^6*T (PD00 (PD22 H)) +
  (-6)*z^8*T (PD0002 H) +
  (1)*z^10*T (PD0000 H):=by
 rw[expand113 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1122(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (PD22 (T H))) =
  (4)*z^6*T (PD00 (PD22 H)) +
  (12)*z^7*T (PD000 (PD3 H)) +
  (-4)*z^8*T (PD0002 H) +
  (1)*z^10*T (PD0000 H):=by
 rw[expand122 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1123(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD12 (PD3 (T H)))) =
  (4)*z^7*T (PD00 (PD22 H)) +
  (6)*z^8*T (PD000 (PD3 H)) +
  (-4)*z^9*T (PD0002 H) +
  (1)*z^11*T (PD0000 H):=by
 rw[expand123 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand1222(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD12 (PD22 (T H))) =
  (18)*z^8*T (PD000 (PD3 H)) +
  (-2)*z^9*T (PD0002 H) +
  (1)*z^11*T (PD0000 H):=by
 rw[expand222 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00000(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD000 (T H))) =
  (1)*z^0*T (pd 1 (PD11 (PD11 H))) +
  (5)*z^1*T (pd 0 (PD11 (PD11 H))) +
  (10)*z^2*T (PD001 (PD11 H)) +
  (10)*z^3*T (PD000 (PD11 H)) +
  (5)*z^4*T (PD00 (PD001 H)) +
  (1)*z^5*T (PD00 (PD000 H)):=by
 rw[expand0000 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00001(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD001 (T H))) =
  (-2)*z^0*T (pd 1 (PD11 (PD12 H))) +
  (-8)*z^1*T (pd 0 (PD11 (PD12 H))) +
  (1)*z^2*T (pd 0 (PD11 (PD11 H))) +
  (-12)*z^2*T (PD001 (PD12 H)) +
  (4)*z^3*T (PD001 (PD11 H)) +
  (-8)*z^3*T (PD000 (PD12 H)) +
  (6)*z^4*T (PD000 (PD11 H)) +
  (-2)*z^4*T (PD00 (PD002 H)) +
  (4)*z^5*T (PD00 (PD001 H)) +
  (1)*z^6*T (PD00 (PD000 H)):=by
 rw[expand0001 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00002(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD002 (T H))) =
  (6)*z^0*T (PD11 (PD11 (PD3 H))) +
  (24)*z^1*T (PD01 (PD11 (PD3 H))) +
  (1)*z^3*T (pd 0 (PD11 (PD11 H))) +
  (36)*z^2*T (PD001 (PD13 H)) +
  (4)*z^4*T (PD001 (PD11 H)) +
  (24)*z^3*T (PD000 (PD13 H)) +
  (6)*z^5*T (PD000 (PD11 H)) +
  (6)*z^4*T (PD0000 (PD3 H)) +
  (4)*z^6*T (PD00 (PD001 H)) +
  (1)*z^7*T (PD00 (PD000 H)):=by
 rw[expand0002 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00003(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD0000 (PD3 (T H))) =
  (1)*z^4*T (pd 0 (PD11 (PD11 H))) +
  (4)*z^5*T (PD001 (PD11 H)) +
  (6)*z^6*T (PD000 (PD11 H)) +
  (4)*z^7*T (PD00 (PD001 H)) +
  (1)*z^8*T (PD00 (PD000 H)):=by
 rw[expand0003 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00011(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (PD11 (T H))) =
  (4)*z^0*T (pd 1 (PD11 (PD22 H))) +
  (12)*z^1*T (pd 0 (PD11 (PD22 H))) +
  (-4)*z^2*T (pd 0 (PD11 (PD12 H))) +
  (12)*z^2*T (PD001 (PD22 H)) +
  (-12)*z^3*T (PD001 (PD12 H)) +
  (1)*z^4*T (PD001 (PD11 H)) +
  (4)*z^3*T (PD000 (PD22 H)) +
  (-12)*z^4*T (PD000 (PD12 H)) +
  (3)*z^5*T (PD000 (PD11 H)) +
  (-4)*z^5*T (PD00 (PD002 H)) +
  (3)*z^6*T (PD00 (PD001 H)) +
  (1)*z^7*T (PD00 (PD000 H)):=by
 rw[expand0011 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00012(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (PD12 (T H))) =
  (6)*z^2*T (PD01 (PD11 (PD3 H))) +
  (-2)*z^3*T (pd 0 (PD11 (PD12 H))) +
  (18)*z^3*T (PD001 (PD13 H)) +
  (-6)*z^4*T (PD001 (PD12 H)) +
  (1)*z^5*T (PD001 (PD11 H)) +
  (18)*z^4*T (PD000 (PD13 H)) +
  (-6)*z^5*T (PD000 (PD12 H)) +
  (3)*z^6*T (PD000 (PD11 H)) +
  (6)*z^5*T (PD0000 (PD3 H)) +
  (-2)*z^6*T (PD00 (PD002 H)) +
  (3)*z^7*T (PD00 (PD001 H)) +
  (1)*z^8*T (PD00 (PD000 H)):=by
 rw[expand0012 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00013(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (PD13 (T H))) =
  (-2)*z^4*T (pd 0 (PD11 (PD12 H))) +
  (-6)*z^5*T (PD001 (PD12 H)) +
  (1)*z^6*T (PD001 (PD11 H)) +
  (-6)*z^6*T (PD000 (PD12 H)) +
  (3)*z^7*T (PD000 (PD11 H)) +
  (-2)*z^7*T (PD00 (PD002 H)) +
  (3)*z^8*T (PD00 (PD001 H)) +
  (1)*z^9*T (PD00 (PD000 H)):=by
 rw[expand0013 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00022(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (PD22 (T H))) =
  (12)*z^3*T (PD01 (PD11 (PD3 H))) +
  (36)*z^4*T (PD001 (PD13 H)) +
  (1)*z^6*T (PD001 (PD11 H)) +
  (36)*z^5*T (PD000 (PD13 H)) +
  (3)*z^7*T (PD000 (PD11 H)) +
  (12)*z^6*T (PD0000 (PD3 H)) +
  (3)*z^8*T (PD00 (PD001 H)) +
  (1)*z^9*T (PD00 (PD000 H)):=by
 rw[expand0022 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00023(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD0002 (PD3 (T H))) =
  (6)*z^4*T (PD01 (PD11 (PD3 H))) +
  (18)*z^5*T (PD001 (PD13 H)) +
  (1)*z^7*T (PD001 (PD11 H)) +
  (18)*z^6*T (PD000 (PD13 H)) +
  (3)*z^8*T (PD000 (PD11 H)) +
  (6)*z^7*T (PD0000 (PD3 H)) +
  (3)*z^9*T (PD00 (PD001 H)) +
  (1)*z^10*T (PD00 (PD000 H)):=by
 rw[expand0023 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00033(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD000 (PD3 (PD3 (T H)))) =
  (1)*z^8*T (PD001 (PD11 H)) +
  (3)*z^9*T (PD000 (PD11 H)) +
  (3)*z^10*T (PD00 (PD001 H)) +
  (1)*z^11*T (PD00 (PD000 H)):=by
 rw[expand0033 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00111(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD001 (PD11 (T H))) =
  (-16)*z^1*T (pd 0 (PD12 (PD22 H))) +
  (12)*z^2*T (pd 0 (PD11 (PD22 H))) +
  (-8)*z^2*T (PD002 (PD22 H)) +
  (24)*z^3*T (PD001 (PD22 H)) +
  (-6)*z^4*T (PD001 (PD12 H)) +
  (12)*z^4*T (PD000 (PD22 H)) +
  (-12)*z^5*T (PD000 (PD12 H)) +
  (1)*z^6*T (PD000 (PD11 H)) +
  (-6)*z^6*T (PD00 (PD002 H)) +
  (2)*z^7*T (PD00 (PD001 H)) +
  (1)*z^8*T (PD00 (PD000 H)):=by
 rw[expand0111 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00112(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD001 (PD12 (T H))) =
  (4)*z^3*T (pd 0 (PD11 (PD22 H))) +
  (8)*z^4*T (PD001 (PD22 H)) +
  (6)*z^4*T (PD001 (PD13 H)) +
  (-4)*z^5*T (PD001 (PD12 H)) +
  (4)*z^5*T (PD000 (PD22 H)) +
  (12)*z^5*T (PD000 (PD13 H)) +
  (-8)*z^6*T (PD000 (PD12 H)) +
  (1)*z^7*T (PD000 (PD11 H)) +
  (6)*z^6*T (PD0000 (PD3 H)) +
  (-4)*z^7*T (PD00 (PD002 H)) +
  (2)*z^8*T (PD00 (PD001 H)) +
  (1)*z^9*T (PD00 (PD000 H)):=by
 rw[expand0112 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00113(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD001 (PD13 (T H))) =
  (4)*z^4*T (pd 0 (PD11 (PD22 H))) +
  (8)*z^5*T (PD001 (PD22 H)) +
  (-4)*z^6*T (PD001 (PD12 H)) +
  (4)*z^6*T (PD000 (PD22 H)) +
  (-8)*z^7*T (PD000 (PD12 H)) +
  (1)*z^8*T (PD000 (PD11 H)) +
  (-4)*z^8*T (PD00 (PD002 H)) +
  (2)*z^9*T (PD00 (PD001 H)) +
  (1)*z^10*T (PD00 (PD000 H)):=by
 rw[expand0113 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00122(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD001 (PD22 (T H))) =
  (12)*z^5*T (PD001 (PD13 H)) +
  (-2)*z^6*T (PD001 (PD12 H)) +
  (24)*z^6*T (PD000 (PD13 H)) +
  (-4)*z^7*T (PD000 (PD12 H)) +
  (1)*z^8*T (PD000 (PD11 H)) +
  (12)*z^7*T (PD0000 (PD3 H)) +
  (-2)*z^8*T (PD00 (PD002 H)) +
  (2)*z^9*T (PD00 (PD001 H)) +
  (1)*z^10*T (PD00 (PD000 H)):=by
 rw[expand0122 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00123(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD12 (PD3 (T H)))) =
  (6)*z^6*T (PD001 (PD13 H)) +
  (-2)*z^7*T (PD001 (PD12 H)) +
  (12)*z^7*T (PD000 (PD13 H)) +
  (-4)*z^8*T (PD000 (PD12 H)) +
  (1)*z^9*T (PD000 (PD11 H)) +
  (6)*z^8*T (PD0000 (PD3 H)) +
  (-2)*z^9*T (PD00 (PD002 H)) +
  (2)*z^10*T (PD00 (PD001 H)) +
  (1)*z^11*T (PD00 (PD000 H)):=by
 rw[expand0123 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00133(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD13 (PD3 (T H)))) =
  (-2)*z^8*T (PD001 (PD12 H)) +
  (-4)*z^9*T (PD000 (PD12 H)) +
  (1)*z^10*T (PD000 (PD11 H)) +
  (-2)*z^10*T (PD00 (PD002 H)) +
  (2)*z^11*T (PD00 (PD001 H)) +
  (1)*z^12*T (PD00 (PD000 H)):=by
 rw[expand0133 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00222(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD002 (PD22 (T H))) =
  (18)*z^6*T (PD001 (PD13 H)) +
  (36)*z^7*T (PD000 (PD13 H)) +
  (1)*z^9*T (PD000 (PD11 H)) +
  (18)*z^8*T (PD0000 (PD3 H)) +
  (2)*z^10*T (PD00 (PD001 H)) +
  (1)*z^11*T (PD00 (PD000 H)):=by
 rw[expand0222 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand00223(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD00 (PD22 (PD3 (T H)))) =
  (12)*z^7*T (PD001 (PD13 H)) +
  (24)*z^8*T (PD000 (PD13 H)) +
  (1)*z^10*T (PD000 (PD11 H)) +
  (12)*z^9*T (PD0000 (PD3 H)) +
  (2)*z^11*T (PD00 (PD001 H)) +
  (1)*z^12*T (PD00 (PD000 H)):=by
 rw[expand0223 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01111(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD11 (PD11 (T H)))) =
  (-32)*z^2*T (pd 0 (PD12 (PD22 H))) +
  (-32)*z^3*T (PD002 (PD22 H)) +
  (24)*z^4*T (PD001 (PD22 H)) +
  (24)*z^5*T (PD000 (PD22 H)) +
  (-8)*z^6*T (PD000 (PD12 H)) +
  (-8)*z^7*T (PD00 (PD002 H)) +
  (1)*z^8*T (PD00 (PD001 H)) +
  (1)*z^9*T (PD00 (PD000 H)):=by
 rw[expand1111 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01112(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD11 (PD12 (T H)))) =
  (-8)*z^3*T (pd 0 (PD12 (PD22 H))) +
  (-8)*z^4*T (PD002 (PD22 H)) +
  (12)*z^5*T (PD001 (PD22 H)) +
  (12)*z^6*T (PD000 (PD22 H)) +
  (6)*z^6*T (PD000 (PD13 H)) +
  (-6)*z^7*T (PD000 (PD12 H)) +
  (6)*z^7*T (PD0000 (PD3 H)) +
  (-6)*z^8*T (PD00 (PD002 H)) +
  (1)*z^9*T (PD00 (PD001 H)) +
  (1)*z^10*T (PD00 (PD000 H)):=by
 rw[expand1112 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01113(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD11 (PD3 (T H)))) =
  (-8)*z^4*T (pd 0 (PD12 (PD22 H))) +
  (-8)*z^5*T (PD002 (PD22 H)) +
  (12)*z^6*T (PD001 (PD22 H)) +
  (12)*z^7*T (PD000 (PD22 H)) +
  (-6)*z^8*T (PD000 (PD12 H)) +
  (-6)*z^9*T (PD00 (PD002 H)) +
  (1)*z^10*T (PD00 (PD001 H)) +
  (1)*z^11*T (PD00 (PD000 H)):=by
 rw[expand1113 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01122(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD11 (PD22 (T H)))) =
  (4)*z^6*T (PD001 (PD22 H)) +
  (4)*z^7*T (PD000 (PD22 H)) +
  (12)*z^7*T (PD000 (PD13 H)) +
  (-4)*z^8*T (PD000 (PD12 H)) +
  (12)*z^8*T (PD0000 (PD3 H)) +
  (-4)*z^9*T (PD00 (PD002 H)) +
  (1)*z^10*T (PD00 (PD001 H)) +
  (1)*z^11*T (PD00 (PD000 H)):=by
 rw[expand1122 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01123(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD01 (PD12 (PD3 (T H)))) =
  (4)*z^7*T (PD001 (PD22 H)) +
  (4)*z^8*T (PD000 (PD22 H)) +
  (6)*z^8*T (PD000 (PD13 H)) +
  (-4)*z^9*T (PD000 (PD12 H)) +
  (6)*z^9*T (PD0000 (PD3 H)) +
  (-4)*z^10*T (PD00 (PD002 H)) +
  (1)*z^11*T (PD00 (PD001 H)) +
  (1)*z^12*T (PD00 (PD000 H)):=by
 rw[expand1123 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand01222(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 0 (PD12 (PD22 (T H)))) =
  (18)*z^8*T (PD000 (PD13 H)) +
  (-2)*z^9*T (PD000 (PD12 H)) +
  (18)*z^9*T (PD0000 (PD3 H)) +
  (-2)*z^10*T (PD00 (PD002 H)) +
  (1)*z^11*T (PD00 (PD001 H)) +
  (1)*z^12*T (PD00 (PD000 H)):=by
 rw[expand1222 α β hi ht hm]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand11111(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD11 (PD11 (T H)))) =
  (-80)*z^4*T (PD002 (PD22 H)) +
  (40)*z^6*T (PD000 (PD22 H)) +
  (-10)*z^8*T (PD00 (PD002 H)) +
  (1)*z^10*T (PD00 (PD000 H)):=by
 rw[expand1111 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand11112(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD11 (PD12 (T H)))) =
  (-32)*z^5*T (PD002 (PD22 H)) +
  (24)*z^7*T (PD000 (PD22 H)) +
  (6)*z^8*T (PD0000 (PD3 H)) +
  (-8)*z^9*T (PD00 (PD002 H)) +
  (1)*z^11*T (PD00 (PD000 H)):=by
 rw[expand1112 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand11113(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (PD11 (PD11 (PD3 (T H)))) =
  (-32)*z^6*T (PD002 (PD22 H)) +
  (24)*z^8*T (PD000 (PD22 H)) +
  (-8)*z^10*T (PD00 (PD002 H)) +
  (1)*z^12*T (PD00 (PD000 H)):=by
 rw[expand1113 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1

theorem expand11122(hi:Raw.index H≤7)(ht:pd 3 (PD3 H)=0)(hm:pd 2 (PD3 H)=0):
  (pd 1 (PD11 (PD22 (T H)))) =
  (-8)*z^6*T (PD002 (PD22 H)) +
  (12)*z^8*T (PD000 (PD22 H)) +
  (12)*z^9*T (PD0000 (PD3 H)) +
  (-6)*z^10*T (PD00 (PD002 H)) +
  (1)*z^12*T (PD00 (PD000 H)):=by
 rw[expand1122 α β hi ht hm]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,kill11111111 hi,kill1111112 hi,kill111122 hi,kill11222 hi,kill2222 hi,kill111113 hi,ht,hm]
 all_goals ring1


end Seven
end Triple
end Aster71.Contact
end
