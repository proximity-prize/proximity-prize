import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.Arc024
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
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
set_option Elab.async false
set_option linter.all false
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
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho (by decide))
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
  naP7,naS9,naT0,zero3 2 2 3 ho (by decide),map_zero,iter_null]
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
 apply strip_unit (small_unit (n:=126) (by decide) (by decide))
 refine⟨5*B-9*G,?_⟩
 apply mul_left_cancel₀ (lineX_ne α)
 linear_combination 5*hB-9*hG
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
end Triple
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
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
 refine lift_dvd (β:=β) hi hd (by decide) ?_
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
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
namespace LowRows
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) Dp)
private theorem die111112(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) Dp)
private theorem die11122(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die11113(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) Dp)
private theorem die1123(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) Dp)
private theorem die223(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) Dp)
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => pd 0 x
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D00" x:max => pd 0 (D0 x)
local notation "D01" x:max => pd 0 (D1 x)
local notation "D02" x:max => pd 0 (D2 x)
local notation "D03" x:max => pd 0 (D3 x)
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D33" x:max => pd 3 (D3 x)
local notation "D000" x:max => pd 0 (D00 x)
local notation "D001" x:max => pd 0 (D01 x)
local notation "D002" x:max => pd 0 (D02 x)
local notation "D003" x:max => pd 0 (D03 x)
local notation "D011" x:max => pd 0 (D11 x)
local notation "D012" x:max => pd 0 (D12 x)
local notation "D013" x:max => pd 0 (D13 x)
local notation "D022" x:max => pd 0 (D22 x)
local notation "D023" x:max => pd 0 (D23 x)
local notation "D033" x:max => pd 0 (D33 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D133" x:max => pd 1 (D33 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D223" x:max => pd 2 (D23 x)
local notation "D0000" x:max => pd 0 (D000 x)
local notation "D0001" x:max => pd 0 (D001 x)
local notation "D0002" x:max => pd 0 (D002 x)
local notation "D0003" x:max => pd 0 (D003 x)
local notation "D0011" x:max => pd 0 (D011 x)
local notation "D0012" x:max => pd 0 (D012 x)
local notation "D0013" x:max => pd 0 (D013 x)
local notation "D0022" x:max => pd 0 (D022 x)
local notation "D0023" x:max => pd 0 (D023 x)
local notation "D0033" x:max => pd 0 (D033 x)
local notation "D0111" x:max => pd 0 (D111 x)
local notation "D0112" x:max => pd 0 (D112 x)
local notation "D0113" x:max => pd 0 (D113 x)
local notation "D0122" x:max => pd 0 (D122 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0133" x:max => pd 0 (D133 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D0223" x:max => pd 0 (D223 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D1123" x:max => pd 1 (D123 x)
local notation "D1222" x:max => pd 1 (D222 x)
local notation "D00000" x:max => pd 0 (D0000 x)
local notation "D00001" x:max => pd 0 (D0001 x)
local notation "D00002" x:max => pd 0 (D0002 x)
local notation "D00003" x:max => pd 0 (D0003 x)
local notation "D00011" x:max => pd 0 (D0011 x)
local notation "D00012" x:max => pd 0 (D0012 x)
local notation "D00013" x:max => pd 0 (D0013 x)
local notation "D00022" x:max => pd 0 (D0022 x)
local notation "D00023" x:max => pd 0 (D0023 x)
local notation "D00033" x:max => pd 0 (D0033 x)
local notation "D00111" x:max => pd 0 (D0111 x)
local notation "D00112" x:max => pd 0 (D0112 x)
local notation "D00113" x:max => pd 0 (D0113 x)
local notation "D00122" x:max => pd 0 (D0122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01111" x:max => pd 0 (D1111 x)
local notation "D01112" x:max => pd 0 (D1112 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "P0" x:max => partial_local 0 x
local notation "P1" x:max => partial_local 1 x
local notation "P2" x:max => partial_local 2 x
local notation "P3" x:max => partial_local 3 x
local notation "P00" x:max => partial_local 0 (P0 x)
local notation "P01" x:max => partial_local 0 (P1 x)
local notation "P02" x:max => partial_local 0 (P2 x)
local notation "P03" x:max => partial_local 0 (P3 x)
local notation "P11" x:max => partial_local 1 (P1 x)
local notation "P12" x:max => partial_local 1 (P2 x)
local notation "P13" x:max => partial_local 1 (P3 x)
local notation "P22" x:max => partial_local 2 (P2 x)
local notation "P23" x:max => partial_local 2 (P3 x)
local notation "P33" x:max => partial_local 3 (P3 x)
local notation "P000" x:max => partial_local 0 (P00 x)
local notation "P001" x:max => partial_local 0 (P01 x)
local notation "P002" x:max => partial_local 0 (P02 x)
local notation "P003" x:max => partial_local 0 (P03 x)
local notation "P011" x:max => partial_local 0 (P11 x)
local notation "P012" x:max => partial_local 0 (P12 x)
local notation "P013" x:max => partial_local 0 (P13 x)
local notation "P022" x:max => partial_local 0 (P22 x)
local notation "P023" x:max => partial_local 0 (P23 x)
local notation "P033" x:max => partial_local 0 (P33 x)
local notation "P111" x:max => partial_local 1 (P11 x)
local notation "P112" x:max => partial_local 1 (P12 x)
local notation "P113" x:max => partial_local 1 (P13 x)
local notation "P122" x:max => partial_local 1 (P22 x)
local notation "P123" x:max => partial_local 1 (P23 x)
local notation "P133" x:max => partial_local 1 (P33 x)
local notation "P222" x:max => partial_local 2 (P22 x)
local notation "P223" x:max => partial_local 2 (P23 x)
local notation "P0000" x:max => partial_local 0 (P000 x)
local notation "P0001" x:max => partial_local 0 (P001 x)
local notation "P0002" x:max => partial_local 0 (P002 x)
local notation "P0003" x:max => partial_local 0 (P003 x)
local notation "P0011" x:max => partial_local 0 (P011 x)
local notation "P0012" x:max => partial_local 0 (P012 x)
local notation "P0013" x:max => partial_local 0 (P013 x)
local notation "P0022" x:max => partial_local 0 (P022 x)
local notation "P0023" x:max => partial_local 0 (P023 x)
local notation "P0033" x:max => partial_local 0 (P033 x)
local notation "P0111" x:max => partial_local 0 (P111 x)
local notation "P0112" x:max => partial_local 0 (P112 x)
local notation "P0113" x:max => partial_local 0 (P113 x)
local notation "P0122" x:max => partial_local 0 (P122 x)
local notation "P0123" x:max => partial_local 0 (P123 x)
local notation "P0133" x:max => partial_local 0 (P133 x)
local notation "P0222" x:max => partial_local 0 (P222 x)
local notation "P0223" x:max => partial_local 0 (P223 x)
local notation "P1111" x:max => partial_local 1 (P111 x)
local notation "P1112" x:max => partial_local 1 (P112 x)
local notation "P1113" x:max => partial_local 1 (P113 x)
local notation "P1122" x:max => partial_local 1 (P122 x)
local notation "P1123" x:max => partial_local 1 (P123 x)
local notation "P1222" x:max => partial_local 1 (P222 x)
local notation "P00000" x:max => partial_local 0 (P0000 x)
local notation "P00001" x:max => partial_local 0 (P0001 x)
local notation "P00002" x:max => partial_local 0 (P0002 x)
local notation "P00003" x:max => partial_local 0 (P0003 x)
local notation "P00011" x:max => partial_local 0 (P0011 x)
local notation "P00012" x:max => partial_local 0 (P0012 x)
local notation "P00013" x:max => partial_local 0 (P0013 x)
local notation "P00022" x:max => partial_local 0 (P0022 x)
local notation "P00023" x:max => partial_local 0 (P0023 x)
local notation "P00033" x:max => partial_local 0 (P0033 x)
local notation "P00111" x:max => partial_local 0 (P0111 x)
local notation "P00112" x:max => partial_local 0 (P0112 x)
local notation "P00113" x:max => partial_local 0 (P0113 x)
local notation "P00122" x:max => partial_local 0 (P0122 x)
local notation "P00123" x:max => partial_local 0 (P0123 x)
local notation "P00222" x:max => partial_local 0 (P0222 x)
local notation "P01111" x:max => partial_local 0 (P1111 x)
local notation "P01112" x:max => partial_local 0 (P1112 x)
local notation "P01113" x:max => partial_local 0 (P1113 x)
local notation "P11111" x:max => partial_local 1 (P1111 x)
local notation "P11112" x:max => partial_local 1 (P1112 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _
private theorem ex3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D3 (T H)) =
  (1)*z^4*T (D0 H):=by
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D2 (T H)) =
  (1)*z^3*T (D0 H)+(6)*T (D3 H):=by
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1 (T H)) =
  (1)*z^2*T (D0 H)+(-2)*T (D2 H):=by
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex03(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D03 (T H)) =
  (1)*z^5*T (D00 H)+(1)*z^4*T (D01 H):=by
 rw[ex3 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex33(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D33 (T H)) =
  (1)*z^8*T (D00 H):=by
 rw[ex3 α β hi ht]
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex02(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D02 (T H)) =
  (1)*z^4*T (D00 H)+(1)*z^3*T (D01 H) +
  (6)*z^1*T (D03 H)+(6)*T (D13 H):=by
 rw[ex2 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex23(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D23 (T H)) =
  (1)*z^7*T (D00 H)+(6)*z^4*T (D03 H):=by
 rw[ex3 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex22(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D22 (T H)) =
  (1)*z^6*T (D00 H)+(12)*z^3*T (D03 H):=by
 rw[ex2 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
 all_goals ring1
private theorem ex01(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01 (T H)) =
  (1)*z^3*T (D00 H)+(1)*z^2*T (D01 H) +
  (-2)*z^1*T (D02 H)+(-2)*T (D12 H):=by
 rw[ex1 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex13(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D13 (T H)) =
  (1)*z^6*T (D00 H)+(-2)*z^4*T (D02 H):=by
 rw[ex3 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex12(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D12 (T H)) =
  (1)*z^5*T (D00 H)+(-2)*z^3*T (D02 H) +
  (6)*z^2*T (D03 H)+(-12)*T (D23 H):=by
 rw[ex2 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex11(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11 (T H)) =
  (1)*z^4*T (D00 H)+(-4)*z^2*T (D02 H) +
  (4)*T (D22 H):=by
 rw[ex1 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex003(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D003 (T H)) =
  (1)*z^6*T (D000 H)+(2)*z^5*T (D001 H) +
  (1)*z^4*T (D011 H):=by
 rw[ex03 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex033(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D033 (T H)) =
  (1)*z^9*T (D000 H)+(1)*z^8*T (D001 H):=by
 rw[ex33 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex002(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D002 (T H)) =
  (1)*z^5*T (D000 H)+(2)*z^4*T (D001 H) +
  (1)*z^3*T (D011 H)+(6)*z^2*T (D003 H) +
  (12)*z^1*T (D013 H)+(6)*T (D113 H):=by
 rw[ex02 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex023(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D023 (T H)) =
  (1)*z^8*T (D000 H)+(1)*z^7*T (D001 H) +
  (6)*z^5*T (D003 H)+(6)*z^4*T (D013 H):=by
 rw[ex23 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex223(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D223 (T H)) =
  (1)*z^10*T (D000 H)+(12)*z^7*T (D003 H):=by
 rw[ex23 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
 all_goals ring1
private theorem ex222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D222 (T H)) =
  (1)*z^9*T (D000 H)+(18)*z^6*T (D003 H):=by
 rw[ex22 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
 all_goals ring1
private theorem ex001(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D001 (T H)) =
  (1)*z^4*T (D000 H)+(2)*z^3*T (D001 H) +
  (1)*z^2*T (D011 H)+(-2)*z^2*T (D002 H) +
  (-4)*z^1*T (D012 H)+(-2)*T (D112 H):=by
 rw[ex01 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex013(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D013 (T H)) =
  (1)*z^7*T (D000 H)+(1)*z^6*T (D001 H) +
  (-2)*z^5*T (D002 H)+(-2)*z^4*T (D012 H):=by
 rw[ex13 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex133(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D133 (T H)) =
  (1)*z^10*T (D000 H)+(-2)*z^8*T (D002 H):=by
 rw[ex33 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex012(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D012 (T H)) =
  (1)*z^6*T (D000 H)+(1)*z^5*T (D001 H) +
  (-2)*z^4*T (D002 H)+(-2)*z^3*T (D012 H) +
  (6)*z^3*T (D003 H)+(6)*z^2*T (D013 H) +
  (-12)*z^1*T (D023 H)+(-12)*T (D123 H):=by
 rw[ex12 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D123 (T H)) =
  (1)*z^9*T (D000 H)+(-2)*z^7*T (D002 H) +
  (6)*z^6*T (D003 H)+(-12)*z^4*T (D023 H):=by
 rw[ex23 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D122 (T H)) =
  (1)*z^8*T (D000 H)+(-2)*z^6*T (D002 H) +
  (12)*z^5*T (D003 H)+(-24)*z^3*T (D023 H):=by
 rw[ex22 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex011(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D011 (T H)) =
  (1)*z^5*T (D000 H)+(1)*z^4*T (D001 H) +
  (-4)*z^3*T (D002 H)+(-4)*z^2*T (D012 H) +
  (4)*z^1*T (D022 H)+(4)*T (D122 H):=by
 rw[ex11 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D113 (T H)) =
  (1)*z^8*T (D000 H)+(-4)*z^6*T (D002 H) +
  (4)*z^4*T (D022 H):=by
 rw[ex13 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D112 (T H)) =
  (1)*z^7*T (D000 H)+(-4)*z^5*T (D002 H) +
  (4)*z^3*T (D022 H)+(6)*z^4*T (D003 H) +
  (-24)*z^2*T (D023 H):=by
 rw[ex12 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem ex111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D111 (T H)) =
  (1)*z^6*T (D000 H)+(-6)*z^4*T (D002 H) +
  (12)*z^2*T (D022 H)+(-8)*T (D222 H):=by
 rw[ex11 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0003(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0003 (T H)) =
  (1)*z^7*T (D0000 H)+(3)*z^6*T (D0001 H) +
  (3)*z^5*T (D0011 H)+(1)*z^4*T (D0111 H):=by
 rw[ex003 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0033(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0033 (T H)) =
  (1)*z^10*T (D0000 H)+(2)*z^9*T (D0001 H) +
  (1)*z^8*T (D0011 H):=by
 rw[ex033 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0002(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0002 (T H)) =
  (1)*z^6*T (D0000 H)+(3)*z^5*T (D0001 H) +
  (3)*z^4*T (D0011 H)+(1)*z^3*T (D0111 H) +
  (6)*z^3*T (D0003 H)+(18)*z^2*T (D0013 H) +
  (18)*z^1*T (D0113 H)+(6)*T (D1113 H):=by
 rw[ex002 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0023(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0023 (T H)) =
  (1)*z^9*T (D0000 H)+(2)*z^8*T (D0001 H) +
  (1)*z^7*T (D0011 H)+(6)*z^6*T (D0003 H) +
  (12)*z^5*T (D0013 H)+(6)*z^4*T (D0113 H):=by
 rw[ex023 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0222 (T H)) =
  (1)*z^10*T (D0000 H)+(1)*z^9*T (D0001 H) +
  (18)*z^7*T (D0003 H)+(18)*z^6*T (D0013 H):=by
 rw[ex222 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0001(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0001 (T H)) =
  (1)*z^5*T (D0000 H)+(3)*z^4*T (D0001 H) +
  (3)*z^3*T (D0011 H)+(1)*z^2*T (D0111 H) +
  (-2)*z^3*T (D0002 H)+(-6)*z^2*T (D0012 H) +
  (-6)*z^1*T (D0112 H)+(-2)*T (D1112 H):=by
 rw[ex001 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0013(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0013 (T H)) =
  (1)*z^8*T (D0000 H)+(2)*z^7*T (D0001 H) +
  (1)*z^6*T (D0011 H)+(-2)*z^6*T (D0002 H) +
  (-4)*z^5*T (D0012 H)+(-2)*z^4*T (D0112 H):=by
 rw[ex013 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0123 (T H)) =
  (1)*z^10*T (D0000 H)+(1)*z^9*T (D0001 H) +
  (-2)*z^8*T (D0002 H)+(-2)*z^7*T (D0012 H) +
  (6)*z^7*T (D0003 H)+(6)*z^6*T (D0013 H) +
  (-12)*z^5*T (D0023 H)+(-12)*z^4*T (D0123 H):=by
 rw[ex123 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0122 (T H)) =
  (1)*z^9*T (D0000 H)+(1)*z^8*T (D0001 H) +
  (-2)*z^7*T (D0002 H)+(-2)*z^6*T (D0012 H) +
  (12)*z^6*T (D0003 H)+(12)*z^5*T (D0013 H) +
  (-24)*z^4*T (D0023 H)+(-24)*z^3*T (D0123 H):=by
 rw[ex122 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0011(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0011 (T H)) =
  (1)*z^6*T (D0000 H)+(2)*z^5*T (D0001 H) +
  (1)*z^4*T (D0011 H)+(-4)*z^4*T (D0002 H) +
  (-8)*z^3*T (D0012 H)+(-4)*z^2*T (D0112 H) +
  (4)*z^2*T (D0022 H)+(8)*z^1*T (D0122 H) +
  (4)*T (D1122 H):=by
 rw[ex011 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0113 (T H)) =
  (1)*z^9*T (D0000 H)+(1)*z^8*T (D0001 H) +
  (-4)*z^7*T (D0002 H)+(-4)*z^6*T (D0012 H) +
  (4)*z^5*T (D0022 H)+(4)*z^4*T (D0122 H):=by
 rw[ex113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0112 (T H)) =
  (1)*z^8*T (D0000 H)+(1)*z^7*T (D0001 H) +
  (-4)*z^6*T (D0002 H)+(-4)*z^5*T (D0012 H) +
  (4)*z^4*T (D0022 H)+(4)*z^3*T (D0122 H) +
  (6)*z^5*T (D0003 H)+(6)*z^4*T (D0013 H) +
  (-24)*z^3*T (D0023 H)+(-24)*z^2*T (D0123 H):=by
 rw[ex112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0111 (T H)) =
  (1)*z^7*T (D0000 H)+(1)*z^6*T (D0001 H) +
  (-6)*z^5*T (D0002 H)+(-6)*z^4*T (D0012 H) +
  (12)*z^3*T (D0022 H)+(12)*z^2*T (D0122 H) +
  (-8)*z^1*T (D0222 H):=by
 rw[ex111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex1113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1113 (T H)) =
  (1)*z^10*T (D0000 H)+(-6)*z^8*T (D0002 H) +
  (12)*z^6*T (D0022 H)+(-8)*z^4*T (D0222 H):=by
 rw[ex113 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex1112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1112 (T H)) =
  (1)*z^9*T (D0000 H)+(-6)*z^7*T (D0002 H) +
  (12)*z^5*T (D0022 H)+(-8)*z^3*T (D0222 H) +
  (6)*z^6*T (D0003 H)+(-36)*z^4*T (D0023 H):=by
 rw[ex112 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem ex1111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1111 (T H)) =
  (1)*z^8*T (D0000 H)+(-8)*z^6*T (D0002 H) +
  (24)*z^4*T (D0022 H)+(-32)*z^2*T (D0222 H):=by
 rw[ex111 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem ex00003(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00003 (T H)) =
  (1)*z^8*T (D00000 H)+(4)*z^7*T (D00001 H) +
  (6)*z^6*T (D00011 H)+(4)*z^5*T (D00111 H) +
  (1)*z^4*T (D01111 H):=by
 rw[ex0003 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00033(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00033 (T H)) =
  (1)*z^11*T (D00000 H)+(3)*z^10*T (D00001 H) +
  (3)*z^9*T (D00011 H)+(1)*z^8*T (D00111 H):=by
 rw[ex0033 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00002(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00002 (T H)) =
  (1)*z^7*T (D00000 H)+(4)*z^6*T (D00001 H) +
  (6)*z^5*T (D00011 H)+(4)*z^4*T (D00111 H) +
  (1)*z^3*T (D01111 H)+(6)*z^4*T (D00003 H) +
  (24)*z^3*T (D00013 H)+(36)*z^2*T (D00113 H) +
  (24)*z^1*T (D01113 H):=by
 rw[ex0002 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem ex00023(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00023 (T H)) =
  (1)*z^10*T (D00000 H)+(3)*z^9*T (D00001 H) +
  (3)*z^8*T (D00011 H)+(1)*z^7*T (D00111 H) +
  (6)*z^7*T (D00003 H)+(18)*z^6*T (D00013 H) +
  (18)*z^5*T (D00113 H)+(6)*z^4*T (D01113 H):=by
 rw[ex0023 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00222 (T H)) =
  (1)*z^11*T (D00000 H)+(2)*z^10*T (D00001 H) +
  (1)*z^9*T (D00011 H)+(18)*z^8*T (D00003 H) +
  (36)*z^7*T (D00013 H)+(18)*z^6*T (D00113 H):=by
 rw[ex0222 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00001(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00001 (T H)) =
  (1)*z^6*T (D00000 H)+(4)*z^5*T (D00001 H) +
  (6)*z^4*T (D00011 H)+(4)*z^3*T (D00111 H) +
  (1)*z^2*T (D01111 H)+(-2)*z^4*T (D00002 H) +
  (-8)*z^3*T (D00012 H)+(-12)*z^2*T (D00112 H) +
  (-8)*z^1*T (D01112 H)+(-2)*T (D11112 H):=by
 rw[ex0001 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00013(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00013 (T H)) =
  (1)*z^9*T (D00000 H)+(3)*z^8*T (D00001 H) +
  (3)*z^7*T (D00011 H)+(1)*z^6*T (D00111 H) +
  (-2)*z^7*T (D00002 H)+(-6)*z^6*T (D00012 H) +
  (-6)*z^5*T (D00112 H)+(-2)*z^4*T (D01112 H):=by
 rw[ex0013 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00123 (T H)) =
  (1)*z^11*T (D00000 H)+(2)*z^10*T (D00001 H) +
  (1)*z^9*T (D00011 H)+(-2)*z^9*T (D00002 H) +
  (-4)*z^8*T (D00012 H)+(-2)*z^7*T (D00112 H) +
  (6)*z^8*T (D00003 H)+(12)*z^7*T (D00013 H) +
  (6)*z^6*T (D00113 H)+(-12)*z^6*T (D00023 H) +
  (-24)*z^5*T (D00123 H):=by
 rw[ex0123 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00122 (T H)) =
  (1)*z^10*T (D00000 H)+(2)*z^9*T (D00001 H) +
  (1)*z^8*T (D00011 H)+(-2)*z^8*T (D00002 H) +
  (-4)*z^7*T (D00012 H)+(-2)*z^6*T (D00112 H) +
  (12)*z^7*T (D00003 H)+(24)*z^6*T (D00013 H) +
  (12)*z^5*T (D00113 H)+(-24)*z^5*T (D00023 H) +
  (-48)*z^4*T (D00123 H):=by
 rw[ex0122 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00011(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00011 (T H)) =
  (1)*z^7*T (D00000 H)+(3)*z^6*T (D00001 H) +
  (3)*z^5*T (D00011 H)+(1)*z^4*T (D00111 H) +
  (-4)*z^5*T (D00002 H)+(-12)*z^4*T (D00012 H) +
  (-12)*z^3*T (D00112 H)+(-4)*z^2*T (D01112 H) +
  (4)*z^3*T (D00022 H)+(12)*z^2*T (D00122 H) +
  (12)*z^1*T (D01122 H):=by
 rw[ex0011 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem ex00113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00113 (T H)) =
  (1)*z^10*T (D00000 H)+(2)*z^9*T (D00001 H) +
  (1)*z^8*T (D00011 H)+(-4)*z^8*T (D00002 H) +
  (-8)*z^7*T (D00012 H)+(-4)*z^6*T (D00112 H) +
  (4)*z^6*T (D00022 H)+(8)*z^5*T (D00122 H) +
  (4)*z^4*T (D01122 H):=by
 rw[ex0113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00112 (T H)) =
  (1)*z^9*T (D00000 H)+(2)*z^8*T (D00001 H) +
  (1)*z^7*T (D00011 H)+(-4)*z^7*T (D00002 H) +
  (-8)*z^6*T (D00012 H)+(-4)*z^5*T (D00112 H) +
  (4)*z^5*T (D00022 H)+(8)*z^4*T (D00122 H) +
  (4)*z^3*T (D01122 H)+(6)*z^6*T (D00003 H) +
  (12)*z^5*T (D00013 H)+(6)*z^4*T (D00113 H) +
  (-24)*z^4*T (D00023 H)+(-48)*z^3*T (D00123 H):=by
 rw[ex0112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00111 (T H)) =
  (1)*z^8*T (D00000 H)+(2)*z^7*T (D00001 H) +
  (1)*z^6*T (D00011 H)+(-6)*z^6*T (D00002 H) +
  (-12)*z^5*T (D00012 H)+(-6)*z^4*T (D00112 H) +
  (12)*z^4*T (D00022 H)+(24)*z^3*T (D00122 H) +
  (12)*z^2*T (D01122 H)+(-8)*z^2*T (D00222 H):=by
 rw[ex0111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex01113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01113 (T H)) =
  (1)*z^11*T (D00000 H)+(1)*z^10*T (D00001 H) +
  (-6)*z^9*T (D00002 H)+(-6)*z^8*T (D00012 H) +
  (12)*z^7*T (D00022 H)+(12)*z^6*T (D00122 H) +
  (-8)*z^5*T (D00222 H):=by
 rw[ex1113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex01112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01112 (T H)) =
  (1)*z^10*T (D00000 H)+(1)*z^9*T (D00001 H) +
  (-6)*z^8*T (D00002 H)+(-6)*z^7*T (D00012 H) +
  (12)*z^6*T (D00022 H)+(12)*z^5*T (D00122 H) +
  (-8)*z^4*T (D00222 H)+(6)*z^7*T (D00003 H) +
  (6)*z^6*T (D00013 H)+(-36)*z^5*T (D00023 H) +
  (-36)*z^4*T (D00123 H):=by
 rw[ex1112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex01111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01111 (T H)) =
  (1)*z^9*T (D00000 H)+(1)*z^8*T (D00001 H) +
  (-8)*z^7*T (D00002 H)+(-8)*z^6*T (D00012 H) +
  (24)*z^5*T (D00022 H)+(24)*z^4*T (D00122 H) +
  (-32)*z^3*T (D00222 H):=by
 rw[ex1111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex11112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11112 (T H)) =
  (1)*z^11*T (D00000 H)+(-8)*z^9*T (D00002 H) +
  (24)*z^7*T (D00022 H)+(-32)*z^5*T (D00222 H) +
  (6)*z^8*T (D00003 H)+(-48)*z^6*T (D00023 H):=by
 rw[ex1112 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi,die223 hi]
 all_goals ring1
private theorem ex11111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11111 (T H)) =
  (1)*z^10*T (D00000 H)+(-10)*z^8*T (D00002 H) +
  (40)*z^6*T (D00022 H)+(-80)*z^4*T (D00222 H):=by
 rw[ex1111 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
theorem np9n(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^4*T (D222 H)) =
  ((-1)*z^4)*(D111 (T H))+((3)*z^2)*(D113 (T H))+((-3)*z^0)*(D133 (T H))+z^10*((1)*z^0*T (D000 H)):=by
  rw[ex111 α β hi ht,ex113 α β hi ht,ex133 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P111 h₀) <+|> Rr (P113 h₀) <+|> Rr (P133 h₀) <+|> Ll 10
theorem np9m(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (D123 H)) =
  ((-2)*z^4)*(D012 (T H))+((2)*z^3)*(D013 (T H))+((2)*z^2)*(D023 (T H))+((-2)*z^1)*(D033 (T H))+((2)*z^1)*(D123 (T H))+((-2)*z^0)*(D133 (T H))+((-1)*z^0)*(D223 (T H))+z^10*((1)*z^0*T (D000 H)):=by
  rw[ex012 α β hi ht,ex013 α β hi ht,ex023 α β hi ht,ex033 α β hi ht,ex123 α β hi ht,ex133 α β hi ht,ex223 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P012 h₀) <+|> Rr (P013 h₀) <+|> Rr (P023 h₀) <+|> Rr (P033 h₀) <+|> Rr (P123 h₀) <+|> Rr (P133 h₀) <+|> Rr (P223 h₀) <+|> Ll 10
theorem np9l(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D11112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=10) Dp Dp)
 have eq:(10:Form k)*(z^5*T (D11112 H)) =
  ((-5)*z^5)*(D00001 (T H))+((5)*z^3)*(D00003 (T H))+((10)*z^4)*(D00011 (T H))+((-10)*z^0)*(D00033 (T H))+((-10)*z^3)*(D00111 (T H))+((30)*z^2)*(D00112 (T H))+((-30)*z^1)*(D00113 (T H))+((-60)*z^1)*(D00122 (T H))+((60)*z^0)*(D00123 (T H))+((10)*z^0)*(D00222 (T H))+((5)*z^2)*(D01111 (T H))+((-1)*z^1)*(D11111 (T H))+z^10*((-4)*z^1*T (D00000 H)+(-5)*z^0*T (D00001 H)):=by
  rw[ex00001 α β hi ht,ex00003 α β hi ht,ex00011 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex11111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00001 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P11111 h₀) <+|> Ll 10
theorem nes1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^5*T (D01122 H)) =
  ((6)*z^4)*(D00011 (T H))+((-12)*z^2)*(D00013 (T H))+((6)*z^0)*(D00033 (T H))+((-8)*z^3)*(D00111 (T H))+((-12)*z^2)*(D00112 (T H))+((24)*z^1)*(D00113 (T H))+((24)*z^1)*(D00122 (T H))+((-24)*z^0)*(D00123 (T H))+((-4)*z^0)*(D00222 (T H))+((3)*z^2)*(D01111 (T H))+((-4)*z^0)*(D01113 (T H))+z^10*((1)*z^1*T (D00000 H)+(1)*z^0*T (D00001 H)):=by
  rw[ex00011 α β hi ht,ex00013 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex01113 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01113 h₀) <+|> Ll 10
theorem ner9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^5*T (D00222 H)) =
  ((-1)*z^3)*(D00111 (T H))+((3)*z^2)*(D00112 (T H))+((-3)*z^1)*(D00122 (T H))+((1)*z^0)*(D00222 (T H)):=by
  rw[ex00111 α β hi ht,ex00112 α β hi ht,ex00122 α β hi ht,ex00222 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00222 h₀)
theorem nes0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^5*T (D01113 H)) =
  ((5)*z^4)*(D00002 (T H))+((-5)*z^3)*(D00003 (T H))+((-30)*z^4)*(D00011 (T H))+((60)*z^2)*(D00013 (T H))+((-30)*z^0)*(D00033 (T H))+((60)*z^3)*(D00111 (T H))+((60)*z^2)*(D00112 (T H))+((-150)*z^1)*(D00113 (T H))+((-180)*z^1)*(D00122 (T H))+((180)*z^0)*(D00123 (T H))+((30)*z^0)*(D00222 (T H))+((-45)*z^2)*(D01111 (T H))+((40)*z^1)*(D01112 (T H))+((20)*z^0)*(D01113 (T H))+((12)*z^1)*(D11111 (T H))+((-15)*z^0)*(D11112 (T H))+z^10*((-12)*z^1*T (D00000 H)+(-15)*z^0*T (D00001 H)):=by
  rw[ex00002 α β hi ht,ex00003 α β hi ht,ex00011 α β hi ht,ex00013 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex01112 α β hi ht,ex01113 α β hi ht,ex11111 α β hi ht,ex11112 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10
theorem ner8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply cancel_line (m:=min m 10) (w:=5)
 apply strip_unit (small_unit (n:=240) Dp Dp)
 have eq:(240:Form k)*(z^5*T (D00123 H)) =
  ((-5)*z^4)*(D00002 (T H))+((5)*z^3)*(D00003 (T H))+((-10)*z^4)*(D00011 (T H))+((20)*z^2)*(D00013 (T H))+((20)*z^1)*(D00023 (T H))+((-30)*z^0)*(D00033 (T H))+((20)*z^3)*(D00111 (T H))+((20)*z^2)*(D00112 (T H))+((-50)*z^1)*(D00113 (T H))+((-80)*z^1)*(D00122 (T H))+((80)*z^0)*(D00123 (T H))+((10)*z^0)*(D00222 (T H))+((-15)*z^2)*(D01111 (T H))+((20)*z^1)*(D01112 (T H))+((4)*z^1)*(D11111 (T H))+((-5)*z^0)*(D11112 (T H))+z^10*((-4)*z^1*T (D00000 H)+(-5)*z^0*T (D00001 H)):=by
  rw[ex00002 α β hi ht,ex00003 α β hi ht,ex00011 α β hi ht,ex00013 α β hi ht,ex00023 α β hi ht,ex00033 α β hi ht,ex00111 α β hi ht,ex00112 α β hi ht,ex00113 α β hi ht,ex00122 α β hi ht,ex00123 α β hi ht,ex00222 α β hi ht,ex01111 α β hi ht,ex01112 α β hi ht,ex11111 α β hi ht,ex11112 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10
end LowRows
end Triple
end Aster71.Contact
end
end SlopeRows
end
