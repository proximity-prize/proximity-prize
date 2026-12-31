import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.BevelSelectD
import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.MidLiftFour
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.SevenFlow0
import ProximityPrize.SubmissionLower.Slateord7_13
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section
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
 have s1_2:Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+2):=back2_1 (r:=2) (n:=(n+2)) s11_ s1_0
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
  shift20,shift30,shift32,zero4 2 2 2 2 ho Dp Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+(-4)*lineX α^2*e02+4*lineX α^2*e22





end Triple
end Aster71.Contact
end
end
end
end
end
section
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
  (M-2)*178305+3*(131071+D.natDegree) ≤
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
 have hsum:(M-2)*178305≤(∑i∈J,(M-μ i)) + ∑i∈J,(min (μ i) 8-2):=by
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
  (M:ℕ)(hm:7≤M)(hu':M≤8)(hb:H.totalDegree≤M+2)(hd₀:620<D.natDegree):
  (if M=7 then 1286601 else 1447372) ≤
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
 have hsum:2*262144+(M-4)*178305≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then M-4 else (0:ℕ))=(M-4)*178305:=by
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
  (M-κ)*178305+(M-κ-n)*83839+b*(131071+D.natDegree) ≤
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
 have hsum:(M-κ)*178305+(M-κ-n)*83839≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178305:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178305+(M-κ-n)*83839=(M-κ-n)*262144+min (M-κ) n*178305 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _

end Aster71.Swell
end
end SpotBalance
end

/- Univariate polynomial inequalities for Odd107 -/
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]
/-- Additive orders on the nonzero polynomials. -/
structure Weight(k:Type) [Field k] where
 cost:k[X]→ℤ
 mul:∀{u v},u≠0→v≠0→cost (u*v)=cost u+cost v
 sub:∀{u v},u≠0→v≠0→u-v≠0→min (cost u) (cost v)≤cost (u-v)
namespace Weight
variable(w:Weight k)
theorem sum_bound{ι:Type}(s:Finset ι)(f:ι→k[X])(b:ℤ)
  (h:∀i∈s,f i≠0→ b≤w.cost (f i))
  (hne: ∑i∈s,f i≠0):b≤w.cost (∑i∈s,f i):=by
 have hneg (u:k[X]) (hu:u≠0):w.cost (-u)=w.cost u:=by
  have ht:=w.mul (neg_ne_zero.mpr hu) (neg_ne_zero.mpr hu)
  rw[neg_mul_neg,w.mul hu hu] at ht
  omega
 induction s using Finset.induction_on with
 | empty=>simp at hne
 | @insert i s hi ih=>
  rw[sum_insert hi] at hne ⊢
  by_cases hf:f i=0
  · rw[hf,zero_add] at hne ⊢
    exact ih (fun j hj=>h j (mem_insert_of_mem hj)) hne
  have hu:=h i (mem_insert_self ..) hf
  by_cases hs:(∑j∈s,f j)=0
  · rwa[hs,add_zero]
  have hv:=ih (fun j hj=>h j (mem_insert_of_mem hj)) hs
  have h':=w.sub hf (neg_ne_zero.mpr hs) (by rwa[sub_neg_eq_add])
  rw[hneg _ hs,sub_neg_eq_add] at h'
  exact(le_min hu hv).trans h'

def val(s:ℤ)(P:k[X][X])(i:ℕ):=w.cost (P.coeff i)+s*i

def least(s:ℤ)(P:k[X][X]):ℤ:=
 if h:P.support.Nonempty then P.support.inf' h (w.val s P) else 0

theorem lower{P:k[X][X]}{i:ℕ}(s:ℤ)(hi:P.coeff i≠0):
  w.least s P≤w.val s P i:=by
 have hh:i∈P.support:=mem_support_iff.mpr hi
 rw[least,dif_pos (show P.support.Nonempty from ⟨i,hh⟩)]
 exact Finset.inf'_le _ hh

theorem best{P:k[X][X]}(s:ℤ)(hp:P≠0):
  ∃i,P.coeff i≠0∧w.val s P i=w.least s P ∧
   ∀j,P.coeff j≠0→w.val s P j=w.least s P→i≤j:=by
 have hn:P.support.Nonempty:=⟨P.natDegree,mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp)⟩
 obtain⟨j,hj,hb⟩:=P.support.exists_min_image (w.val s P) hn
 have he:w.val s P j=w.least s P:=by
  apply le_antisymm _ (w.lower _ (mem_support_iff.mp hj))
  rw[least,dif_pos hn]
  exact Finset.le_inf' hn _ hb
 let t:=P.support.filter (fun i=>w.val s P i=w.least s P)
 have ht:t.Nonempty:=⟨j,mem_filter.mpr ⟨hj,he⟩⟩
 have:=mem_filter.mp (t.min'_mem ht)
 exact⟨t.min' ht,mem_support_iff.mp this.1,this.2,
   fun i hi he=>Finset.min'_le _ _ (mem_filter.mpr ⟨mem_support_iff.mpr hi,he⟩)⟩

theorem least_mul{P Q:k[X][X]}(s:ℤ)(hp:P≠0)(hq:Q≠0):
  w.least s (P*Q)=w.least s P+w.least s Q:=by
 let f:=fun x:ℕ×ℕ=>P.coeff x.1*Q.coeff x.2
 have eq {m:ℕ} (x:ℕ×ℕ) (hx:x∈antidiagonal m) (h:f x≠0):
   w.cost (f x)+s*m=w.val s P x.1+w.val s Q x.2:=by
  rw[←mem_antidiagonal.mp hx]
  simp only[f,val,w.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),Nat.cast_add,mul_add]
  ring
 apply le_antisymm
 · obtain⟨i,hi,hei,hpi⟩:=w.best s hp
   obtain⟨j,hj,hej,hqj⟩:=w.best s hq
   let t:=(antidiagonal (i+j)).erase (i,j)
   let b:=w.least s P+w.least s Q-s*(i+j:ℕ)
   have hcost (x:ℕ×ℕ) (hx:x∈t) (h:f x≠0):b+1≤w.cost (f x):=by
    obtain⟨hne,hm⟩:=mem_erase.mp hx
    have ha:=eq x hm h
    have hz:=mem_antidiagonal.mp hm
    have hu:=left_ne_zero_of_mul h
    have hv:=right_ne_zero_of_mul h
    change P.coeff x.1≠0 at hu
    change Q.coeff x.2≠0 at hv
    have hw:=w.lower s hu
    have hy:=w.lower s hv
    by_contra hh
    have h₁:=hpi _ hu (by unfold b at hh;omega)
    have h₂:=hqj _ hv (by unfold b at hh;omega)
    exact hne (Prod.ext (by omega) (by omega))
   have hmain:f (i,j)≠0:=mul_ne_zero hi hj
   have hm:(i,j)∈antidiagonal (i+j):=mem_antidiagonal.mpr rfl
   have he:w.cost (f (i,j))=b:=by
    have ha:=eq _ hm hmain
    dsimp only at ha
    unfold b
    omega
   have hdiff:(P*Q).coeff (i+j)-(∑x∈t,f x)=f (i,j):=by
    rw[coeff_mul]
    change ∑x∈antidiagonal (i+j),f x - ∑x∈(antidiagonal (i+j)).erase (i,j),f x=_
    rw[sum_erase_eq_sub hm,sub_sub_cancel]
   have hc:(P*Q).coeff (i+j)≠0∧w.cost ((P*Q).coeff (i+j))≤b:=by
    by_cases hsum:(∑x∈t,f x)=0
    · rw[hsum,sub_zero] at hdiff
      exact hdiff.symm ▸ ⟨hmain,he.le⟩
    have hb:=w.sum_bound t f _ hcost hsum
    have hne:(P*Q).coeff (i+j)≠0:=by
     intro hz
     rw[hz,zero_sub] at hdiff
     have h₁:=w.mul hmain hmain
     rw[←hdiff,neg_mul_neg,w.mul hsum hsum] at h₁
     rw[←hdiff] at he
     omega
    have hs:=w.sub hne hsum (by rwa[hdiff])
    rw[hdiff,he] at hs
    exact⟨hne,by omega⟩
   apply(w.lower s hc.1).trans
   unfold val
   unfold b at hc
   omega
 obtain⟨m,hm,he,_⟩:=w.best s (mul_ne_zero hp hq)
 rw[←he,val]
 apply sub_le_iff_le_add.mp
 rw[coeff_mul] at hm ⊢
 apply w.sum_bound (antidiagonal m) f _ _ hm
 intro x hx h
 have hv:=eq x hx h
 have ha:=w.lower s (P:=P) (i:=x.1) (left_ne_zero_of_mul h)
 have hb:=w.lower s (P:=Q) (i:=x.2) (right_ne_zero_of_mul h)
 omega
end Weight

def heightWeight(k:Type)[Field k]:Weight k where
 cost:=fun p=> -((p.natDegree:ℕ):ℤ)
 mul:=fun hu hv=>by simp[natDegree_mul hu hv,add_comm]
 sub:=fun {u v} _ _ _=>by have:=natDegree_sub_le u v;omega

def placeWeight(α:k)(e:ℕ):Weight k where
 cost:=fun p=>(e:ℤ)*rootMultiplicity α p
 mul:=fun hu hv=>by rw[rootMultiplicity_mul (mul_ne_zero hu hv),Nat.cast_add,mul_add]
 sub:=fun {u v} hu hv h=>by
  let n:=min (rootMultiplicity α u) (rootMultiplicity α v)
  have hn:n≤rootMultiplicity α (u-v):=(le_rootMultiplicity_iff h).mpr
   (dvd_sub ((le_rootMultiplicity_iff hu).mp (min_le_left ..)) ((le_rootMultiplicity_iff hv).mp (min_le_right ..)))
  exact_mod_cast (show min (e*rootMultiplicity α u) (e*rootMultiplicity α v)≤e*rootMultiplicity α (u-v)
   by
    rcases le_total (rootMultiplicity α u) (rootMultiplicity α v) with hx|hx
    · exact(min_le_left ..).trans (Nat.mul_le_mul_left _ ((min_eq_left hx).ge.trans hn))
    exact(min_le_right ..).trans (Nat.mul_le_mul_left _ ((min_eq_right hx).ge.trans hn)))

end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d e s i:ℕ}{F G:k[X][X]}{α β:k}
def height(d:ℕ)(F:k[X][X]):ℕ:=
 (-(heightWeight k).least (-(d:ℤ)) F).toNat

def tag(α β:k)(e s:ℕ)(F:k[X][X]):ℕ:=
 ((placeWeight α e).least s (taylor (C β) F)).toNat

theorem height_lower(hi:F.coeff i≠0)(d:ℕ):
  (F.coeff i).natDegree+d*i≤height d F:=by
 have h:=(heightWeight k).lower (-(d:ℤ)) hi
 change -↑(F.coeff i).natDegree + -(d:ℤ)*i≥_ at h
 unfold height
 rw[neg_mul] at h
 zify
 omega

theorem height_upper(hf:F≠0){n:ℕ}
  (h:∀i,F.coeff i≠0→(F.coeff i).natDegree+d*i≤n):height d F≤n:=by
 obtain⟨i,hi,he,_⟩:=(heightWeight k).best (-(d:ℤ)) hf
 have:=h i hi
 change -↑(F.coeff i).natDegree + -(d:ℤ)*i=_ at he
 unfold height
 rw[neg_mul] at he
 zify at this
 omega

theorem height_least_le(d:ℕ)(hf:F≠0):(heightWeight k).least (-(d:ℤ)) F≤0:=by
 have h:=(heightWeight k).lower (i:=F.natDegree) (-(d:ℤ)) (leadingCoeff_ne_zero.mpr hf)
 refine h.trans ?_
 change -↑(F.coeff F.natDegree).natDegree + -(d:ℤ)*↑F.natDegree≤0
 rw[neg_mul]
 have:(0:ℤ)≤d*(F.natDegree:ℤ):=by positivity
 omega

theorem height_mul(d:ℕ)(hf:F≠0)(hg:G≠0):
  height d (F*G)=height d F+height d G:=by
 have:=height_least_le d hf
 have:=height_least_le d hg
 unfold height
 rw[Weight.least_mul _ _ hf hg]
 omega

theorem height_floor(d:ℕ)(hf:F≠0):d*F.natDegree≤height d F:=
 (Nat.le_add_left ..).trans (height_lower (i:=F.natDegree) (leadingCoeff_ne_zero.mpr hf) d)

theorem tag_best(α β:k)(e s:ℕ)(hf:F≠0):
  ∃i,(taylor (C β) F).coeff i≠0 ∧
   e*rootMultiplicity α ((taylor (C β) F).coeff i)+s*i=tag α β e s F:=by
 obtain⟨i,hi,he,_⟩:=(placeWeight α e).best s (mt (taylor_eq_zero (C β) _).mp hf:taylor (C β) F≠0)
 refine⟨i,hi,?_⟩
 unfold tag
 rw[←he]
 change _=((e:ℤ)*rootMultiplicity α ((taylor (C β) F).coeff i)+s*(i:ℤ)).toNat
 rw[←Nat.cast_mul, ←Nat.cast_mul, ←Nat.cast_add,Int.toNat_natCast]

theorem tag_upper(α:k)(e s:ℕ)(hi:(taylor (C β) F).coeff i≠0):
  tag α β e s F≤e*rootMultiplicity α ((taylor (C β) F).coeff i)+s*i:=by
 have h:=(placeWeight α e).lower (s:ℤ) hi
 change _≤(e:ℤ)*rootMultiplicity α ((taylor (C β) F).coeff i)+s*(i:ℤ) at h
 unfold tag
 zify
 have:(0:ℤ)≤(e:ℤ)*rootMultiplicity α ((taylor (C β) F).coeff i)+s*(i:ℤ):=by positivity
 omega

theorem tag_nonneg(α β:k)(e s:ℕ)(hf:F≠0):
  0≤(placeWeight α e).least s (taylor (C β) F):=by
 obtain⟨i,_,he,_⟩:=(placeWeight α e).best s (mt (taylor_eq_zero (C β) _).mp hf:taylor (C β) F≠0)
 rw[←he]
 change 0≤(e:ℤ)*rootMultiplicity α ((taylor (C β) F).coeff i)+s*(i:ℤ)
 positivity

theorem tag_mul(α β:k)(e s:ℕ)(hf:F≠0)(hg:G≠0):
  tag α β e s (F*G)=tag α β e s F+tag α β e s G:=by
 have:=tag_nonneg α β e s hf
 have:=tag_nonneg α β e s hg
 unfold tag
 rw[taylor_mul,Weight.least_mul _ _ (mt (taylor_eq_zero (C β) _).mp hf) (mt (taylor_eq_zero (C β) _).mp hg)]
 omega

theorem tag_C(α β:k)(e s:ℕ){R:k[X]}(hr:R≠0):
  tag α β e s (C R)=e*rootMultiplicity α R:=by
 obtain⟨i,hi,he⟩:=tag_best α β e s (C_ne_zero.mpr hr)
 rw[taylor_C,coeff_C] at hi he
 split at hi
 · subst i
   simpa using he.symm
 exact False.elim (hi rfl)

theorem height_C(d:ℕ){R:k[X]}(hr:R≠0):height d (C R)=R.natDegree:=by
 have hl:=height_lower (i:=0) (F:=C R) (by simpa using hr) d
 simp at hl
 apply le_antisymm _ hl
 refine height_upper (C_ne_zero.mpr hr) fun i hi=> ?_
 rw[coeff_C] at hi ⊢
 split at hi
 · subst i
   simp
 exact False.elim (hi rfl)

theorem tag_bound(α β:k)(e s:ℕ)(h:F.IsPrimitive):
  tag α β e s F≤ s*F.natDegree:=by
 have hx:∃j, ¬ (Polynomial.X-C α)∣(taylor (C β) F).coeff j:=by
  by_contra! he
  have hdiv:C (Polynomial.X-C α)∣taylor (C β) F:=(C_dvd_iff_dvd_coeff _ _).mpr he
  obtain⟨H,hH⟩:=hdiv
  have h':=congrArg (taylor (-(C β))) hH
  rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at h'
  have hh:=h _ ⟨_,h'⟩
  exact not_isUnit_X_sub_C α hh
 obtain⟨j,hj⟩:=hx
 have hne:(taylor (C β) F).coeff j≠0:=by intro h;exact hj (h ▸ dvd_zero _)
 have hr:rootMultiplicity α ((taylor (C β) F).coeff j)=0:=by
  by_contra hh
  exact hj (by simpa using (le_rootMultiplicity_iff hne).mp (show 1≤_ from Nat.pos_of_ne_zero hh))
 have hu:=tag_upper α e s hne
 have hm:=le_natDegree_of_ne_zero hne
 rw[natDegree_taylor] at hm
 rw[hr,mul_zero,zero_add] at hu
 exact hu.trans (Nat.mul_le_mul_left _ hm)

theorem profile(α β:k)(hf:F≠0):
  let a:=tag α β 1 1 F
  let q:=tag α β 2 1 F
  let p:=tag α β 3 2 F
  a≤q∧q≤2*a∧3*q≤2*p∧p≤3*a∧p≤2*q∧p≥a+q:=by
 dsimp only
 obtain⟨i,hi,h₁⟩:=tag_best α β 1 1 hf
 obtain⟨j,hj,h₂⟩:=tag_best α β 2 1 hf
 obtain⟨l,hl,h₃⟩:=tag_best α β 3 2 hf
 have:=tag_upper α 1 1 hj
 have:=tag_upper α 2 1 hi
 have:=tag_upper α 2 1 hl
 have:=tag_upper α 3 2 hi
 have:=tag_upper α 3 2 hj
 have:=tag_upper α 1 1 hl
 omega

end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{a q p i j n r:ℕ}{F:k[X][X]}{α β:k}
def envelope(a q p i:ℕ):=max (6*a-6*i) (max (3*q-3*i) (2*p-4*i))

theorem envelope_midstep(a q p i:ℕ):
  2*envelope a q p (i+1)≤envelope a q p i+envelope a q p (i+2):=by
 obtain h|h|h:envelope a q p (i+1)=6*a-6*(i+1) ∨
          envelope a q p (i+1)=3*q-3*(i+1) ∨
          envelope a q p (i+1)=2*p-4*(i+1):=by unfold envelope;omega
 · have h₁:6*a-6*i≤envelope a q p i:=le_max_left .. 
   have h₂:6*a-6*(i+2)≤envelope a q p (i+2):=le_max_left ..
   omega
 · have h₁:3*q-3*i≤envelope a q p i:=(le_max_left ..).trans (le_max_right ..)
   have h₂:3*q-3*(i+2)≤envelope a q p (i+2):=(le_max_left ..).trans (le_max_right ..)
   omega
 have h₁:2*p-4*i≤envelope a q p i:=(le_max_right ..).trans (le_max_right ..)
 have h₂:2*p-4*(i+2)≤envelope a q p (i+2):=(le_max_right ..).trans (le_max_right ..)
 omega

theorem convex_step{v:ℕ→ℕ}(h:∀i,2*v (i+1)≤v i+v (i+2))
  (hij:i≤j):v (i+1)+v j≤v i+v (j+1):=by
 induction j,hij using Nat.le_induction with
 | base=>omega
 | succ j hj ih=>have ht:=h j;rw[show j+2=j+1+1 by rfl] at ht;omega

theorem convex_mid_left{v:ℕ→ℕ}(h:∀i,2*v (i+1)≤v i+v (i+2))
  (i j:ℕ)(hij:i≤j):v ((i+j)/2)+v ((i+j+1)/2)≤v i+v j:=by
 by_cases he:j≤ i+1
 · rw[show(i+j)/2=i by omega,show(i+j+1)/2=j by omega]
 have hn:=convex_mid_left h (i+1) (j-1) (by omega)
 have hx:=convex_step h (i:=i) (j:=j-1) (by omega)
 rw[show i+1+(j-1)=i+j by omega] at hn
 rw[show j-1+1=j by omega] at hx
 omega
termination_by j

def row(v:ℕ→ℕ)(i:ℕ):=v ((i+1)/2)+v ((i+2)/2)
def col(v:ℕ→ℕ)(n:ℕ)(j:Fin (n+1+n)):ℕ:=
 j.addCases (fun t=>v t.val) (fun t=>v (t.val+1))

theorem midpoint_bound(h:i+j=n+1):row (envelope a q p) n≤envelope a q p i+envelope a q p j:=by
 unfold row
 rw[show n+2=i+j+1 by omega,←h]
 rcases le_total i j with hij|hji
 · exact convex_mid_left (envelope_midstep a q p) i j hij
 rw[Nat.add_comm i j,Nat.add_comm (envelope _ _ _ i)]
 exact convex_mid_left (envelope_midstep a q p) j i hji

def area(v:ℕ→ℕ)(n:ℕ):= ∑j∈range n,v (j+1)

theorem area_step(v:ℕ→ℕ)(n:ℕ):area v (n+1)=area v n+v (n+1):=by
 simp[area,sum_range_succ]

theorem row_sum(v:ℕ→ℕ)(n:ℕ):
  ∑i∈range (n+1+n),row v i=v 0+4*area v n+v (n+1):=by
 induction n with
 | zero=>simp[area,row]
 | succ n ih=>
  rw[show n+1+1+(n+1)=n+1+n+1+1 by omega,sum_range_succ,sum_range_succ,ih,area_step]
  unfold row
  rw[show(n+1+n+1)/2=n+1 by omega,show(n+1+n+2)/2=n+1 by omega,
    show(n+1+n+1+2)/2=n+1+1 by omega]
  omega

theorem col_sum(v:ℕ→ℕ)(n:ℕ):
  ∑j,col v n j=v 0+2*area v n:=by
 rw[Fin.sum_univ_add]
 simp only[col,Fin.addCases_left,Fin.addCases_right]
 rw[Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range (fun t=>v (t+1)),sum_range_succ']
 unfold area
 omega

theorem entry_cost(h:∀i,F.coeff i≠0 →
  envelope a q p i≤6*rootMultiplicity α (F.coeff i))
  (i j:Fin (n+1+n))
  (hn:F.sylvester (derivative F) (n+1) n i j≠0):
  row (envelope a q p) i.val≤col (envelope a q p) n j +
    6*rootMultiplicity α (F.sylvester (derivative F) (n+1) n i j):=by
 induction j using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,col,Fin.addCases_left] at hn ⊢
  split at hn
  next hj=>
   rw[if_pos hj,coeff_derivative]
   rw[coeff_derivative] at hn
   have he:=h _ (left_ne_zero_of_mul hn)
   rw[rootMultiplicity_mul hn]
   have hi:=hj.1
   apply(midpoint_bound (i:=j.val) (j:=i.val-j.val+1) (by omega)).trans
   omega
  contradiction
 | right j=>
  simp only[sylvester,Matrix.of_apply,col,Fin.addCases_right] at hn ⊢
  split at hn
  next hj=>
   rw[if_pos hj]
   have he:=h _ hn
   have hi:=hj.1
   apply(midpoint_bound (i:=j.val+1) (j:=i.val-j.val) (by omega)).trans
   omega
  contradiction

theorem lower_resultant(h:∀i,F.coeff i≠0 →
  envelope a q p i≤6*rootMultiplicity α (F.coeff i))
  (hn:F.resultant (derivative F) (n+1) n≠0):
  2*area (envelope a q p) n≤6*rootMultiplicity α (F.resultant (derivative F) (n+1) n):=by
 let M:=F.sylvester (derivative F) (n+1) n
 let v:=envelope a q p
 let D:=(2*area v n+5)/6
 have hh:(Polynomial.X-C α)^D∣F.resultant (derivative F) (n+1) n:=by
  rw[resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  change (Polynomial.X-C α)^D∣ ∏j,M (σ j) j
  by_cases hx:(∏j,M (σ j) j)=0
  · rw[hx];exact dvd_zero _
  have hc:=sum_le_sum fun j (_:j∈univ)=>
   entry_cost h (σ j) j (prod_ne_zero_iff.mp hx j (mem_univ j))
  rw[sum_add_distrib,←mul_sum,col_sum,Equiv.sum_comp σ (fun i=>row (envelope a q p) i.val),
   Fin.sum_univ_eq_sum_range,row_sum] at hc
  let b:=fun j=>rootMultiplicity α (M (σ j) j)
  have hs:D≤ ∑j,b j:=by
   unfold D v b M
   omega
  apply(pow_dvd_pow _ hs).trans
  rw[←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun j _=>pow_rootMultiplicity_dvd _ _
 have hz:=(le_rootMultiplicity_iff hn).mpr hh
 unfold D v at hz
 omega

end Aster71.Odd
end

set_option autoImplicit false
set_option linter.all false
noncomputable section

/-! Weighted base degree of the resultant of two bivariate polynomials. -/

set_option Elab.async false
set_option maxHeartbeats 700000

namespace Aster71.Odd

open Finset Polynomial

private def sylvesterIndex(m n:ℕ)(row col:Fin (m+n)):ℤ:=
 (row.val:ℤ)-col.val+if m≤col.val then (m:ℤ) else 0

private def sylvesterColumnWeight(m n U V:ℕ)(col:Fin (m+n)):ℤ:=
 if m≤col.val then U else V

private theorem sylvester_entry_bound{K:Type*} [CommRing K]
  (P Q:Polynomial (Polynomial K))(U V D:ℕ)
  (hP:∀j,P.coeff j≠0→(P.coeff j).natDegree+D*j≤U)
  (hQ:∀j,Q.coeff j≠0→(Q.coeff j).natDegree+D*j≤V)
  (row col:Fin (P.natDegree+Q.natDegree))
  (hne:P.sylvester Q P.natDegree Q.natDegree row col≠0):
  ((P.sylvester Q P.natDegree Q.natDegree row col).natDegree:ℤ) +
   (D:ℤ)*sylvesterIndex P.natDegree Q.natDegree row col ≤
    sylvesterColumnWeight P.natDegree Q.natDegree U V col:=by
 let m:=P.natDegree
 let n:=Q.natDegree
 induction col using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left] at hne ⊢
  have hj:row.val∈Set.Icc j.val (j.val+n):=by
   by_contra hj
   exact hne (ite_eq_right hj)
  have hleft:¬ m≤(Fin.castAdd n j).val:=Nat.not_le.mpr j.isLt
  have hrow:=hj.1
  rw[ite_eq_left hj] at hne ⊢
  have hindex:sylvesterIndex m n row (Fin.castAdd n j)=((row.val-j.val:ℕ):ℤ):=by
   simp only[sylvesterIndex,Fin.val_castAdd]
   omega
  rw[hindex,sylvesterColumnWeight,ite_eq_right hleft]
  exact_mod_cast hQ _ hne
 | right j=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right] at hne ⊢
  have hj:row.val∈Set.Icc j.val (j.val+m):=by
   by_contra hj
   exact hne (ite_eq_right hj)
  have hright:m≤(Fin.natAdd m j).val:=Nat.le_add_right _ _
  have hrow:=hj.1
  rw[ite_eq_left hj] at hne ⊢
  have hindex:sylvesterIndex m n row (Fin.natAdd m j)=((row.val-j.val:ℕ):ℤ):=by
   simp only[sylvesterIndex,Fin.val_natAdd]
   omega
  rw[hindex,sylvesterColumnWeight,ite_eq_left hright]
  exact_mod_cast hP _ hne

private theorem sum_sylvesterIndex(m n:ℕ)(σ:Equiv.Perm (Fin (m+n))):
  (∑j,sylvesterIndex m n (σ j) j)=(n:ℤ)*m:=by
 simp only[sylvesterIndex,sum_add_distrib,sum_sub_distrib,
  Equiv.sum_comp σ (fun row:Fin (m+n)=>(row.val:ℤ)),sub_self,zero_add]
 rw[Fin.sum_univ_add]
 have hl (j:Fin m):¬ m≤(Fin.castAdd n j).val:=Nat.not_le.mpr j.isLt
 have hr (j:Fin n):m≤(Fin.natAdd m j).val:=Nat.le_add_right _ _
 simp only[ite_eq_right (hl _),ite_eq_left (hr _),sum_const_zero,zero_add,
  sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem sum_sylvesterColumnWeight(m n U V:ℕ):
  (∑j,sylvesterColumnWeight m n U V j)=(m:ℤ)*V+(n:ℤ)*U:=by
 rw[Fin.sum_univ_add]
 have hl (j:Fin m):¬ m≤(Fin.castAdd n j).val:=Nat.not_le.mpr j.isLt
 have hr (j:Fin n):m≤(Fin.natAdd m j).val:=Nat.le_add_right _ _
 simp only[sylvesterColumnWeight,ite_eq_right (hl _),ite_eq_left (hr _),
  sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Each Sylvester determinant term uses `degree(P)` coefficients of `Q`
and `degree(Q)` coefficients of `P`. Their outer indices sum to the product
of the degrees, giving the weighted bound over the original coefficient ring. -/
theorem natDegree_resultant_le_of_weight{K:Type*} [CommRing K][IsDomain K]
  (P Q:Polynomial (Polynomial K))(U V D:ℕ)(hp:P≠0)
  (hP:∀j,P.coeff j≠0→(P.coeff j).natDegree+D*j≤U)
  (hQ:∀j,Q.coeff j≠0→(Q.coeff j).natDegree+D*j≤V):
  ((P.resultant Q P.natDegree Q.natDegree).natDegree:ℤ) ≤
   (P.natDegree:ℤ)*V+(Q.natDegree:ℤ)*U-(D:ℤ)*P.natDegree*Q.natDegree:=by
 let m:=P.natDegree
 let n:=Q.natDegree
 let budget:ℤ:=(m:ℤ)*V+(n:ℤ)*U-(D:ℤ)*m*n
 have hlead:P.coeff m≠0:=leadingCoeff_ne_zero.mpr hp
 have hU:(D:ℤ)*m≤U:=by exact_mod_cast (Nat.le_add_left _ _).trans (hP m hlead)
 have hbudget:0≤budget:=by
  have h:=mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hU)
  have h':(0:ℤ)≤(m:ℤ)*V:=mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  dsimp[budget]
  nlinarith only[h,h']
 have hdet:(P.resultant Q m n).natDegree≤budget.toNat:=by
  classical
  rw[resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let term:= ∏j,P.sylvester Q m n (σ j) j
  have hterm:term.natDegree≤budget.toNat:=by
   by_cases hz:term=0
   · simp[hz]
   have he (j:Fin (m+n)):P.sylvester Q m n (σ j) j≠0:=prod_ne_zero_iff.mp hz j (mem_univ j)
   have hs:=sum_le_sum (fun j (_:j∈univ)=>sylvester_entry_bound P Q U V D hP hQ (σ j) j (he j))
   rw[sum_add_distrib, ←Nat.cast_sum, ←mul_sum,sum_sylvesterIndex,sum_sylvesterColumnWeight] at hs
   have hsum:((∑j,(P.sylvester Q m n (σ j) j).natDegree:ℕ):ℤ)≤budget:=by
    dsimp[budget,m,n]
    linarith only[hs]
   exact(natDegree_prod_le _ _).trans (by omega)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only[hs,one_smul] using hterm
  · simpa only[hs,Units.neg_smul,one_smul,natDegree_neg] using hterm
 exact(Int.ofNat_le.mpr hdet).trans_eq (Int.toNat_of_nonneg hbudget)

/-- Coprimality over the rational function field ensures that the actual
resultant in the base polynomial ring is nonzero. -/
theorem resultant_ne_zero_of_fraction_isCoprime{K:Type*} [Field K]
  (P Q:Polynomial (Polynomial K))
  (h:IsCoprime (P.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
   (Q.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))):
  P.resultant Q P.natDegree Q.natDegree≠0:=by
 let φ:=algebraMap (Polynomial K) (FractionRing (Polynomial K))
 have hi:=IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
 have hr:=resultant_ne_zero (P.map φ) (Q.map φ) h
 rw[natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,resultant_map_map] at hr
 exact fun hz=>hr (by rw[hz,map_zero])

variable{k:Type} [Field k]{F:k[X][X]}{n d:ℕ}

theorem top_derivative(h:F.natDegree=n+1)(hn:(n+1:k[X])≠0):
  derivative F≠0∧(derivative F).natDegree=n:=by
 have hf:F≠0:=by intro he;rw[he,natDegree_zero] at h;omega
 have hx:F.coeff (n+1)≠0:=by rw[←h];exact leadingCoeff_ne_zero.mpr hf
 have hy:(derivative F).coeff n≠0:=by
  rw[coeff_derivative]
  exact mul_ne_zero hx hn
 exact⟨fun h=>by rw[h,coeff_zero] at hy;exact hy rfl,
  le_antisymm ((natDegree_derivative_le _).trans (by omega)) (le_natDegree_of_ne_zero hy)⟩


theorem upper_resultant(h:F.natDegree=n+1)(hn:(n+1:k[X])≠0)
  (d:ℕ){T:ℕ}(hc:height d F=d*(n+1)+T):
  (F.resultant (derivative F) (n+1) n).natDegree ≤
   d*n*(n+1)+(2*n+1)*T:=by
 obtain⟨hd,hg⟩:=top_derivative h hn
 have hf:F≠0:=by intro he;rw[he,natDegree_zero] at h;omega
 have hcost (i:ℕ) (hi:(derivative F).coeff i≠0):
   ((derivative F).coeff i).natDegree+d*i≤d*n+T:=by
  rw[coeff_derivative] at hi ⊢
  have hy:=height_lower (F:=F) (i:=i+1) (left_ne_zero_of_mul hi) d
  have hj:((i:k[X])+1).natDegree=0:=by
   rw[←Nat.cast_one (R:=k[X]),←Nat.cast_add]
   exact natDegree_natCast _
  have hx:=natDegree_mul_le (p:=F.coeff (i+1)) (q:=(i:k[X])+1)
  rw[hj] at hx
  rw[hc,Nat.mul_add,Nat.mul_add] at hy
  omega
 have hr:=natDegree_resultant_le_of_weight F (derivative F) (height d F) (d*n+T) d hf
  (fun i hi=>height_lower hi d) hcost
 rw[h,hg,hc] at hr
 zify
 push_cast at hr
 linarith only[hr]

end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d T A:ℕ}{F:k[X][X]}{α β:k}
def pencil(F:k[X][X])(n:ℕ)(P:k[X]):k[X]:=
  F.coeff n+((n:k[X])+1)*F.coeff (n+1)*P

theorem leading_taylor(h:F.natDegree=n+1)(y:k[X]):
  (taylor y F).coeff n=pencil F n y:=by
 have hv:hasseDeriv n F=C (F.coeff n)+C (((n:k[X])+1)*F.coeff (n+1))*Polynomial.X:=by
  apply Polynomial.ext
  intro i
  rw[hasseDeriv_coeff]
  match i with
  | 0=>simp
  | 1=>simp[Nat.choose_succ_self_right,add_comm]
  | i+2=>
   have hu:F.coeff (i+2+n)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   rw[coeff_add,coeff_C_mul,coeff_X,coeff_C,hu];simp
 rw[taylor_coeff,hv]
 simp[pencil]

theorem pencil_height(h:F.natDegree=n+1){P:k[X]}(hp:P.natDegree≤d)
  (hc:height d F=d*(n+1)+T):(pencil F n P).natDegree≤d+T:=by
 unfold pencil
 have hu:(F.coeff n).natDegree≤d+T:=by
  by_cases hz:F.coeff n=0
  · simp[hz]
  have:=height_lower hz d
  rw[hc,Nat.mul_add] at this
  omega
 have hv:(F.coeff (n+1)).natDegree≤T:=by
  by_cases hz:F.coeff (n+1)=0
  · simp[hz]
  have:=height_lower hz d
  omega
 have hj:((n:k[X])+1).natDegree=0:=by
  rw[←Nat.cast_one (R:=k[X]),←Nat.cast_add]
  exact natDegree_natCast _
 refine(natDegree_add_le ..).trans (max_le hu (natDegree_mul_le.trans ?_))
 apply(Nat.add_le_add (natDegree_mul_le.trans (show((n:k[X])+1).natDegree+(F.coeff (n+1)).natDegree≤T by rw[hj];omega)) hp).trans
 omega

theorem pencil_hit(h:F.natDegree=n+1)(hp:tag α β 2 1 F=n+1)
  {P:k[X]}(he:P.eval α=β):(pencil F n P).eval α=0:=by
 have hx:(Polynomial.X-C α)∣(taylor (C β) F).coeff n:=by
  by_cases hz:(taylor (C β) F).coeff n=0
  · rw[hz];exact dvd_zero _
  have hh:=tag_upper α 2 1 hz
  have hu:1≤rootMultiplicity α ((taylor (C β) F).coeff n):=by omega
  simpa using (le_rootMultiplicity_iff hz).mp hu
 rw[leading_taylor h] at hx
 have hy:=dvd_iff_isRoot.mp hx
 rw[IsRoot.def] at hy
 simpa[pencil,he] using hy

variable{ι:Type} [Fintype ι]{pin msg:ι→k}

structure Samples(pin msg:ι→k) (d A:ℕ):Prop where
 size:Fintype.card ι=262144
 points:∀U V:k[X],V≠0 →
  ∃(P:k[X]) (J:Finset ι),P.natDegree≤d∧J.card=A ∧
   (∀i∈J,P.eval (pin i)=msg i)∧U+V*P≠0
 roots:∀(P:k[X]) (m:ι→ℕ),P≠0→(∀i,(Polynomial.X-C (pin i))^(m i)∣P) →
  (∑i,m i)≤P.natDegree

def full(n:ℕ)(F:k[X][X])(α β:k):ℕ:=if tag α β 2 1 F=n+1 then 1 else 0

theorem pencil_bound(g:Samples pin msg d A)
  (h:F.natDegree=n+1)(hn:(n+1:k[X])≠0)
  (hc:height d F=d*(n+1)+T):
  ∑i,full n F (pin i) (msg i)≤262144-A+d+T:=by
 have hf:F≠0:=by intro he;rw[he,natDegree_zero] at h;omega
 have hx:F.coeff (n+1)≠0:=by rw[←h];exact leadingCoeff_ne_zero.mpr hf
 obtain⟨P,J,hp,hJ,he,hne⟩:=g.points (F.coeff n) _ (mul_ne_zero hn hx)
 let m:=fun i=>if i∈J then full n F (pin i) (msg i) else 0
 have hr:=g.roots (pencil F n P) m hne (by
  intro i
  unfold m full
  split
  next hi=>
   split
   next hh=>rw[pow_one,dvd_iff_isRoot];exact pencil_hit h hh (he i hi)
   simp
  simp)
 have hz: ∑i,full n F (pin i) (msg i)≤ ∑i,m i + ∑i,if i∈J then 0 else 1:=by
  rw[←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold m full
  split_ifs<;>omega
 have h₂:(∑i,if i∈J then (0:ℕ) else 1)=262144-A:=by
  have hu:(∑i,if i∈J then (1:ℕ) else 0)=A:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,hJ]
  have hw:(∑i,if i∈J then (0:ℕ) else 1)+A=262144:=by
   rw[←hu,←sum_add_distrib]
   simp only[show ∀i:ι,(if i∈J then (0:ℕ) else 1)+(if i∈J then 1 else 0)=1
    by intro i;split<;>rfl,sum_const,card_univ,g.size,smul_eq_mul,mul_one]
  omega
 rw[h₂] at hz
 have hh:=pencil_height h hp hc
 omega
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d T A:ℕ}{F:k[X][X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
def fuel(n a q p:ℕ):=(area (envelope a q p) n+2)/3

def energy(n:ℕ)(F:k[X][X])(α β:k):ℕ:=
 fuel n (tag α β 1 1 F) (tag α β 2 1 F) (tag α β 3 2 F)

abbrev baseMap(k:Type) [Field k]:=algebraMap k[X] (FractionRing k[X])

def Regular(F:k[X][X]):Prop:=F.IsPrimitive∧(F.map (baseMap k)).Separable
theorem base_irreducible(hp:Irreducible F)(h:F.natDegree≠0):
  Irreducible (F.map (baseMap k)):=
 ((hp.isPrimitive h).irreducible_iff_irreducible_map_fraction_map (K:=FractionRing k[X])).mp hp

theorem scalar[CharP k 2130706433](h:n<10):(n+1:k[X])≠0:=by
 have h₀:((n+1:ℕ):k)≠0:=mt (CharP.cast_eq_zero_iff k 2130706433 _).mp
  (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
 simpa using C_ne_zero.mpr h₀

theorem regular_prime[CharP k 2130706433](hp:Irreducible F)(h:0<F.natDegree)
  (hu:F.natDegree≤10):Regular F:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
 have hd:=(top_derivative hn (scalar (by omega))).1
 refine⟨hp.isPrimitive h.ne',(separable_iff_derivative_ne_zero (base_irreducible hp h.ne')).mpr ?_⟩
 rw[derivative_map]
 exact(map_ne_zero_iff (mapRingHom (baseMap k))
  (map_injective _ (IsFractionRing.injective k[X] (FractionRing k[X])))).mpr hd

theorem regular_pair[CharP k 2130706433]{G:k[X][X]}(hp:Irreducible F)(hq:Irreducible G)
  (hf:0<F.natDegree)(hg:0<G.natDegree)(hu:F.natDegree+G.natDegree≤10)
  (he:F.natDegree≠G.natDegree):Regular (F*G):=by
 obtain⟨hf₁,hf₂⟩:=regular_prime hp hf (by omega)
 obtain⟨hg₁,hg₂⟩:=regular_prime hq hg (by omega)
 refine⟨hf₁.mul hg₁,?_⟩
 rw[Polynomial.map_mul]
 apply hf₂.mul hg₂
 have hi:=base_irreducible hp hf.ne'
 have hj:=base_irreducible hq hg.ne'
 have h₀:(F.map (baseMap k)).natDegree=F.natDegree:=
  natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (FractionRing k[X])) F
 have h₁:(G.map (baseMap k)).natDegree=G.natDegree:=
  natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (FractionRing k[X])) G
 rcases lt_or_gt_of_ne he with ha|ha
 · exact(hj.coprime_iff_not_dvd.mpr fun h=>by have:=natDegree_le_of_dvd h hi.ne_zero;omega).symm
 exact hi.coprime_iff_not_dvd.mpr fun h=>by have:=natDegree_le_of_dvd h hj.ne_zero;omega

theorem energy_bound(g:Samples pin msg d A)(hp:Regular F)
  (h:F.natDegree=n+1)(hn:(n+1:k[X])≠0)
  (hc:height d F=d*(n+1)+T):
  ∑i,energy n F (pin i) (msg i)≤d*n*(n+1)+(2*n+1)*T:=by
 have hx:=resultant_ne_zero_of_fraction_isCoprime F (derivative F) (by
  rw[←derivative_map];exact hp.2)
 rw[h,(top_derivative h hn).2] at hx
 have hm:=resultant_taylor F (derivative F)
 refine(g.roots _ _ hx ?_).trans (upper_resultant h hn d hc)
 intro i
 have hs:=hm (C (msg i))
 rw[natDegree_taylor,natDegree_taylor,h,(top_derivative h hn).2,taylor_derivative] at hs
 rw[←hs] at hx ⊢
 rw[←le_rootMultiplicity_iff hx]
 have h₀ (j:ℕ) (hj:(taylor (C (msg i)) F).coeff j≠0):
   envelope (tag (pin i) (msg i) 1 1 F) (tag (pin i) (msg i) 2 1 F)
    (tag (pin i) (msg i) 3 2 F) j ≤
     6*rootMultiplicity (pin i) ((taylor (C (msg i)) F).coeff j):=by
  have:=tag_upper (pin i) 1 1 hj
  have:=tag_upper (pin i) 2 1 hj
  have:=tag_upper (pin i) 3 2 hj
  unfold envelope
  omega
 have hz:=lower_resultant h₀ hx
 unfold energy fuel
 omega

end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d T A D R:ℕ}{F G:k[X][X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
structure Row where
 base:ℕ
 strike:ℕ
 mark:ℕ
structure Rate where
 x:ℕ
 y:ℕ
 z:ℕ
 tax:ℕ
 one:ℕ→ℕ
 many:ℕ→ℕ→ℕ
 cash:ℕ

def Rate.value(w:Rate)(a q p:ℕ):=w.x*q+w.y*a+w.z*p
def Rate.cost(w:Rate)(F:k[X][X])(α β:k):=
 w.value (tag α β 1 1 F) (tag α β 2 1 F) (tag α β 3 2 F)

def Row.localTest(u:Row)(w:Rate)(n:ℕ):=
 (List.range (n+2)).all fun q=>
  (List.range (q+1)).all fun a=>
   (List.range (2*q+1)).all fun p=>
    decide (q≤2*a→3*q≤2*p→p≤3*a→p≥a+q →
    w.value a q p≤u.base+u.strike*fuel n a q p+u.mark*(if q=n+1 then 1 else 0))

def Row.test(u:Row)(w:Rate)(n A D:ℕ):=
 decide (u.strike*(2*n+1)+u.mark≤w.tax ∧
  262144*u.base+u.strike*(D*n*(n+1))+u.mark*(262144-A+D)≤w.one (n+1)) &&
   u.localTest w n

variable{u:Row}{w:Rate}

theorem Row.account(hu:u.test w n A D=true)
  (hf:F.IsPrimitive)(h:F.natDegree=n+1)(α β:k):
  w.cost F α β≤u.base+u.strike*energy n F α β+u.mark*full n F α β:=by
 simp only[test,Bool.and_eq_true,localTest,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hu
 obtain⟨ha,hq,hp,h₁,h₂,h₃⟩:=profile α β hf.ne_zero
 have hb:=tag_bound α β 2 1 hf
 exact hu.2 _ (by omega:tag α β 2 1 F<n+2) _
  (by omega:tag α β 1 1 F<tag α β 2 1 F+1) _
  (by omega:tag α β 3 2 F<2*tag α β 2 1 F+1) hq hp h₁ h₃

theorem single(g:Samples pin msg d A)(hd:d≤D)
  (hp:Regular F)(h:F.natDegree=n+1)(hn:(n+1:k[X])≠0)
  (hc:height d F=d*(n+1)+T)(hu:u.test w n A D=true):
  ∑i,w.cost F (pin i) (msg i)≤w.one (n+1)+w.tax*T:=by
 have hs:=sum_le_sum fun i (_:i∈univ)=>Row.account hu hp.1 h (pin i) (msg i)
 simp only[sum_add_distrib,sum_const,card_univ,g.size,smul_eq_mul,←mul_sum] at hs
 have hh:=(energy_bound g hp h hn hc).trans
   (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)) _)
 have hw:=(pencil_bound g h hn hc).trans
   (Nat.add_le_add_right (Nat.add_le_add_left hd _) _)
 apply hs.trans
 refine(Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _) (Nat.mul_le_mul_left _ hw)).trans ?_
 simp only[Row.test,Bool.and_eq_true,decide_eq_true_eq] at hu
 calc
  _=(262144*u.base+u.strike*(D*n*(n+1))+u.mark*(262144-A+D)) +
     (u.strike*(2*n+1)+u.mark)*T:=by ring
  _≤_:=Nat.add_le_add hu.1.2 (Nat.mul_le_mul_right _ hu.1.1)

theorem vertical(g:Samples pin msg d A)(hc:2*w.x+w.y+3*w.z≤w.tax)
  (hf:F≠0)(h:F.natDegree=0):
  ∑i,w.cost F (pin i) (msg i)≤w.tax*(height d F):=by
 have he:=eq_C_of_natDegree_eq_zero h
 have h₀:F.coeff 0≠0:=by intro hz;exact hf (he.trans (by rw[hz,map_zero]))
 have hm:=g.roots _ (fun i=>rootMultiplicity (pin i) (F.coeff 0)) h₀ (fun i=>pow_rootMultiplicity_dvd _ _)
 rw[he,height_C _ h₀]
 have hx:∀i,w.cost (C (F.coeff 0)) (pin i) (msg i) =
   (2*w.x+w.y+3*w.z)*rootMultiplicity (pin i) (F.coeff 0):=by
  intro i
  simp only[Rate.cost,Rate.value,tag_C _ _ _ _ h₀]
  ring
 simp_rw [hx,←mul_sum]
 exact Nat.mul_le_mul hc hm

theorem charge_mul(hf:F≠0)(hg:G≠0)(w:Rate)(α β:k):
  w.cost (F*G) α β=w.cost F α β+w.cost G α β:=by
 simp only[Rate.cost,Rate.value,tag_mul _ _ _ _ hf hg]
 ring
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d T A D R i j:ℕ}{F G:k[X][X]}{w:Rate}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
def focus(i:ℕ):=i=3∨i=4∨i=6
instance:Decidable (focus i):=by unfold focus;infer_instance

structure Paid(w:Rate) (R A D:ℕ):Prop where
 cap:R≤10
 content:2*w.x+w.y+3*w.z≤w.tax
 test:∀n,n<R→ ∃u:Row,u.test w n A D=true
 step:∀j i t,focus j→0< i→i+t≤R→(focus i→i=j) →
  w.one i+w.many j t≤w.many j (i+t)
 final:∀j i,focus j→i≤R→w.many j i+w.tax*(D*(R-i))≤w.cash
 pair:∀i t,(i=7∨i=9∨i=10)→i+t≤R →
  w.one i+w.many 3 t+w.tax*(D*(R-(i+t)))≤w.cash

def Entry(pin msg:ι→k)(d:ℕ)(w:Rate)(F:k[X][X])(m:ℕ):=
 ∑x,w.cost F (pin x) (msg x)+w.tax*(d*F.natDegree)≤ m+w.tax*height d F

theorem Entry.mul(hf:F≠0)(hg:G≠0)
  (hu:Entry pin msg d w F i)(hv:Entry pin msg d w G j){m:ℕ}(h:i+j≤m):
  Entry pin msg d w (F*G) m:=by
 unfold Entry at *
 simp_rw [charge_mul hf hg,sum_add_distrib,height_mul d hf hg,natDegree_mul hf hg,Nat.mul_add]
 omega

theorem Entry.finish(hd:d≤D)(hr:F.natDegree≤R)
  (he:Entry pin msg d w F i)(hc:i+w.tax*(D*(R-F.natDegree))≤w.cash):
  ∑x,w.cost F (pin x) (msg x)+w.tax*(d*R)≤w.cash+w.tax*height d F:=by
 have hu:=Nat.mul_le_mul_left w.tax (Nat.mul_le_mul_right (R-F.natDegree) hd)
 have hs:d*F.natDegree+d*(R-F.natDegree)=d*R:=by rw[←Nat.mul_add,Nat.add_sub_of_le hr]
 unfold Entry at he
 rw[←hs,Nat.mul_add w.tax]
 omega

variable[CharP k 2130706433]

theorem entry_regular(g:Samples pin msg d A)(hd:d≤D)
  (hw:Paid w R A D)(hp:Regular F)(h:F.natDegree≤R)(hl:0<F.natDegree):
  Entry pin msg d w F (w.one F.natDegree):=by
 obtain⟨n,he⟩:=Nat.exists_eq_succ_of_ne_zero hl.ne'
 have hr:=hw.cap
 obtain⟨u,hu⟩:=hw.test n (by omega)
 have hh:=height_floor d hp.1.ne_zero
 rw[he] at hh
 have hs:=single g hd hp he (scalar (by omega)) (Nat.add_sub_of_le hh).symm hu
 unfold Entry
 rw[he]
 apply(Nat.add_le_add_right hs _).trans
 rw[Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel hh]

theorem entry_zero(g:Samples pin msg d A)(hw:Paid w R A D)
  (hf:F≠0)(he:F.natDegree=0)(i:ℕ):Entry pin msg d w F i:=by
 have:=vertical g hw.content hf he
 unfold Entry
 rw[he,mul_zero,mul_zero,add_zero]
 omega

theorem entry_focus(g:Samples pin msg d A)(hd:d≤D)(hw:Paid w R A D)
  (hf:F≠0)(h:F.natDegree≤R)(hj:focus j)
  (hs:∀P:k[X][X],Irreducible P→ P∣F→focus P.natDegree→ P.natDegree=j):
  Entry pin msg d w F (w.many j F.natDegree):=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu=>exact entry_zero g hw hf (natDegree_eq_zero_of_isUnit hu) _
 | mul G P hg hp ih=>
  have he:=natDegree_mul hp.ne_zero hg
  rw[he] at h ⊢
  have hh:=ih hg (by omega) (fun rowP hx hxg=>hs rowP hx (dvd_mul_of_dvd_right hxg _))
  by_cases hz:P.natDegree=0
  · exact Entry.mul hp.ne_zero hg (entry_zero g hw hp.ne_zero hz 0) hh (by simp[hz])
  have hc:=regular_prime hp (by omega) (by have:=hw.cap;omega)
  have h₁:=entry_regular g hd hw hc (by omega) (by omega)
  exact Entry.mul hp.ne_zero hg h₁ hh (hw.step _ _ _ hj (by omega) h (hs P hp (dvd_mul_right ..)))

theorem split_focus(F:k[X][X]):
  (∃j,focus j∧ ∀P:k[X][X],Irreducible P→ P∣F→focus P.natDegree→ P.natDegree=j)
  ∨ ∃P Q G:k[X][X],Irreducible P∧Irreducible Q∧focus P.natDegree∧focus Q.natDegree ∧
   P.natDegree≠Q.natDegree∧F=P*Q*G:=by
 by_cases ha:∃P:k[X][X],Irreducible P∧P∣F∧focus P.natDegree
 · obtain⟨P,hp,hp',hfp⟩:=ha
   by_cases hb:∀Q:k[X][X],Irreducible Q→Q∣F→focus Q.natDegree→Q.natDegree=P.natDegree
   · exact Or.inl ⟨_,hfp,hb⟩
   push Not at hb
   obtain⟨Q,hq,hq',hfq,he⟩:=hb
   obtain⟨H,rfl⟩:=hp'
   have hq₀:¬ Q∣P:=by
    intro h₀
    have h₁:=natDegree_le_of_dvd h₀ hp.ne_zero
    have h₂:=natDegree_le_of_dvd (hq.associated_of_dvd hp h₀).symm.dvd hq.ne_zero
    omega
   obtain⟨G,rfl⟩:=(hq.prime.dvd_or_dvd hq').resolve_left hq₀
   exact Or.inr ⟨P,Q,G,hp,hq,hfp,hfq,he.symm,(mul_assoc ..).symm⟩
 exact Or.inl ⟨3,by decide,fun P hp hq ht=>(ha ⟨P,hp,hq,ht⟩).elim⟩

theorem budget(g:Samples pin msg d A)(hd:d≤D)(hw:Paid w R A D)
  (hf:F≠0)(h:F.natDegree≤R):
  ∑x,w.cost F (pin x) (msg x)+w.tax*(d*R)≤w.cash+w.tax*height d F:=by
 rcases split_focus F with ⟨j,hj,hs⟩ | ⟨P,Q,G,hp,hq,h₁,h₂,h₃,rfl⟩
 · exact Entry.finish hd h (entry_focus g hd hw hf h hj hs) (hw.final _ _ hj h)
 have hh:(P*Q).natDegree=P.natDegree+Q.natDegree:=natDegree_mul hp.ne_zero hq.ne_zero
 have ht:=natDegree_mul (mul_ne_zero hp.ne_zero hq.ne_zero) (right_ne_zero_of_mul hf)
 have hc:=hw.cap
 have hr:(P*Q).natDegree+G.natDegree≤R:=by omega
 unfold focus at h₁ h₂
 have he:=regular_pair hp hq (by omega) (by omega) (by omega) h₃
 have hu:=entry_regular g hd hw he (by omega) (by omega)
 have hg:=right_ne_zero_of_mul hf
 have hv:=entry_focus g hd hw hg (by omega) (j:=3) Dp (by
  intro rowY _ hy hs
  have:=natDegree_le_of_dvd hy hg
  unfold focus at hs
  omega)
 have hm:=Entry.mul he.1.ne_zero hg hu hv le_rfl
 exact Entry.finish hd h hm (by rw[ht];exact hw.pair _ _ (by omega) hr)
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d T A D R i j:ℕ}{F G:k[X][X]}{w:Rate}
def Rate.check(w:Rate)(R A D:ℕ)(rows:List Row):=
 decide (R≤10∧2*w.x+w.y+3*w.z≤w.tax) &&
 ((List.range R).all fun n=>((rows[n]?).getD ⟨0,0,0⟩).test w n A D) &&
 ([3,4,6].all fun j=>
  (List.range (R+1)).all fun i=>
  decide (w.many j i+w.tax*(D*(R-i))≤w.cash) &&
  ((List.range (R+1-i)).all fun t=>decide
   (0< i→(focus i→i=j)→w.one i+w.many j t≤w.many j (i+t)))) &&
 ([7,9,10].all fun i=>
  (List.range (R+1-i)).all fun t=>decide
   (w.one i+w.many 3 t+w.tax*(D*(R-(i+t)))≤w.cash))

theorem checked{rows:List Row}(hc:w.check R A D rows=true):Paid w R A D:=by
 simp only[Rate.check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
 obtain⟨⟨⟨⟨hR,hc⟩,ht⟩,hs⟩,hp⟩:=hc
 have h' (j:ℕ) (hj:focus j):j∈[3,4,6]:=by simpa[focus] using hj
 refine⟨hR,hc,fun n hn=>⟨_,ht n hn⟩,?_,?_,?_⟩
 · intro j i t hj hi h h₀
   exact(hs j (h' j hj) i (by omega)).2 t (by omega) hi h₀
 · intro j i hj hi
   exact(hs j (h' j hj) i (by omega)).1
 intro i t hi h
 exact hp i (by simpa using hi) t (by omega)
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{i j n:ℕ}{α β:k}{F:k[X][X]}
local notation "Fmt" => MvPolynomial (Fin 4) k[X]
local notation "yc" => MvPolynomial.C (σ:=Fin 4) (R:=k[X])
local notation "y0" => MvPolynomial.X (σ:=Fin 4) (R:=k[X]) 0
local notation "pd" => MvPolynomial.pderiv (σ:=Fin 4) (R:=k[X]) 0
def lift(F:k[X][X]):Fmt:=aeval y0 F

theorem lift_mono(i:ℕ)(a:k[X]):lift (monomial i a) =
  MvPolynomial.monomial (Finsupp.single 0 i) a:=by
 unfold lift
 rw[←C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow]
 exact MvPolynomial.C_mul_X_pow_eq_monomial

theorem from_single{G:Fmt}
  (hs:∀x∈G.support,x=Finsupp.single 0 (x 0)):
  ∃F:k[X][X],lift F=G:=by
 refine⟨∑i∈G.support,monomial (i 0) (G.coeff i),?_⟩
 unfold lift
 rw[map_sum]
 refine(sum_congr rfl ?_).trans G.as_sum.symm
 intro i hi
 change lift (monomial (i 0) (G.coeff i))=_
 rw[lift_mono,←hs i hi]

theorem lift_coeff(F:k[X][X])(i:ℕ):(lift F).coeff (Finsupp.single 0 i)=F.coeff i:=by
 induction F using Polynomial.induction_on' with
 | add F G hf hg=>simp only[lift,map_add,MvPolynomial.coeff_add,coeff_add] at *;rw[hf,hg]
 | monomial j a=>
  rw[lift_mono,MvPolynomial.coeff_monomial,coeff_monomial_apply]
  simp[(Finsupp.single_injective (0:Fin 4)).eq_iff,eq_comm]

theorem lift_pd(F:k[X][X]):pd (lift F)=lift (derivative F):=by
 induction F using Polynomial.induction_on' with
 | add F G hf hg=>simp only[lift,map_add] at *;rw[hf,hg]
 | monomial j a=>
  rw[lift_mono,MvPolynomial.pderiv_monomial_single,derivative_monomial,lift_mono]

theorem lift_iter(F:k[X][X])(j:ℕ):(pd)^[j] (lift F)=lift ((derivative^[j]) F):=by
 induction j with
 | zero=>rfl
 | succ j ih=>rw[Function.iterate_succ_apply',ih,lift_pd,Function.iterate_succ_apply']

variable{tubeAt:MvPolynomial (Fin 4) (Polynomial k) →ₐ[Polynomial k] MvPolynomial (Fin 4) (Polynomial k)}
theorem lift_point(hx:MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt y0)=C β)
  (F:k[X][X]):MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt (lift F))=F.eval (C β):=by
 induction F using Polynomial.induction_on' with
 | add F G hf hg=>simp only[lift,map_add,eval_add] at *;rw[hf,hg]
 | monomial j a=>
  unfold lift
  rw[←C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow,map_mul,map_pow,map_mul,map_pow,hx]
  rw[AlgHom.commutes,MvPolynomial.algebraMap_eq,MvPolynomial.eval_C,eval_mul,eval_pow,eval_C,eval_X]

theorem lift_divides[CharP k 2130706433]
  (hx:MvPolynomial.eval (0:Fin 4→k[X]) (tubeAt y0)=C β)(hj:j≤10)
  (h:yc (Polynomial.X-C α)^n∣tubeAt ((pd)^[j] (lift F))):
  (Polynomial.X-C α)^n∣(taylor (C β) F).coeff j:=by
 have hv:=map_dvd (MvPolynomial.eval (0:Fin 4→k[X])) h
 rw[map_pow,MvPolynomial.eval_C,lift_iter,lift_point hx,←factorial_smul_hasseDeriv,
  LinearMap.smul_apply,nsmul_eq_mul,eval_mul,eval_natCast,←taylor_coeff] at hv
 have hj₀:(j.factorial:k)≠0:=mt (CharP.cast_eq_zero_iff k 2130706433 _).mp
  (Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos _) ((Nat.factorial_le hj).trans_lt Dp))
 have hu:IsUnit (j.factorial:k[X]):=by simpa using (isUnit_iff_ne_zero.mpr hj₀).map (C:k →+* k[X])
 exact(hu.dvd_mul_left).mp hv
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d M R A D l S c n:ℕ}{α β:k}{F:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:Rate}{due:ℕ→ℕ→ℕ}
def due3(m j:ℕ):=max (min m 10-3-j) ((min m 10+1-j)/2)
def due4(m j:ℕ):=max (min m 10-4-j)
  (max ((min m 10-j)/2) ((18-3*(10-m)-2*j)/3))

def Covers(due:ℕ→ℕ→ℕ)(w:Rate)(c M S:ℕ):Prop:=
 ∀m i j r a q p,due m i≤a→due m j≤q→due m r≤p →
   S≤w.value (a+i) (2*q+j) (3*p+2*r)+c*(M-m)

theorem paid_at(hf:F≠0)(hr:F.natDegree≤R)(h:Covers due w c M S)
  (hv:∀j,j≤R→(Polynomial.X-C α)^(due n j)∣(taylor (C β) F).coeff j):
  S≤w.cost F α β+c*(M-n):=by
 obtain⟨i,hi,h₁⟩:=tag_best α β 1 1 hf
 obtain⟨j,hj,h₂⟩:=tag_best α β 2 1 hf
 obtain⟨r,hr',h₃⟩:=tag_best α β 3 2 hf
 have ev (j:ℕ) (hj:(taylor (C β) F).coeff j≠0):
   due n j≤rootMultiplicity α ((taylor (C β) F).coeff j):=
  (le_rootMultiplicity_iff hj).mpr (hv _ ((le_natDegree_of_ne_zero hj).trans (by rwa[natDegree_taylor])))
 unfold Rate.cost
 rw[←h₁,←h₂,←h₃,one_mul,one_mul,one_mul]
 exact h _ _ _ _ _ _ _ (ev i hi) (ev j hj) (ev r hr')

theorem barrier[CharP k 2130706433](g:Samples pin msg d A)(hd:d≤D)(hw:Paid w R A D)
  (hf:F≠0)(hr:F.natDegree≤R)(h:Covers due w c M S)
  (hv:∀i j,j≤R→(Polynomial.X-C (pin i))^(due (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*l≤n):
  262144*S+w.tax*(d*(R+l))≤w.cash+w.tax*n+c*∑i,(M-μ i):=by
 have ha:=sum_le_sum fun i (_:i∈univ)=>paid_at hf hr h (hv i)
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
 have hb:=budget g hd hw hf hr
 have hc:=Nat.mul_le_mul_left w.tax hm
 rw[Nat.mul_add] at hc
 rw[Nat.mul_add d,Nat.mul_add w.tax]
 omega
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d T A a q p:ℕ}{F:k[X][X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
/-- Last row of the Sylvester matrix after extracting the leading coefficient. -/
def discRow(k:Type)[Field k](n:ℕ)(j:Fin (n+1+n)):k[X]:=
 j.addCases (fun t=>if t.val=n then (n:k[X])+1 else 0)
  (fun t=>if t.val+1=n then 1 else 0)

def discLast(n:ℕ):Fin (n+1+n):=⟨n+n,by omega⟩

def discMatrix(n:ℕ)(F:k[X][X]):Matrix (Fin (n+1+n)) (Fin (n+1+n)) k[X]:=
 (F.sylvester (derivative F) (n+1) n).updateRow (discLast n) (discRow k n)

theorem disc_restore(n:ℕ)(F:k[X][X]):
  F.resultant (derivative F) (n+1) n=F.coeff (n+1)*(discMatrix n F).det:=by
 have ht:F.sylvester (derivative F) (n+1) n (discLast n) =
   F.coeff (n+1)•discRow k n:=by
  funext j
  induction j using Fin.addCases with
  | left j=>
   simp only[sylvester,Matrix.of_apply,discRow,Fin.addCases_left,discLast,
    Set.mem_Icc,Pi.smul_apply,smul_eq_mul]
   by_cases hj:j.val=n
   · rw[if_pos (by omega),if_pos hj,show n+n-j.val=n by omega,coeff_derivative]
   rw[if_neg (by omega),if_neg hj,mul_zero]
  | right j=>
   simp only[sylvester,Matrix.of_apply,discRow,Fin.addCases_right,discLast,
    Set.mem_Icc,Pi.smul_apply,smul_eq_mul]
   by_cases hj:j.val+1=n
   · rw[if_pos (by omega),if_pos hj,show n+n-j.val=n+1 by omega,mul_one]
   rw[if_neg (by omega),if_neg hj,mul_zero]
 rw[resultant,discMatrix,←Matrix.det_updateRow_smul,←ht,Matrix.updateRow_eq_self]

theorem disc_taylor(h:F.natDegree=n+1)(hn:(n+1:k[X])≠0)(x:k[X]):
  (discMatrix n (taylor x F)).det=(discMatrix n F).det:=by
 have hf:F≠0:=by intro he;rw[he,natDegree_zero] at h;omega
 have hx:F.coeff (n+1)≠0:=by rw[←h];exact leadingCoeff_ne_zero.mpr hf
 apply mul_left_cancel₀ hx
 have hs:=resultant_taylor F (derivative F) x
 rw[natDegree_taylor,natDegree_taylor,h,(top_derivative h hn).2,taylor_derivative,
  disc_restore,disc_restore] at hs
 have htop:(taylor x F).coeff (n+1)=F.coeff (n+1):=by
  rw[←h,coeff_taylor_natDegree];rfl
 rwa[htop] at hs

/-- Nonzero entries in the last row are constants. The indicator charges
the entire saving T once per determinant term. -/
theorem disc_degree_entry(hc:height d F=d*(n+1)+T)(i j:Fin (n+1+n))
  (hne:discMatrix n F i j≠0):
  (discMatrix n F i j).natDegree+d*i.val+(if i=discLast n then T else 0) ≤
   d*j.val+(if j.val<n+1 then d*n else 0)+T:=by
 by_cases hi:i=discLast n
 · subst i
   rw[discMatrix,Matrix.updateRow_self] at hne ⊢
   rw[if_pos rfl]
   induction j using Fin.addCases with
   | left j=>
    simp only[discRow,Fin.addCases_left,Fin.val_castAdd,if_pos j.isLt] at hne ⊢
    have hj:j.val=n:=by by_contra he;exact hne (if_neg he)
    have hz:((n:k[X])+1).natDegree=0:=by
     rw[←Nat.cast_one (R:=k[X]),←Nat.cast_add]
     exact natDegree_natCast _
    rw[if_pos hj,hz,hj]
    simp[discLast,Nat.mul_add]
   | right j=>
    have hj':¬ n+1+j.val<n+1:=by omega
    simp only[discRow,Fin.addCases_right,Fin.val_natAdd,if_neg hj'] at hne ⊢
    have hj:j.val+1=n:=by by_contra he;exact hne (if_neg he)
    rw[if_pos hj,natDegree_one,show n+1+j.val=n+n by omega]
    simp[discLast]
 rw[discMatrix,Matrix.updateRow_ne hi] at hne ⊢
 rw[if_neg hi,add_zero]
 induction j using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Fin.val_castAdd,if_pos j.isLt] at hne ⊢
  have hj:i.val∈Set.Icc j.val (j.val+n):=by
   by_contra hj;exact hne (if_neg hj)
  rw[if_pos hj,coeff_derivative] at hne ⊢
  have hy:=height_lower (F:=F) (i:=i.val-j.val+1) (left_ne_zero_of_mul hne) d
  have hz:(((i.val-j.val:ℕ):k[X])+1).natDegree=0:=by
   rw[←Nat.cast_one (R:=k[X]),←Nat.cast_add]
   exact natDegree_natCast _
  have hx:=natDegree_mul_le (p:=F.coeff (i.val-j.val+1)) (q:=((i.val-j.val:ℕ):k[X])+1)
  rw[hz] at hx
  rw[hc,Nat.mul_add,Nat.mul_add,Nat.mul_sub] at hy
  have hd:=Nat.mul_le_mul_left d hj.1
  omega
 | right j=>
  have hj':¬ n+1+j.val<n+1:=by omega
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right,Fin.val_natAdd,if_neg hj'] at hne ⊢
  have hj:i.val∈Set.Icc j.val (j.val+(n+1)):=by
   by_contra hj;exact hne (if_neg hj)
  rw[if_pos hj] at hne ⊢
  have hy:=height_lower (F:=F) (i:=i.val-j.val) hne d
  rw[hc,Nat.mul_sub] at hy
  rw[Nat.mul_add]
  have hd:=Nat.mul_le_mul_left d hj.1
  omega

theorem disc_upper(hc:height d F=d*(n+1)+T):
  (discMatrix n F).det.natDegree≤d*n*(n+1)+(2*n)*T:=by
 let M:=discMatrix n F
 have hcol: ∑j:Fin (n+1+n),(if j.val<n+1 then d*n else 0)=d*n*(n+1):=by
  rw[Fin.sum_univ_add]
  have hr (j:Fin n):¬ (Fin.natAdd (n+1) j).val<n+1:=by simp only[Fin.val_natAdd];omega
  have hl (j:Fin (n+1)):(Fin.castAdd n j).val<n+1:=j.isLt
  simp only[if_pos (hl _),if_neg (hr _),sum_const_zero,add_zero,sum_const,
   card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm (n+1)]
 rw[Matrix.det_apply]
 apply natDegree_sum_le_of_forall_le
 intro σ _
 let term:= ∏j,M (σ j) j
 have hterm:term.natDegree≤d*n*(n+1)+(2*n)*T:=by
  by_cases hz:term=0
  · simp[hz]
  have he (j:Fin (n+1+n)):M (σ j) j≠0:=prod_ne_zero_iff.mp hz j (mem_univ j)
  have hs:=sum_le_sum (fun j (_:j∈univ)=>disc_degree_entry hc (σ j) j (he j))
  rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
   Equiv.sum_comp σ (fun i=>d*i.val),Equiv.sum_comp σ (fun i=>if i=discLast n then T else 0),
   hcol] at hs
  simp only[sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
  rw[show(n+1+n)*T=(2*n)*T+T by ring] at hs
  apply(natDegree_prod_le _ _).trans
  unfold M
  omega
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
 · simpa only[hs,one_smul] using hterm
 · simpa only[hs,Units.neg_smul,one_smul,natDegree_neg] using hterm

theorem disc_entry_cost(h:∀i,F.coeff i≠0 →
  envelope a q p i≤6*rootMultiplicity α (F.coeff i))
  (ht:envelope a q p (n+1)=0)
  (i j:Fin (n+1+n))(hne:discMatrix n F i j≠0):
  row (envelope a q p) i.val≤col (envelope a q p) n j +
    6*rootMultiplicity α (discMatrix n F i j):=by
 by_cases hi:i=discLast n
 · subst i
   rw[discMatrix,Matrix.updateRow_self] at hne
   have hcol:col (envelope a q p) n j=envelope a q p n:=by
    induction j using Fin.addCases with
    | left j=>
     simp only[discRow,col,Fin.addCases_left] at hne ⊢
     have hj:j.val=n:=by by_contra he;exact hne (if_neg he)
     rw[hj]
    | right j=>
     simp only[discRow,col,Fin.addCases_right] at hne ⊢
     have hj:j.val+1=n:=by by_contra he;exact hne (if_neg he)
     rw[hj]
   simp only[row,discLast,hcol,show(n+n+1)/2=n by omega,
    show(n+n+2)/2=n+1 by omega,ht,add_zero]
   omega
 rw[discMatrix,Matrix.updateRow_ne hi] at hne ⊢
 exact entry_cost h i j hne

theorem disc_lower(h:∀i,F.coeff i≠0 →
  envelope a q p i≤6*rootMultiplicity α (F.coeff i))
  (ht:envelope a q p (n+1)=0)
  (hn:(discMatrix n F).det≠0):
  2*area (envelope a q p) n≤6*rootMultiplicity α ((discMatrix n F).det):=by
 let M:=discMatrix n F
 let v:=envelope a q p
 let D:=(2*area v n+5)/6
 have hh:(Polynomial.X-C α)^D∣(discMatrix n F).det:=by
  rw[Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  change (Polynomial.X-C α)^D∣ ∏j,M (σ j) j
  by_cases hx:(∏j,M (σ j) j)=0
  · rw[hx];exact dvd_zero _
  have hc:=sum_le_sum fun j (_:j∈univ)=>
   disc_entry_cost h ht (σ j) j (prod_ne_zero_iff.mp hx j (mem_univ j))
  rw[sum_add_distrib,←mul_sum,col_sum,Equiv.sum_comp σ (fun i=>row (envelope a q p) i.val),
   Fin.sum_univ_eq_sum_range,row_sum] at hc
  let b:=fun j=>rootMultiplicity α (M (σ j) j)
  have hs:D≤ ∑j,b j:=by
   unfold D v b M
   omega
  apply(pow_dvd_pow _ hs).trans
  rw[←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun j _=>pow_rootMultiplicity_dvd _ _
 have hz:=(le_rootMultiplicity_iff hn).mpr hh
 unfold D v at hz
 omega

theorem energy_tight(g:Samples pin msg d A)(hp:Regular F)
  (h:F.natDegree=n+1)(hn:(n+1:k[X])≠0)
  (hc:height d F=d*(n+1)+T):
  ∑i,energy n F (pin i) (msg i)≤d*n*(n+1)+(2*n)*T:=by
 have hz:=resultant_ne_zero_of_fraction_isCoprime F (derivative F) (by
  rw[←derivative_map];exact hp.2)
 rw[h,(top_derivative h hn).2,disc_restore] at hz
 have hx:=right_ne_zero_of_mul hz
 refine(g.roots _ _ hx ?_).trans (disc_upper hc)
 intro i
 rw[←disc_taylor h hn (C (msg i))] at hx ⊢
 rw[←le_rootMultiplicity_iff hx]
 have h₀ (j:ℕ) (hj:(taylor (C (msg i)) F).coeff j≠0):
   envelope (tag (pin i) (msg i) 1 1 F) (tag (pin i) (msg i) 2 1 F)
    (tag (pin i) (msg i) 3 2 F) j ≤
     6*rootMultiplicity (pin i) ((taylor (C (msg i)) F).coeff j):=by
  have:=tag_upper (pin i) 1 1 hj
  have:=tag_upper (pin i) 2 1 hj
  have:=tag_upper (pin i) 3 2 hj
  unfold envelope
  omega
 have ht:envelope (tag (pin i) (msg i) 1 1 F) (tag (pin i) (msg i) 2 1 F)
    (tag (pin i) (msg i) 3 2 F) (n+1)=0:=by
  have:=tag_bound (pin i) (msg i) 1 1 hp.1
  have:=tag_bound (pin i) (msg i) 2 1 hp.1
  have:=tag_bound (pin i) (msg i) 3 2 hp.1
  unfold envelope
  omega
 have hw:=disc_lower h₀ ht hx
 unfold energy fuel
 omega

end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n t T L h H A l r M R:ℕ}{F G P B:k[X][X]}{U:k[X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def copies(r:ℕ)(P:k[X][X]):=if r=1 then P else P*P

theorem copies_ne(hf:F≠0)(r:ℕ):copies r F≠0:=by
 unfold copies
 split
 · exact hf
 exact mul_ne_zero hf hf

theorem copies_deg(hf:F≠0)(hr:r=1∨r=2):
  (copies r F).natDegree=r*F.natDegree:=by
 rcases hr with rfl|rfl<;>simp[copies,natDegree_mul hf hf,two_mul]

theorem copies_height(hf:F≠0)(hr:r=1∨r=2):
  height d (copies r F)=r*height d F:=by
 rcases hr with rfl|rfl<;>simp[copies,height_mul d hf hf,two_mul]

theorem copies_tag(hf:F≠0)(hr:r=1∨r=2)(α β:k)(a b:ℕ):
  tag α β a b (copies r F)=r*tag α β a b F:=by
 rcases hr with rfl|rfl<;>simp[copies,tag_mul _ _ _ _ hf hf,two_mul]

theorem prim_split(reg:∀P:k[X][X],Irreducible P→0<P.natDegree →
   P.natDegree≤R→Regular P) (hf:F.IsPrimitive) (hd:F.natDegree≤R):
  Regular F∨ ∃P B:k[X][X],Regular P∧0<P.natDegree∧B.IsPrimitive∧F=P*(P*B):=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact(hf.ne_zero rfl).elim
 | unit u hu=>
  obtain⟨v,hv⟩:=(hu.map (Polynomial.mapRingHom (baseMap k))).exists_left_inv
  exact .inl ⟨hf,v,0,by rw[zero_mul,add_zero];exact hv⟩
 | mul G P hg hp ih=>
  have hp':=isPrimitive_of_dvd hf (dvd_mul_right P G)
  have hg':=isPrimitive_of_dvd hf (dvd_mul_left G P)
  have hn:0<P.natDegree:=by
   by_contra! h
   have he:=eq_C_of_natDegree_eq_zero (by omega:P.natDegree=0)
   have hh:=hp' (P.coeff 0) (show C (P.coeff 0)∣P from dvd_of_eq he.symm)
   exact hp.not_isUnit (he.symm ▸ hh.map C)
  rw[natDegree_mul hp.ne_zero hg] at hd
  have hreg:=reg P hp hn (by omega)
  by_cases he:P∣G
  · obtain⟨B,rfl⟩:=he
    exact .inr ⟨P,B,hreg,hn,isPrimitive_of_dvd hg' (dvd_mul_left ..),rfl⟩
  rcases ih hg' (by omega) with hr|⟨Q,B,hq,h₀,hb,rfl⟩
  · left
    refine⟨hf,?_⟩
    rw[Polynomial.map_mul]
    apply hreg.2.mul hr.2
    exact(base_irreducible hp hn.ne').coprime_iff_not_dvd.mpr
     (fun h=>he (hp'.dvd_of_fraction_map_dvd_fraction_map h))
  exact .inr ⟨Q,P*B,hq,h₀,hp'.mul hb,by ac_rfl⟩

theorem decompose(reg:∀P:k[X][X],Irreducible P→0<P.natDegree →
   P.natDegree≤R→Regular P) (hf:F≠0) (hd:F.natDegree≤R):
  F.natDegree=0 ∨
  (∃(U:k[X])(r:ℕ)(P:k[X][X]),U≠0∧(r=1∨r=2)∧Regular P ∧
    0<P.natDegree∧F=C U*copies r P) ∨
  (∃(U:k[X])(P B:k[X][X]),U≠0∧P.IsPrimitive∧0<P.natDegree ∧
    B.IsPrimitive∧0<B.natDegree∧F=C U*(P*(P*B))):=by
 by_cases hz:F.natDegree=0
 · exact .inl hz
 right
 have hu:F.content≠0:=by
  intro h₀
  exact hf ((eq_C_content_mul_primPart F).trans (by rw[h₀,map_zero,zero_mul]))
 have hF:F.natDegree=F.primPart.natDegree:=by
  conv_lhs=>rw[eq_C_content_mul_primPart F]
  rw[natDegree_mul (C_ne_zero.mpr hu) (isPrimitive_primPart F).ne_zero,natDegree_C,zero_add]
 rcases prim_split reg (isPrimitive_primPart F) (by omega) with hr|⟨P,B,hp,h₀,hb,he⟩
 · exact .inl ⟨_,1,_,hu,.inl rfl,hr,by omega,eq_C_content_mul_primPart F⟩
 by_cases he':B.natDegree=0
 · have hu':=eq_C_of_natDegree_eq_zero he'
   have hm:B.coeff 0≠0:=by intro hy;exact hb.ne_zero (hu'.trans (by rw[hy,map_zero]))
   refine .inl ⟨_,2,P,mul_ne_zero hu hm,.inr rfl,hp,h₀,?_⟩
   refine(eq_C_content_mul_primPart F).trans ?_
   rw[he,map_mul,show copies 2 P=P*P by rfl,←hu']
   ac_rfl
 exact .inr ⟨_,P,B,hu,hp.1,h₀,hb,by omega,
  (eq_C_content_mul_primPart F).trans (by rw[he])⟩
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n t T L h H A l r M R:ℕ}{F G P B:k[X][X]}{U:k[X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def cap16(l:ℕ):=if l=3 then 10 else 7
def floor16(l:ℕ):=if l=3 then 1805200 else 1804200
def level16(l L:ℕ):=L+(if l=3 then (L-1787000+1)/2 else (L-1782000+2)/3)
def due16(l:ℕ):=if l=3 then due3 else due4

def peak16(l a q p:ℕ):=
 min 10 (min (l+a) (min (l-3+q) (if l=3 then 10 else (p+14)/3)))

def catch16(l:ℕ)(F:k[X][X])(α β:k):=
 peak16 l (tag α β 1 1 F) (tag α β 2 1 F) (tag α β 3 2 F)

theorem peak16_mono(l:ℕ){a q p b s y:ℕ}(ha:a≤b)(hq:q≤s)(hp:p≤y):
  peak16 l a q p≤peak16 l b s y:=by
 unfold peak16
 refine min_le_min le_rfl (min_le_min (Nat.add_le_add_left ha _) (min_le_min
  (Nat.add_le_add_left hq _) ?_))
 split<;>omega

theorem caught16(hl:l=3∨l=4)(hf:F≠0)(hr:F.natDegree≤R)
  (hv:∀j,j≤R→(Polynomial.X-C α)^(due16 l n j)∣(taylor (C β) F).coeff j):
  10≤10-n+catch16 l F α β:=by
 obtain⟨i,hi,h₁⟩:=tag_best α β 1 1 hf
 obtain⟨j,hj,h₂⟩:=tag_best α β 2 1 hf
 obtain⟨r,hr',h₃⟩:=tag_best α β 3 2 hf
 have ev (j:ℕ) (hj:(taylor (C β) F).coeff j≠0):
   due16 l n j≤rootMultiplicity α ((taylor (C β) F).coeff j):=
  (le_rootMultiplicity_iff hj).mpr (hv _ ((le_natDegree_of_ne_zero hj).trans (by rwa[natDegree_taylor])))
 have hx:=ev i hi
 have hy:=ev j hj
 have hz:=ev r hr'
 unfold catch16 peak16
 rcases hl with rfl | rfl<;>simp only[due16,due3,due4,ite_true,ite_false,
  show ¬ (4:ℕ)=3 by decide] at hx hy hz ⊢<;>omega

theorem mass16(g:Samples pin msg d A)(hl:l=3∨l=4)(hf:F≠0)(hr:F.natDegree≤R)
  (hv:∀i j,j≤R→(Polynomial.X-C (pin i))^(due16 l (μ i) j) ∣
   (taylor (C (msg i)) F).coeff j):
  10*262144≤(∑i,(10-μ i)) + ∑i,catch16 l F (pin i) (msg i):=by
 have hc:=sum_le_sum fun i (_:i∈univ)=>caught16 hl hf hr (hv i)
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib] at hc
 exact hc

structure Coin16 where
 den:ℕ
 base:ℕ
 slope:ℕ
 cost:ℕ
 mark:ℕ

def Coin16.test(b:Coin16)(l r n:ℕ):=
 decide (b.den≤b.slope) &&
 ((List.range (n+2)).all fun q=>
  (List.range (q+1)).all fun a=>
   (List.range (2*q+1)).all fun p=>
    !decide (q≤2*a∧3*q≤2*p∧p≤3*a∧p≥a+q) ||
     ((List.range 10).all fun v=>decide
      (b.den*peak16 l (v+r*a) (2*v+r*q) (3*v+r*p)≤b.base+b.slope*v+
        b.cost*fuel n a q p+b.mark*(if q=n+1 then 1 else 0))))

variable{b:Coin16}

theorem Coin16.atPoint(ok:b.test l r n=true)(hu:U≠0)(hr:r=1∨r=2)
  (hp:P.IsPrimitive)(hs:P.natDegree=n+1)(α β:k):
  b.den*catch16 l (C U*copies r P) α β ≤
   b.base+b.slope*rootMultiplicity α U+b.cost*energy n P α β+b.mark*full n P α β:=by
 simp only[test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
 by_cases hv:10≤rootMultiplicity α U
 · have h:=Nat.mul_le_mul ok.1 hv
   apply(Nat.mul_le_mul_left _ (show catch16 l (C U*copies r P) α β≤10 from min_le_left ..)).trans
   omega
 obtain⟨ha,hq,hp',h₁,h₂,h₃⟩:=profile α β hp.ne_zero
 have hb:=tag_bound α β 2 1 hp
 have h:=ok.2 _ (by omega:tag α β 2 1 P<n+2) _
  (by omega:tag α β 1 1 P<tag α β 2 1 P+1) _
  (by omega:tag α β 3 2 P<2*tag α β 2 1 P+1)
 have hf:=And.intro hq (And.intro hp' (And.intro h₁ h₃))
 rw[decide_eq_true hf] at h
 simp only[Bool.not_true,Bool.false_or,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
 simp only[catch16,tag_mul _ _ _ _ (C_ne_zero.mpr hu) (copies_ne hp.ne_zero r),
  tag_C _ _ _ _ hu,copies_tag hp.ne_zero hr,one_mul]
 exact h _ (by omega:rootMultiplicity α U<10)
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n t T L h H A l r M R:ℕ}{F G P B:k[X][X]}{U:k[X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def Bond16(b:Coin16)(l r n A H:ℕ):Prop:=
 b.test l r n=true ∧
 ∀(h c T L w:ℕ),h≤H→c+r*T+(l+r*(n+1))*(131071+h)≤L →
  b.den*(10*262144)≤b.den*w+(262144*b.base+b.slope*c+
   b.cost*((131071+h)*n*(n+1)+(2*n)*T)+b.mark*(262144-A+(131071+h)+T)) →
  floor16 l≤w+level16 l L+22*(H-h)

def Chain16(l k A H u s t:ℕ):Prop:=
 (∀(v f g:ℕ),f≤1→ g≤1→let y:=k-3+2*f+g
  peak16 l (v+y) (2*v+y) (3*v+2*y)≤u+v+s*f+t*g) ∧
 ∀(h c T V L w:ℕ),h≤H→c+2*T+V+(l+k)*(131071+h)≤L →
  10*262144≤w+(262144*u+c+s*(262144-A+(131071+h)+T)+t*(262144-A+(131071+h)+V)) →
  floor16 l≤w+level16 l L+22*(H-h)

private theorem bond16_3_1_0(hH:980≤H):
  ∃b,Bond16 b 3 1 0 178305 H:=by
 refine⟨⟨1,3,1,0,1⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_1(hH:980≤H):
  ∃b,Bond16 b 3 1 1 178305 H:=by
 refine⟨⟨2,8,2,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_2(hH:980≤H):
  ∃b,Bond16 b 3 1 2 178305 H:=by
 refine⟨⟨4,18,4,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_3(hH:980≤H):
  ∃b,Bond16 b 3 1 3 178305 H:=by
 refine⟨⟨6,30,6,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_4(hH:980≤H):
  ∃b,Bond16 b 3 1 4 178305 H:=by
 refine⟨⟨7,34,8,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_5(hH:980≤H):
  ∃b,Bond16 b 3 1 5 178305 H:=by
 refine⟨⟨8,39,10,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_6(hH:980≤H):
  ∃b,Bond16 b 3 1 6 178305 H:=by
 refine⟨⟨9,45,12,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_7(hH:980≤H):
  ∃b,Bond16 b 3 1 7 178305 H:=by
 refine⟨⟨10,52,14,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_8(hH:980≤H):
  ∃b,Bond16 b 3 1 8 178305 H:=by
 refine⟨⟨1,9,1,0,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_1_9(hH:980≤H):
  ∃b,Bond16 b 3 1 9 178305 H:=by
 refine⟨⟨12,69,18,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_2_0(hH:980≤H):
  ∃b,Bond16 b 3 2 0 178305 H:=by
 refine⟨⟨1,3,1,0,2⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_2_1(hH:980≤H):
  ∃b,Bond16 b 3 2 1 178305 H:=by
 refine⟨⟨1,5,1,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_2_2(hH:980≤H):
  ∃b,Bond16 b 3 2 2 178305 H:=by
 refine⟨⟨7,42,8,2,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_2_3(hH:980≤H):
  ∃b,Bond16 b 3 2 3 178305 H:=by
 refine⟨⟨4,24,5,1,4⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_3_2_4(hH:980≤H):
  ∃b,Bond16 b 3 2 4 178305 H:=by
 refine⟨⟨3,17,6,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_0(hH:980≤H):
  ∃b,Bond16 b 4 1 0 178305 H:=by
 refine⟨⟨1,4,1,0,1⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_1(hH:980≤H):
  ∃b,Bond16 b 4 1 1 178305 H:=by
 refine⟨⟨2,10,2,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_2(hH:980≤H):
  ∃b,Bond16 b 4 1 2 178305 H:=by
 refine⟨⟨1,6,1,0,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_3(hH:980≤H):
  ∃b,Bond16 b 4 1 3 178305 H:=by
 refine⟨⟨1,6,1,0,1⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_4(hH:980≤H):
  ∃b,Bond16 b 4 1 4 178305 H:=by
 refine⟨⟨7,40,8,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_5(hH:980≤H):
  ∃b,Bond16 b 4 1 5 178305 H:=by
 refine⟨⟨1,8,1,0,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_1_6(hH:980≤H):
  ∃b,Bond16 b 4 1 6 178305 H:=by
 refine⟨⟨9,53,12,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_2_0(hH:980≤H):
  ∃b,Bond16 b 4 2 0 178305 H:=by
 refine⟨⟨1,4,1,0,2⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_2_1(hH:980≤H):
  ∃b,Bond16 b 4 2 1 178305 H:=by
 refine⟨⟨2,12,2,1,0⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

private theorem bond16_4_2_2(hH:980≤H):
  ∃b,Bond16 b 4 2 2 178305 H:=by
 refine⟨⟨1,7,1,0,1⟩,by decide+kernel,?_⟩
 intro h c T L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 dsimp only at hx
 omega

theorem bonds16(hH:980≤H)(hl:l=3∨l=4)(hr:r=1∨r=2)
  (hk:r*(n+1)≤cap16 l):∃b,Bond16 b l r n 178305 H:=by
 rcases hl with rfl|rfl<;>rcases hr with rfl|rfl
 · simp only[cap16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide] at hk
   have hmax:n≤9:=by omega
   interval_cases n
   · exact bond16_3_1_0 hH
   · exact bond16_3_1_1 hH
   · exact bond16_3_1_2 hH
   · exact bond16_3_1_3 hH
   · exact bond16_3_1_4 hH
   · exact bond16_3_1_5 hH
   · exact bond16_3_1_6 hH
   · exact bond16_3_1_7 hH
   · exact bond16_3_1_8 hH
   · exact bond16_3_1_9 hH
 · simp only[cap16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide] at hk
   have hmax:n≤4:=by omega
   interval_cases n
   · exact bond16_3_2_0 hH
   · exact bond16_3_2_1 hH
   · exact bond16_3_2_2 hH
   · exact bond16_3_2_3 hH
   · exact bond16_3_2_4 hH
 · simp only[cap16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide] at hk
   have hmax:n≤6:=by omega
   interval_cases n
   · exact bond16_4_1_0 hH
   · exact bond16_4_1_1 hH
   · exact bond16_4_1_2 hH
   · exact bond16_4_1_3 hH
   · exact bond16_4_1_4 hH
   · exact bond16_4_1_5 hH
   · exact bond16_4_1_6 hH
 · simp only[cap16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide] at hk
   have hmax:n≤2:=by omega
   interval_cases n
   · exact bond16_4_2_0 hH
   · exact bond16_4_2_1 hH
   · exact bond16_4_2_2 hH

private theorem chain16_3_3(hH:980≤H):
  ∃u s t,Chain16 3 3 178305 H u s t:=by
 refine⟨3,2,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_4(hH:980≤H):
  ∃u s t,Chain16 3 4 178305 H u s t:=by
 refine⟨4,2,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_5(hH:980≤H):
  ∃u s t,Chain16 3 5 178305 H u s t:=by
 refine⟨6,1,0,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_6(hH:980≤H):
  ∃u s t,Chain16 3 6 178305 H u s t:=by
 refine⟨6,1,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_7(hH:980≤H):
  ∃u s t,Chain16 3 7 178305 H u s t:=by
 refine⟨7,1,0,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_8(hH:980≤H):
  ∃u s t,Chain16 3 8 178305 H u s t:=by
 refine⟨7,1,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_9(hH:980≤H):
  ∃u s t,Chain16 3 9 178305 H u s t:=by
 refine⟨8,1,0,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_3_10(hH:980≤H):
  ∃u s t,Chain16 3 10 178305 H u s t:=by
 refine⟨8,1,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_4_3(hH:980≤H):
  ∃u s t,Chain16 4 3 178305 H u s t:=by
 refine⟨5,1,0,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_4_4(hH:980≤H):
  ∃u s t,Chain16 4 4 178305 H u s t:=by
 refine⟨5,1,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_4_5(hH:980≤H):
  ∃u s t,Chain16 4 5 178305 H u s t:=by
 refine⟨6,2,0,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_4_6(hH:980≤H):
  ∃u s t,Chain16 4 6 178305 H u s t:=by
 refine⟨7,1,0,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

private theorem chain16_4_7(hH:980≤H):
  ∃u s t,Chain16 4 7 178305 H u s t:=by
 refine⟨7,1,1,?_,?_⟩
 · intro v f g hf hg y
   simp only[peak16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
   unfold y
   omega
 intro h c T V L w hh hm hx
 simp only[floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide]
 omega

theorem chains16(hH:980≤H)(hl:l=3∨l=4)(hmin:3≤t)
  (hmax:t≤cap16 l):∃u s z,Chain16 l t 178305 H u s z:=by
 rcases hl with rfl|rfl
 · have hx:t≤10:=hmax
   interval_cases t
   · exact chain16_3_3 hH
   · exact chain16_3_4 hH
   · exact chain16_3_5 hH
   · exact chain16_3_6 hH
   · exact chain16_3_7 hH
   · exact chain16_3_8 hH
   · exact chain16_3_9 hH
   · exact chain16_3_10 hH
 · have hx:t≤7:=hmax
   interval_cases t
   · exact chain16_4_3 hH
   · exact chain16_4_4 hH
   · exact chain16_4_5 hH
   · exact chain16_4_6 hH
   · exact chain16_4_7 hH

end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n t T L h H A l r M R:ℕ}{F G P B:k[X][X]}{U:k[X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem pair16(g:Samples pin msg d A){u s z:ℕ}
  (chain:Chain16 l (2*(n+1)+(t+1)) A H u s z)
  (hu:U≠0)(hp:P.IsPrimitive)(hn:P.natDegree=n+1)
  (hb:B.IsPrimitive)(ht:B.natDegree=t+1)(α β:k):
  catch16 l (C U*(P*(P*B))) α β ≤
   u+rootMultiplicity α U+s*full n P α β+z*full t B α β:=by
 have best (rowY:k[X][X]) (a:ℕ) (hy:rowY.IsPrimitive) (ha:rowY.natDegree=a+1):
   full a rowY α β≤1∧tag α β 1 1 rowY≤a+full a rowY α β∧tag α β 2 1 rowY≤a+full a rowY α β ∧
    tag α β 3 2 rowY≤2*(a+full a rowY α β):=by
  obtain⟨h₁,_,_,_,h₂,_⟩:=profile α β hy.ne_zero
  have h₃:=tag_bound α β 2 1 hy
  unfold full
  split<;>omega
 obtain⟨hs,h₁,h₂,h₃⟩:=best P n hp hn
 obtain⟨hz,k₁,k₂,k₃⟩:=best B t hb ht
 refine le_trans ?_ (chain.1 _ _ _ hs hz)
 simp only[catch16,tag_mul _ _ _ _ (C_ne_zero.mpr hu) (mul_ne_zero hp.ne_zero
  (mul_ne_zero hp.ne_zero hb.ne_zero)),tag_mul _ _ _ _ hp.ne_zero (mul_ne_zero hp.ne_zero hb.ne_zero),
  tag_mul _ _ _ _ hp.ne_zero hb.ne_zero,tag_C _ _ _ _ hu]
 exact peak16_mono l (by omega) (by omega) (by omega)

variable[CharP k 2130706433]

theorem mixed16(g:Samples pin msg (131071+h) 178305)(hH:980≤H)
  (hh:h≤H)(hl:l=3∨l=4)(hu:U≠0)
  (hp:P.IsPrimitive)(hn:P.natDegree=n+1)(hb:B.IsPrimitive)(ht:B.natDegree=t+1)
  (hr:(C U*(P*(P*B))).natDegree≤cap16 l)
  (hm:height (131071+h) (C U*(P*(P*B)))+(131071+h)*l≤L)
  (hw:10*262144≤M + ∑i,catch16 l (C U*(P*(P*B))) (pin i) (msg i)):
  floor16 l≤M+level16 l L+22*(H-h):=by
 have hv:=mul_ne_zero hp.ne_zero hb.ne_zero
 have hq:=mul_ne_zero hp.ne_zero hv
 rw[natDegree_mul (C_ne_zero.mpr hu) hq,natDegree_C,natDegree_mul hp.ne_zero hv,
  natDegree_mul hp.ne_zero hb.ne_zero,hn,ht] at hr
 have hr':cap16 l≤10:=by unfold cap16;split<;>decide
 obtain⟨u,s,z,chain⟩:=chains16 (t:=2*(n+1)+(t+1)) hH hl (by omega) (by omega)
 have hs:=sum_le_sum fun i (_:i∈univ)=>pair16 g chain hu hp hn hb ht (pin i) (msg i)
 simp only[sum_add_distrib,sum_const,card_univ,g.size,smul_eq_mul,←mul_sum] at hs
 have hc:=g.roots U _ hu (fun i=>pow_rootMultiplicity_dvd U (pin i))
 have hp':=height_floor (131071+h) hp.ne_zero
 have hb':=height_floor (131071+h) hb.ne_zero
 rw[hn] at hp'
 rw[ht] at hb'
 have h₁:=(Nat.add_sub_of_le hp').symm
 have h₂:=(Nat.add_sub_of_le hb').symm
 have ha:=pencil_bound g hn (scalar (by omega)) h₁
 have hk:=pencil_bound g ht (scalar (by omega)) h₂
 refine chain.2 h U.natDegree (height (131071+h) P-(131071+h)*(n+1))
  (height (131071+h) B-(131071+h)*(t+1)) L M hh ?_ (hw.trans (Nat.add_le_add_left (hs.trans ?_) _))
 · rw[height_mul _ (C_ne_zero.mpr hu) hq,height_C _ hu,height_mul _ hp.ne_zero hv,
    height_mul _ hp.ne_zero hb.ne_zero] at hm
   apply le_trans _ hm
   conv_rhs=>rw[h₁,h₂]
   exact le_of_eq (by ring)
 · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc _) (Nat.mul_le_mul_left _ ha))
    (Nat.mul_le_mul_left _ hk)

theorem pure16(g:Samples pin msg (131071+h) 178305)(hH:980≤H)
  (hh:h≤H)(hl:l=3∨l=4)(hu:U≠0)(hr:r=1∨r=2)
  (hp:Regular P)(hn:P.natDegree=n+1)
  (hd:(C U*copies r P).natDegree≤cap16 l)
  (hm:height (131071+h) (C U*copies r P)+(131071+h)*l≤L)
  (hw:10*262144≤M + ∑i,catch16 l (C U*copies r P) (pin i) (msg i)):
  floor16 l≤M+level16 l L+22*(H-h):=by
 have hv:=copies_ne hp.1.ne_zero r
 rw[natDegree_mul (C_ne_zero.mpr hu) hv,natDegree_C,zero_add,copies_deg hp.1.ne_zero hr,hn] at hd
 obtain⟨b,hb,hc⟩:=bonds16 hH hl hr hd
 have hs:=sum_le_sum fun i (_:i∈univ)=>Coin16.atPoint hb hu hr hp.1 hn (pin i) (msg i)
 simp only[sum_add_distrib,sum_const,card_univ,g.size,smul_eq_mul,←mul_sum] at hs
 have ht:=height_floor (131071+h) hp.1.ne_zero
 rw[hn] at ht
 have he:=(Nat.add_sub_of_le ht).symm
 have hcap:cap16 l≤10:=by unfold cap16;split<;>decide
 have hy:n<10:=by rcases hr with rfl|rfl<;>omega
 have h₁:=g.roots U _ hu (fun i=>pow_rootMultiplicity_dvd U (pin i))
 have h₂:=energy_tight g hp hn (scalar hy) he
 have h₃:=pencil_bound g hn (scalar hy) he
 have hx:=Nat.mul_le_mul_left b.den hw
 rw[Nat.mul_add] at hx
 refine hc h U.natDegree (height (131071+h) P-(131071+h)*(n+1)) L M hh ?_
  (hx.trans (Nat.add_le_add_left (hs.trans ?_) _))
 · rw[height_mul _ (C_ne_zero.mpr hu) hv,height_C _ hu,copies_height hp.1.ne_zero hr] at hm
   apply le_trans _ hm
   conv_rhs=>rw[he]
   exact le_of_eq (by ring)
 · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₁) _)
    (Nat.mul_le_mul_left _ h₂)) (Nat.mul_le_mul_left _ h₃)

theorem plain16(g:Samples pin msg (131071+h) 178305)(hH:980≤H)
  (hl:l=3∨l=4)(hf:F≠0)(h₀:F.natDegree=0)
  (hm:height (131071+h) F+(131071+h)*l≤L)
  (hw:10*262144≤M + ∑i,catch16 l F (pin i) (msg i)):
  floor16 l≤M+level16 l L+22*(H-h):=by
 have he:=eq_C_of_natDegree_eq_zero h₀
 have hu:F.coeff 0≠0:=by intro hz;exact hf (he.trans (by rw[hz,map_zero]))
 have hv (i:ι):catch16 l F (pin i) (msg i)≤l+rootMultiplicity (pin i) (F.coeff 0):=by
  conv_lhs=>rw[he]
  unfold catch16 peak16
  rw[tag_C _ _ _ _ hu,one_mul]
  exact(min_le_right ..).trans (min_le_left ..)
 have ha:=sum_le_sum (fun i (_:i∈univ)=>hv i)
 simp only[sum_add_distrib,sum_const,card_univ,g.size,smul_eq_mul] at ha
 have hc:=g.roots (F.coeff 0) _ hu (fun i=>pow_rootMultiplicity_dvd (F.coeff 0) (pin i))
 rw[he,height_C _ hu] at hm
 rcases hl with rfl|rfl<;>simp only[floor16,level16,ite_true,ite_false,
  show ¬ (4:ℕ)=3 by decide]<;>omega

theorem collect16(g:Samples pin msg (131071+h) 178305)(hH:980≤H)
  (hh:h≤H)(hl:l=3∨l=4)(hf:F≠0)(hr:F.natDegree≤cap16 l)
  (hv:∀i j,j≤cap16 l→(Polynomial.X-C (pin i))^(due16 l (μ i) j) ∣
   (taylor (C (msg i)) F).coeff j)
  (hm:height (131071+h) F+(131071+h)*l≤L):
  floor16 l≤(∑i,(10-μ i))+level16 l L+22*(H-h):=by
 have hw:=mass16 g hl hf hr hv
 have hcap:cap16 l≤10:=by unfold cap16;split<;>decide
 rcases decompose (fun P hp ht hb=>regular_prime hp ht (hb.trans hcap)) hf hr with
  h₀|⟨U,r,P,hu,h₁,hp,hn,rfl⟩|⟨U,P,B,hu,hp,hn,hb,ht,rfl⟩
 · exact plain16 g hH hl hf h₀ hm hw
 · obtain⟨n,hn'⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
   exact pure16 g hH hh hl hu h₁ hp hn' hr hm hw
 obtain⟨n,hn'⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
 obtain⟨t,ht'⟩:=Nat.exists_eq_succ_of_ne_zero ht.ne'
 exact mixed16 g hH hh hl hu hp hn' hb ht' hr hm hw

theorem viaOdd3(g:Samples pin msg (131071+h) 178305)(hH:980≤H)
  (hh:h≤H)(hf:F≠0)(hr:F.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-C (pin i))^(due3 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height (131071+h) F+(131071+h)*3≤L):
  1805200≤(∑i,(10-μ i))+(L+(L-1787000+1)/2)+22*(H-h):=by
 have hx:=collect16 (μ:=μ) (L:=L) (l:=3) g hH hh Dp hf
 simp only[cap16,due16,floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide] at hx
 exact hx hr hv hm

theorem viaOdd4(g:Samples pin msg (131071+h) 178305)(hH:980≤H)
  (hh:h≤H)(hf:F≠0)(hr:F.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-C (pin i))^(due4 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height (131071+h) F+(131071+h)*4≤L):
  1804200≤(∑i,(10-μ i))+(L+(L-1782000+2)/3)+22*(H-h):=by
 have hx:=collect16 (μ:=μ) (L:=L) (l:=4) g hH hh Dp hf
 simp only[cap16,due16,floor16,level16,ite_true,ite_false,show ¬ (4:ℕ)=3 by decide] at hx
 exact hx hr hv hm

theorem lower15{p n w:ℕ}(hp:1805200≤p+(n+(n-1787000+1)/2)+22*w):
  1804200≤p+(n+(n-1782000+2)/3)+22*w:=by omega
end Aster71.Odd
end

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 36000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
def rate3:Rate:=⟨63200,36800,0,163200,
 fun i=>([0,21589000000,41632849600,66712502176,89207986594,110797330114,133916149850,154978233196,178027521600,200075656446,221735266240][i]?).getD 0,
 fun j i=>((if j=3 then [0,21589000000,43178000000,66712502176,88301502176,110797330114,133425004352,155014004352,178027521600,200137506528,221735266240] else if j=4 then [0,21589000000,43178000000,64767000000,89207986594,110797330114,132386330114,154978233196,178415973188,200075656446,221735266240] else [0,21589000000,43178000000,64767000000,86356000000,110797330114,133916149850,155505149850,178027521600,200075656446,221735266240])[i]?).getD 0,
 221735266240⟩

def rate3Rows:List Row:=[
  ⟨0,0,100000⟩,
  ⟨100000,36800,26400⟩,
  ⟨175466,12267,50933⟩,
  ⟨200000,21067,15731⟩,
  ⟨277331,12267,26399⟩,
  ⟨303730,12267,26398⟩,
  ⟨330128,12267,1865⟩,
  ⟨449760,7360,26400⟩,
  ⟨427762,9029,9707⟩,
  ⟨502560,7360,11680⟩]

theorem rate3Paid:Paid rate3 10 178305 132051:=
 checked (rows:=rate3Rows) (by decide+kernel)

def rate4:Rate:=⟨36000,24000,10000,126000,
 fun i=>([0,17271200000,32541668000,52464798752,70270392460,86698772228,104935524000,121831820048][i]?).getD 0,
 fun j i=>((if j=3 then [0,17271200000,34542400000,52464798752,69735998752,87007198752,104929597504,122200797504] else if j=4 then [0,17271200000,34542400000,51813600000,70270392460,87541592460,104812792460,122083992460] else [0,17271200000,34542400000,51813600000,69084800000,86698772228,104935524000,122206724000])[i]?).getD 0,
 122206724000⟩

def rate4Rows:List Row:=[
  ⟨0,0,80000⟩,
  ⟨80000,34000,12000⟩,
  ⟨137332,11334,34666⟩,
  ⟨160001,15333,18668⟩,
  ⟨206662,11334,11998⟩,
  ⟨236000,10000,16000⟩,
  ⟨259696,9692,4⟩]

theorem rate4Paid:Paid rate4 7 178305 132051:=
 checked (rows:=rate4Rows) (by decide+kernel)

end Aster71.Odd
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]{d n:ℕ}{F:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem cover3:Covers due3 rate3 100000 10 889600:=by
 intro m i j r a q p hi hj hr
 unfold due3 at hi hj hr
 change 889600≤63200*(2*q+j)+36800*(a+i)+0*(3*p+2*r)+100000*(10-m)
 omega

theorem collect3(g:Samples pin msg d 178305)(hd:d≤132051)(hf:F≠0)
  (hr:F.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-C (pin i))^(due3 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*3≤n):
  1831168≤(∑i,(10-μ i))+(n+(632*(n-13*132051)+999)/1000)+22*(132051-d):=by
 have hb:=barrier g hd rate3Paid hf hr cover3 hv hm
 change 233203302400+163200*(d*(10+3))≤221735266240+163200*n+100000*∑i,(10-μ i) at hb
 omega

theorem cover4:Covers due4 rate4 90000 10 628000:=by
 intro m i j r a q p hi hj hr
 unfold due4 at hi hj hr
 change 628000≤36000*(2*q+j)+24000*(a+i)+10000*(3*p+2*r)+90000*(10-m)
 omega

theorem collect4(g:Samples pin msg d 178305)(hd:d≤132051)(hf:F≠0)
  (hr:F.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-C (pin i))^(due4 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*4≤n):
  1818087≤(∑i,(10-μ i))+(n+(400*(n-13*132051)+999)/1000)+22*(132051-d):=by
 have hb:=barrier g hd rate4Paid hf hr cover4 hv hm
 change 164626432000+126000*(d*(7+4))≤122206724000+126000*n+90000*∑i,(10-μ i) at hb
 omega

end Aster71.Odd
end
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 36000
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]{d n:ℕ}{F:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def rateEight:Rate:=⟨63200,36800,0,163200,
 fun i=>([0,21589000000,41632849600,66712502176,89207986594,110797330114,133916149850,154978233196,178027521600][i]?).getD 0,
 fun j i=>((if j=3 then [0,21589000000,43178000000,66712502176,88301502176,110797330114,133425004352,155014004352,178027521600] else if j=4 then [0,21589000000,43178000000,64767000000,89207986594,110797330114,132386330114,154978233196,178415973188] else [0,21589000000,43178000000,64767000000,86356000000,110797330114,133916149850,155505149850,178027521600])[i]?).getD 0,
 178415973188⟩

def rateEightRows:List Row:=[
  ⟨0,0,100000⟩,
  ⟨100000,36800,26400⟩,
  ⟨175466,12267,50933⟩,
  ⟨200000,21067,15731⟩,
  ⟨277331,12267,26399⟩,
  ⟨303730,12267,26398⟩,
  ⟨330128,12267,1865⟩,
  ⟨449760,7360,26400⟩]

theorem rateEightPaid:Paid rateEight 8 178305 132051:=
 checked (rows:=rateEightRows) (by decide+kernel)

theorem coverEight:Covers due4 rateEight 100000 10 789600:=by
 intro m i j r a q p hi hj hr
 unfold due4 at hi hj hr
 change 789600≤63200*(2*q+j)+36800*(a+i)+0*(3*p+2*r)+100000*(10-m)
 omega

theorem evenCollect3(g:Samples pin msg d 178305)(hd:d≤132051)(hf:F≠0)
  (hr:F.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-C (pin i))^(due3 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*3≤n):
  1887000≤(∑i,(10-μ i))+(n+(632*(n-1558000)+999)/1000)+22*(132051-d):=by
 have hb:=barrier g hd rate3Paid hf hr cover3 hv hm
 change 233203302400+163200*(d*(10+3))≤221735266240+163200*n+100000*∑i,(10-μ i) at hb
 omega

theorem evenCollect4(g:Samples pin msg d 178305)(hd:d≤132051)(hf:F≠0)
  (hr:F.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-C (pin i))^(due4 (μ i) j)∣(taylor (C (msg i)) F).coeff j)
  (hm:height d F+d*4≤n):
  1887000≤(∑i,(10-μ i))+(n+(632*(n-1558000)+999)/1000)+22*(132051-d):=by
 have hb:=barrier g hd rateEightPaid hf hr coverEight hv hm
 change 206988902400+163200*(d*(8+4))≤178415973188+163200*n+100000*∑i,(10-μ i) at hb
 omega

end Aster71.Odd
end
