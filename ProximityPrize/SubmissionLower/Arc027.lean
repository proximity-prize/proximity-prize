-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc026
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Finiteness.Subalgebra
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
section
section
/-! The gain over the coefficient minimum at a translated label lies in the degree interval. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aOC(z:Φ)(hf:f≠0):taylor z f ≠0:=by simpa using hf
theorem aOG(hz:aMy v z 0)(hf:f≠0):score v 0 f≤score v 0 (taylor z f):=by
 refine aMZ (aOC z hf) fun i=> ?_
 rw[zero_mul,sub_zero,taylor_coeff,eval_eq_sum_range]
 refine aMy.sum fun j _=> ?_
 rw[hasseDeriv_coeff]
 exact(((aMy.nat v _).mul (v.plain f _)).mul (hz.pow _)).mono (by simp)
theorem aHm(hz:aMy v z 0)(hf:f≠0):score v 0 (taylor z f)=score v 0 f:=by
 apply le_antisymm _ (aOG hz hf)
 simpa only[taylor_taylor,neg_add_cancel,taylor_zero] using
  aOG hz.neg (aOC z hf)
def aaK(v:abn Φ)(μ:ℚ)(z:Φ)(f:Polynomial Φ):=
 score v μ (taylor z f)-score v 0 f
theorem aN1(hz:aMy v z 0)(hm:0≤μ)(hf:f≠0):0≤aaK v μ z f:=by
 rw[aaK,sub_nonneg,←aHm hz hf]
 exact v.low hm (aOC z hf)
theorem aNZ(hz:aMy v z 0)(hm:0≤μ)(hf:f≠0):aaK v μ z f≤μ*f.natDegree:=by
 have h:=v.high hm (aOC z hf)
 rw[natDegree_taylor,aHm hz hf] at h
 exact sub_le_iff_le_add'.mpr h
theorem aN0(v:abn Φ)(μ:ℚ)(z:Φ)(hf:f≠0)(hg:g≠0):
  aaK v μ z (f*g)=aaK v μ z f+aaK v μ z g:=by
 unfold aaK
 rw[taylor_mul,v.product μ (aOC z hf) (aOC z hg),v.product 0 hf hg]
 ring
theorem aOp(v:abn Φ)(μ:ℚ)(hx:x≠0):score v μ (C x)=v.val x:=by
 have hn:C x≠0:=C_ne_zero.mpr hx
 obtain⟨i,hi,he,_⟩:=v.first μ hn
 have hi₀:i=0:=Nat.eq_zero_of_le_zero ((le_natDegree_of_ne_zero hi).trans_eq (natDegree_C _))
 simpa[hi₀] using he.symm
theorem aNX(v:abn Φ)(μ:ℚ)(z:Φ)(hx:x≠0):aaK v μ z (C x)=0:=by
 rw[aaK,taylor_C,aOp v _ hx,aOp v _ hx,sub_self]
end aaa.Gauge
end
end
section
/-! The ordinary and weighted Gauss orders decompose over the monic factors. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aN6(L:Polynomial Φ→ℚ)(hm:∀f g,f≠0→ g≠0→ L (f*g)=L f+L g)
  (hh:h≠0):
  L h=L (C h.leadingCoeff)+∑f∈parts h,(agW h f:ℚ)*L f:=by
 have hu:L 1=0:=by
  have he:=hm 1 1 one_ne_zero one_ne_zero
  rw[one_mul] at he
  linarith
 have hf (f) (h₁:f∈parts h):f≠0:=(good hh h₁).1.ne_zero
 have hp (f:Polynomial Φ) (hn:f≠0) (i:ℕ):L (f^i)=i*L f:=by
  induction i with
  | zero=>simp[hu]
  | succ i ih=>
   rw[pow_succ,hm _ _ (pow_ne_zero _ hn) hn,ih,Nat.cast_succ,add_mul,one_mul]
 have hm' (s:Finset (Polynomial Φ)) (hs:s⊆parts h):
   (∏f∈s,f^agW h f)≠0:=prod_ne_zero_iff.mpr fun f h₁=>pow_ne_zero _ (hf _ (hs h₁))
 have ha (s:Finset (Polynomial Φ)) (hs:s⊆parts h):
   L (∏f∈s,f^agW h f)=∑f∈s,(agW h f:ℚ)*L f:=by
  induction s using Finset.induction_on with
  | empty=>simp[hu]
  | @insert f I hi ih=>
   have hn:=hf f (hs (mem_insert_self ..))
   have hs':=(insert_subset_iff.mp hs).2
   rw[prod_insert hi,sum_insert hi,hm _ _ (pow_ne_zero _ hn) (hm' I hs'),ih hs',hp f hn]
 conv=>lhs;rw[←rebuild h]
 rw[hm _ _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)) (hm' _ le_rfl),ha _ le_rfl]
theorem aOq(v:abn Φ)(hh:h≠0):
  score v 0 h=v.val h.leadingCoeff+∑f∈parts h,(agW h f:ℚ)*score v 0 f:=by
 rw[aN6 (score v 0) (fun _ _=>v.product 0) hh,
  aOp v _ (leadingCoeff_ne_zero.mpr hh)]
theorem aN2(v:abn Φ)(μ:ℚ)(z:Φ)(hh:h≠0):
  aaK v μ z h=∑f∈parts h,(agW h f:ℚ)*aaK v μ z f:=by
 rw[aN6 (aaK v μ z) (fun _ _=>aN0 v μ z) hh,
  aNX v _ _ (leadingCoeff_ne_zero.mpr hh),zero_add]
theorem aN7(v:abn Φ)(hm:Monic f):score v 0 f≤0:=by
 have hh:=v.plain f f.natDegree
 rw[coeff_natDegree,hm.leadingCoeff] at hh
 exact(hh one_ne_zero).trans_eq v.one
end aaa.Gauge
end
end
section
/-! The discrete clipped ramp after a fractional displacement dominates its telescoping interpolation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def aOe(β:ℚ)(i:ℕ):=max 0 (β-i)
def aOu(β:ℚ)(n:ℕ):= ∑i∈range n,aOe β i
theorem aOg(β:ℚ)(i:ℕ):0≤aOe β i:=le_max_left _ _
theorem ramp_ge'(β:ℚ)(i:ℕ):β-i≤aOe β i:=le_max_right _ _
theorem aOj(h:β≤n):aOe β n=0:=
 max_eq_left (sub_nonpos.mpr h)
theorem aOh(h:0≤β):aOe β 0=β:=by simp[aOe,h]
theorem aOi(ha:0≤α)(ha':α≤1)(β:ℚ)(i:ℕ):
  α*(aOe β i-aOe β (i+1))≤aOe β i-aOe (β-α) i:=by
 have h₁:=mul_le_mul_of_nonneg_left (ramp_ge' β i) (sub_nonneg.mpr ha')
 have h₂:=mul_le_mul_of_nonneg_left (ramp_ge' β (i+1)) ha
 rw[Nat.cast_add,Nat.cast_one] at h₂
 have h₃:aOe (β-α) i≤(1-α)*aOe β i+α*aOe β (i+1):=
  max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (aOg _ _))
   (mul_nonneg ha (aOg _ _))) (by linarith only[h₁,h₂])
 linarith only[h₃]
theorem aNS(ha:0≤α)(ha':α≤1)(hb:0≤β)(hb':β≤n):
  α*β≤aOu β n-aOu (β-α) n:=by
 have hx:=sum_le_sum (s:=range n) (fun i _=>aOi ha ha' β i)
 rw[←mul_sum,sum_range_sub',aOh hb,aOj hb',sub_zero,sum_sub_distrib] at hx
 exact hx
theorem aOx(β:ℚ)(h:m≤n):aOu β m≤aOu β n:=
 sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _=>aOg _ _)
theorem aOv(h:m≤n):aOu m m=aOu m n:=by
 apply sum_subset (range_mono h)
 intro i _ hi
 exact aOj (by exact_mod_cast (not_lt.mp (mt mem_range.mpr hi)))
theorem aOy(hb:0≤β)(m n:ℕ):
  aOu (m+β) (m+n)=aOu m m+m*β+aOu β n:=by
 have he (i:ℕ) (hi:i∈range m):aOe (m+β) i=aOe m i+β:=by
  have h:(i:ℚ)≤m:=by exact_mod_cast (mem_range.mp hi).le
  rw[aOe,aOe,max_eq_right (by linarith),max_eq_right (by linarith)]
  ring
 have hh (i:ℕ):aOe (m+β) (m+i)=aOe β i:=by
  rw[aOe,aOe,Nat.cast_add,add_sub_add_left_eq_sub]
 rw[aOu,sum_range_add,sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
 simp_rw [hh]
 rfl
end aaa.Gauge
end
end
section
/-! Fractional ramp inequality and a valuation bound using a row and column potential. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aOf(h:i≤j)(α β:ℚ):
  aOe (α+β) j≤aOe α (j-i)+aOe β i:=by
 refine max_le (add_nonneg (aOg _ _) (aOg _ _)) ?_
 have h₁:=ramp_ge' α (j-i)
 rw[Nat.cast_sub h] at h₁
 linarith only[h₁,ramp_ge' β i]
theorem aOw(ha:0≤α)(ha':α≤m)(hb:0≤β)(hb':β≤n):
  ∃c:ℕ,c≤m∧α*β≤aOu (c+β) (m+n)-aOu c m-aOu (β-(α-c)) n:=by
 let c:= ⌊α⌋₊
 have hc:(c:ℚ)≤α:=Nat.floor_le ha
 have hcm:c≤m:=by exact_mod_cast hc.trans ha'
 have h₁:=aNS (sub_nonneg.mpr hc) (show α-c≤1 by
  have h:α<(c:ℚ)+1:=Nat.lt_floor_add_one α
  linarith) hb hb'
 have h₂:=aOx (c+β) (Nat.add_le_add_right hcm n)
 rw[aOy hb] at h₂
 refine⟨c,hcm,?_⟩
 rw[←aOv hcm]
 linarith only[h₁,h₂]
theorem aNQ(M:Matrix (Fin m) (Fin m) Φ)(r c:Fin m→ℚ)
  (h:∀i j,aMy v (M i j) (r i+c j)):
  aMy v M.det ((∑i,r i)+∑i,c i):=by
 rw[Matrix.det_apply']
 apply aMy.sum
 intro σ _
 have hp:=aMy.prod (I:=univ) (b₀:=fun i=>M (σ i) i) (b₁:=fun i=>r (σ i)+c i)
  (fun i _=>h (σ i) i)
 rw[sum_add_distrib,Equiv.sum_comp σ r] at hp
 exact((aMy.int v _).mul hp).mono (by simp)
theorem aOo(α μ:ℚ)(m:ℕ):
  (∑i:Fin m,μ*aOe α i)=μ*aOu α m:=by
 rw[←mul_sum,aOu,←Fin.sum_univ_eq_sum_range]
theorem aNO(α μ γ:ℚ)(m:ℕ):
  (∑i:Fin m,(γ-μ*aOe α i))=m*γ-μ*aOu α m:=by
 rw[sum_sub_distrib,aOo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
end aaa.Gauge
end
end
section
/-! Weighted resultant estimates follow directly from shifted columns for fractional label costs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
structure aND(v:abn Φ) (μ:ℚ) (f:Polynomial Φ) (m:ℕ) (q₀ α:ℚ):Prop where
 low:0≤α
 high:α≤m
 plain:∀i,aMy v (f.coeff i) q₀
 aOD:∀i,aMy v (f.coeff i) (q₀+μ*α-μ*i)
theorem aND.column(hf:aND v μ f m q₀ α)(hμ:0≤μ)(β:ℚ)(h:i≤j):
  aMy v (f.coeff (j-i)) (μ*aOe (α+β) j+(q₀-μ*aOe β i)):=by
 have he:=mul_le_mul_of_nonneg_left (aOf h α β) hμ
 rw[mul_add] at he
 by_cases hi:α≤((j-i:ℕ):ℚ)
 · rw[aOj hi] at he
   exact(hf.plain _).mono (by linarith)
 rw[show aOe α (j-i)=α-((j-i:ℕ):ℚ) from max_eq_right (sub_nonneg.mpr (le_of_not_ge hi))] at he
 exact(hf.aOD _).mono (by linarith)
theorem aOn (hf : aND v μ f m q₀ α) (hg : aND v μ g n q₁ β)
    (hμ : 0≤μ) :
    aMy v (resultant f g m n) (n*q₀+m*q₁+μ*(α*β)) := by
  obtain ⟨c,_,hc⟩ := aOw hf.low hf.high hg.low hg.high
  let R := fun i:Fin (m+n) => μ*aOe (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*aOe c u) (fun u:Fin n => q₀-μ*aOe (β-(α-c)) u)
  have h (i j : Fin (m+n)) : aMy v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact aMy.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact aMy.zero _ _
  refine (aNQ _ R D h).mono ?_
  unfold R D
  rw [aOo,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,aNO]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]
end aaa.Gauge
end
end
section
/-! Prices after translation and after the derivative in the label variable. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def lift(v:abn Φ)(μ:ℚ)(z:Φ)(f:Polynomial Φ):=
 aaK v μ z f/μ
theorem aNY(hμ:0<μ)(v:abn Φ)(z:Φ)(f:Polynomial Φ):
  μ*lift v μ z f=aaK v μ z f:=mul_div_cancel₀ _ hμ.ne'
theorem aND.base(h:∀i,aMy v (f.coeff i) q₀)(hμ:0≤μ)(m:ℕ):
  aND v μ f m q₀ 0:=by
 refine⟨le_rfl,Nat.cast_nonneg _,h,fun i=>(h i).mono ?_⟩
 rw[mul_zero,add_zero]
 exact sub_le_self _ (by positivity)
theorem ak9(hz:aMy v z 0)(hμ:0<μ)(hf:f≠0):
  aND v μ (taylor z f) f.natDegree (score v 0 f) (lift v μ z f):=by
 refine⟨div_nonneg (aN1 hz hμ.le hf) hμ.le,?_,?_,?_⟩
 · rw[lift,div_le_iff₀' hμ]
   exact aNZ hz hμ.le hf
 · intro i
   rw[←aHm hz hf]
   exact v.plain _ _
 intro i
 rw[aNY hμ,aaK,add_sub_cancel]
 exact v.coeff _ _ _
theorem aND.aNP(hf:aND v μ f m q₀ α)(hμ:0<μ):
  aND v μ (derivative f) m q₀ (max 0 (α-1)):=by
 have hh (i:ℕ) {γ:ℚ} (hi:aMy v (f.coeff (i+1)) γ):
   aMy v ((derivative f).coeff i) γ:=by
  rw[coeff_derivative,←Nat.cast_succ]
  exact(hi.mul (aMy.nat _ _)).mono (by simp)
 refine⟨le_max_left _ _,max_le (Nat.cast_nonneg _) (by linarith only[hf.high]),
  fun i=>hh _ (hf.plain _),fun i=> ?_⟩
 rcases le_total 0 (α-1) with he|he
 · rw[max_eq_right he]
   apply(hh i (hf.aOD _)).mono
   push_cast
   linarith
 rw[max_eq_left he,mul_zero,add_zero]
 exact(hh i (hf.plain _)).mono (sub_le_self _ (by positivity))
end aaa.Gauge
end
end
section
/-! Gain on the pair and derivative resultants after translating the label. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aN5(hz:aMy v z 0)(hμ:0<μ)(hf:f≠0):0≤lift v μ z f:=
 (ak9 hz hμ hf).low
theorem lift_sum(v:abn Φ)(μ:ℚ)(z:Φ)(hh:h≠0):
  lift v μ z h=∑f∈parts h,(agW h f:ℚ)*lift v μ z f:=by
 unfold lift
 rw[aN2 v μ z hh,sum_div]
 exact sum_congr rfl fun f _=>by rw[mul_div_assoc]
def agx(v:abn Φ)(μ:ℚ)(z:Φ)(f g:Polynomial Φ):=
 g.natDegree*score v 0 f+f.natDegree*score v 0 g+
  μ*(lift v μ z f*lift v μ z g-(if g=f then lift v μ z f else 0))
theorem aOd(hz:aMy v z 0)(hμ:0<μ)(hf:f≠0)(hg:g≠0):
  aMy v (aNd f g) (agx v μ z f g):=by
 have h₁:=ak9 hz hμ hf
 have h₂:=ak9 hz hμ hg
 rw[aNd,←aNl f (aM8 f g) z,agx,aM7]
 by_cases he:f=g
 · subst g
   rw[ite_eq_left rfl,ite_eq_left rfl,taylor_derivative]
   refine(aOn h₁ (h₁.aNP hμ) hμ.le).mono ?_
   apply add_le_add_right
   rw[←mul_sub_one]
   exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁.low) hμ.le
 rw[ite_eq_right he,ite_eq_right (Ne.symm he),sub_zero]
 exact aOn h₁ h₂ hμ.le
theorem aOs(v:abn Φ)(f g:Polynomial Φ):
  aMy v (resultant f g) (g.natDegree*score v 0 f+f.natDegree*score v 0 g):=by
 simpa using aOn (aND.base (v.plain f) (le_refl 0) f.natDegree)
  (aND.base (v.plain g) (le_refl 0) g.natDegree) le_rfl
end aaa.Gauge
end
end
section
/-! The double sum is a square with just one diagonal correction at each factor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
variable{ι:Type}{I:Finset ι}{b₀:ι→Φ}{b₁:ι→ℚ}
theorem rectangle(I:Finset ι)(a b:ι→ℚ):
  (∑i∈I, ∑j∈I,a i*b j)=(∑i∈I,a i)*(∑j∈I,b j):=by
 simp_rw [←mul_sum]
 rw[sum_mul]
variable[DecidableEq ι]
theorem aNR(I:Finset ι)(a b:ι→ℚ):
  (∑i∈I, ∑j∈I,(if j=i then a i*(a i*b i) else 0)) =
   ∑i∈I,a i*(a i*b i):=by
 exact sum_congr rfl fun i hi=>by rw[sum_ite_eq',ite_eq_left hi]
theorem aOb(I:Finset ι)(a b c d:ι→ℚ)(μ:ℚ):
  (∑i∈I,∑j∈I,a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0)))) =
   2*(∑i∈I,a i*d i)*(∑i∈I,a i*c i) +
    μ*((∑i∈I,a i*b i)^2-∑i∈I,a i*(a i*b i)):=by
 have he (i j:ι):
   a i*a j*(d j*c i+d i*c j+μ*(b i*b j-(if j=i then b i else 0))) =
   (a i*c i)*(a j*d j)+(a i*d i)*(a j*c j)+
    μ*((a i*b i)*(a j*b j)-(if j=i then a i*(a i*b i) else 0)):=by
  by_cases hx:j=i
  · subst j
    rw[ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw[ite_eq_right hx,ite_eq_right hx]
  ring
 simp_rw [he,sum_add_distrib,←mul_sum,sum_sub_distrib]
 rw[←sum_mul,←sum_mul,
  rectangle I (fun i=>a i*b i) (fun j=>a j*b j),aNR]
 ring
theorem units(h:Polynomial Φ):
  (∑f∈parts h,(agW h f:ℚ)*f.natDegree)=h.natDegree:=by
 exact_mod_cast budget h
theorem aOF(v:abn Φ)(μ:ℚ)(z:Φ)(hh:h≠0):
  (∑f∈parts h,∑g∈parts h,((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g) =
   2*h.natDegree*(score v 0 h-v.val h.leadingCoeff)+
    μ*((lift v μ z h)^2-∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f)):=by
 simp only[Nat.cast_mul,agx]
 rw[aOb (parts h) (fun f=>(agW h f:ℚ)) (lift v μ z) (score v 0)
  (fun f=>(f.natDegree:ℚ)) μ,units,←lift_sum _ _ _ hh,aOq _ hh,add_sub_cancel_left]
end aaa.Gauge
end
end
section
/-! At a point free of high multiplicities the aggregate collision has the full target order. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aOE(v:abn Φ)(hh:h≠0):score v 0 h-v.val h.leadingCoeff≤0:=by
 rw[aOq v hh,add_sub_cancel_left]
 exact sum_nonpos fun _ hf=>
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (aN7 v (good hh hf).2.1)
def free(v:abn Φ)(μ:ℚ)(z:Φ)(h:Polynomial Φ)(a:ℕ):=
 ∀f∈parts h,0<lift v μ z f→agW h f≤a
theorem free.tax(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)(hh:h≠0):
  (∑f∈parts h,(agW h f:ℚ)*(agW h f*lift v μ z f))≤a*lift v μ z h:=by
 rw[lift_sum _ _ _ hh,mul_sum]
 apply sum_le_sum
 intro f hf
 rw[mul_left_comm (a:ℚ)]
 have hv:=aN5 hz hμ (good hh hf).1.ne_zero
 rcases hv.eq_or_lt with he|he
 · simp[←he]
 have h₁:=ht f hf he
 gcongr
theorem aNK(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)(hh:h≠0)
  (hl:h.natDegree≤l):
  aMy v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-a*lift v μ z h)):=by
 have hp:aMy v (cluster h)
   (∑f∈parts h,∑g∈parts h,((agW h f*agW h g:ℕ):ℚ)*agx v μ z f g):=by
  unfold cluster
  refine aMy.prod fun f hf=>aMy.prod fun g hg=> ?_
  exact(aOd hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
 rw[aOF _ _ _ hh] at hp
 refine(((aMy.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
 have h₁:=mul_le_mul_of_nonneg_left (ht.tax hz hμ hh) hμ.le
 have h₂:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aOE v hh)
 push_cast
 linarith only[h₁,h₂]
theorem aOB(hu:0≤ω)(hμ:0≤μ)(ha:0≤α)(hτ:α≤τ)(hl:τ≤γ)
  (hs:μ*τ≤ω+μ*β):
  μ*τ*(τ-α)≤2*γ*ω+μ*(β^2-α*β):=by
 have h₁:=mul_le_mul_of_nonneg_left hs (show 0≤2*τ-α by linarith)
 have h₂:=mul_le_mul_of_nonneg_right (show 2*τ-α≤2*γ by linarith) hu
 have h₃:=mul_nonneg hμ (sq_nonneg (τ-β))
 linarith only[h₁,h₂,h₃]
theorem alf(ht:free v μ z h a)(hz:aMy v z 0)(hμ:0<μ)(hh:h≠0)
  (hl:h.natDegree≤l)(hu:0≤score v 0 h)(ha:(a:ℚ)≤τ)(hl':τ≤l)
  (hs:μ*τ≤score v μ (taylor z h)):
  aMy v (collision h l) (μ*τ*(τ-a)):=by
 refine(aNK ht hz hμ hh hl).mono (aOB hu hμ.le (Nat.cast_nonneg _) ha hl' ?_)
 rw[aNY hμ,aaK,add_sub_cancel]
 exact hs
end aaa.Gauge
end
end
section
/-! A derivation preserving the point and its order detects every positive label gain. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
def aNF(v:abn Φ)(δ:Derivation ℤ Φ Φ):=
 ∀x q,aMy v x q→aMy v (δ x) q
theorem aOr(hz:δ z=0)(f:Polynomial Φ):
  taylor z (ab0 δ f)=ab0 δ (taylor z f):=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,ab1,taylor_C,taylor_C,ab1]
  | succ n ih=>
   have hX:ab0 δ Polynomial.X=0:=by ext i;rw[ab2,coeff_X];split<;>simp
   rw[aoq,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hX,mul_zero,zero_add,taylor_mul,ih,
    taylor_X,map_add _ Polynomial.X,hX,ab1,hz,map_zero,add_zero,mul_zero,zero_add]
theorem aND.aOz(hv:aNF v δ)(hf:aND v μ f m q₀ α):
  aND v μ (ab0 δ f) m q₀ α:=
 ⟨hf.low,hf.high,fun i=>hv _ _ (hf.plain i),fun i=>hv _ _ (hf.aOD i)⟩
theorem aNW(hz:aMy v z 0)(hμ:0<μ)(hf:f≠0)(hp:0<f.natDegree)
  (ha:0<lift v μ z f):
  aND v 1 (taylor z f) f.natDegree (score v 0 f) 1:=by
 have hh:=ak9 hz hμ hf
 refine⟨zero_le_one,by exact_mod_cast hp,hh.plain,fun i=> ?_⟩
 rcases Nat.eq_zero_or_pos i with rfl|hi
 · intro hv
   have h₁:=hh.aOD 0 hv
   rw[Nat.cast_zero,mul_zero,sub_zero] at h₁ ⊢
   obtain⟨j,hj,he,_⟩:=v.first 0 hf
   simp only[zero_mul,add_zero] at he
   rw[←he] at h₁ ⊢
   rw[one_mul]
   exact abn.aMW ((lt_add_of_pos_right _ (mul_pos hμ ha)).trans_le h₁)
 refine(hh.plain i).mono ?_
 have h₁:(1:ℚ)≤ i:=by exact_mod_cast hi
 linarith
theorem aE3(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hf:f≠0)(hp:0<f.natDegree)(ha:0<lift v μ z f):
  aMy v (resultant f (ab0 δ f) f.natDegree f.natDegree)
   (2*f.natDegree*score v 0 f+1):=by
 have h₁:=aNW hz hμ hf hp ha
 rw[←aNl f (show(ab0 δ f).natDegree≤f.natDegree from aNB δ 1 _) z,
  aOr hc]
 exact(aOn h₁ (h₁.aOz hv) zero_le_one).mono (by linarith)
end aaa.Gauge
end
end
section
/-! A positive moving occurrence gains at least its multiplicity beyond the baseline resultant order. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aNF.aOH(hv:aNF v δ)(hx:aMy v x α)(n:ℕ):
  aMy v (δ^[n] x) α:=by
 induction n with
 | zero=>exact hx
 | succ n ih=>rw[Function.iterate_succ_apply'];exact hv _ _ ih
theorem aNL(hv:aNF v δ)(hu:0≤score v 0 h)(f:Polynomial Φ)(l:ℕ):
  aMy v (aNw δ h f l) (l*score v 0 f):=by
 have hg (i:ℕ):aMy v ((aNz δ (agW h f) h).coeff i) 0:=by
  rw[aNA]
  exact hv.aOH ((v.plain h _).mono hu) _
 simpa[aNw] using aOn (aND.base (v.plain f) (le_refl 0) f.natDegree)
  (aND.base hg (le_refl 0) l) le_rfl
theorem abn.power(v:abn Φ)(μ:ℚ)(hf:f≠0)(n:ℕ):
  score v μ (f^n)=n*score v μ f:=by
 induction n with
 | zero=>
  rw[pow_zero,←map_one (C (R:=Φ)),aOp _ _ one_ne_zero,v.one,Nat.cast_zero,zero_mul]
 | succ n ih=>
  rw[pow_succ,v.product _ (pow_ne_zero _ hf) hf,ih,Nat.cast_succ,add_mul,one_mul]
theorem aOm(v:abn Φ)(hh:h≠0)(hf:f∈parts h):
  ((adu h f).natDegree:ℚ)=h.natDegree-(agW h f:ℚ)*f.natDegree ∧
  score v 0 (adu h f)=score v 0 h-agW h f*score v 0 f:=by
 have hf₀:=(good hh hf).1.ne_zero
 have hr:=right_ne_zero_of_mul (show f^agW h f*adu h f≠0 by rw[abm.join hf];exact hh)
 have hd:=natDegree_mul (pow_ne_zero (agW h f) hf₀) hr
 have hs:=v.product 0 (pow_ne_zero (agW h f) hf₀) hr
 rw[abm.join hf,natDegree_pow] at hd
 rw[abm.join hf,v.power _ hf₀] at hs
 exact⟨eq_sub_of_add_eq' (by exact_mod_cast hd.symm),eq_sub_of_add_eq' hs.symm⟩
theorem aOA(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f):
  aMy v (aNw δ h f l) (l*score v 0 f+agW h f):=by
 have h₁:=aE3 hv hz hc hμ (good hh hf).1.ne_zero (size_pos hh hf) ha
 rw[aNx hh hf hl]
 refine((((aMy.nat v _).pow _).mul (h₁.pow _)).mul (aOs _ _ _)).mono ?_
 obtain⟨hd,hs⟩:=aOm v hh hf
 rw[hd,hs]
 have h₂:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
 have h₃:=mul_le_mul_of_nonpos_right (show(h.natDegree:ℚ)≤l by exact_mod_cast hl)
  (aN7 v (good hh hf).2.1)
 linarith only[h₂,h₃]
end aaa.Gauge
end
end
section
/-! A large moving factor contributes the square of the multiplicity threshold. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
theorem aN8(hv:aNF v δ)(hz:aMy v z 0)(hc:δ z=0)(hμ:0<μ)
  (hu:0≤score v 0 h)(hh:h≠0)(hf:f∈parts h)(hl:h.natDegree≤l)
  (ha:0<lift v μ z f)(hb:a≤agW h f)(he:ab0 δ f≠0):
  aMy v (agu δ h l a) (a^2:ℚ):=by
 have step (g) (hg:g∈parts h):
   aMy v (aNw δ h g l^aNg δ h a g)
    (l*(agW h g*score v 0 g)+(if g=f then (a^2:ℚ) else 0)):=by
  by_cases hgf:g=f
  · subst g
    rw[aNg,ite_eq_left he,min_eq_left hb,ite_eq_left rfl]
    refine((aOA hv hz hc hμ hu hh hf hl ha).pow a).mono ?_
    have h₁:(a:ℚ)≤agW h f:=by exact_mod_cast hb
    have h₂:=mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)
    have h₃:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
     (aN7 v (good hh hf).2.1)
    have h₄:=mul_le_mul_of_nonpos_right h₁ h₃
    linarith only[h₂,h₄]
  rw[ite_eq_right hgf,add_zero]
  refine((aNL hv hu g l).pow (aNg δ h a g)).mono ?_
  have h₁:(aNg δ h a g:ℚ)≤agW h g:=by exact_mod_cast (aNh δ h a g).1
  have h₂:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
   (aN7 v (good hh hg).2.1)
  rw[mul_left_comm (l:ℚ)]
  exact mul_le_mul_of_nonpos_right h₁ h₂
 have hs:=aMy.prod step
 rw[sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
 refine(((aMy.self v h.leadingCoeff).pow l).mul hs).mono ?_
 have h₁:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
 rw[aOq _ hh] at h₁
 linarith only[h₁]
end aaa.Gauge
end
end
section
/-! The least degree of a normal representative computes the intrinsic point order. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def Depth(φ:MvPolynomial Coord E →+* Φ)(u:Coord→E)(x:Φ)(n:ℕ):=
 ∃P a,φ P=x∧aAw (RingHom.ker φ) u (Ideal.Quotient.mk _ P) a∧a.degree=n
namespace Depth
theorem aNU(hm:aAx (RingHom.ker φ) u)(hp:φ P≠0):∃n,Depth φ u (φ P) n:=by
 have h:Ideal.Quotient.mk (RingHom.ker φ) P≠0:=
  mt Ideal.Quotient.eq_zero_iff_mem.mp hp
 obtain⟨a,ha⟩:=hm.leaf h
 exact⟨_,P,a,rfl,ha,rfl⟩
theorem one(φ:MvPolynomial Coord E →+* Φ)(u:Coord→E):Depth φ u 1 0:=by
 refine⟨1,0,map_one _,?_,map_zero _⟩
 rw[map_one]
 exact aAw.one u
theorem mul(hx:Depth φ u x m)(hy:Depth φ u y n):Depth φ u (x*y) (m+n):=by
 obtain⟨A,a,rfl,h₁,rfl⟩:=hx
 obtain⟨B,b,rfl,h₂,rfl⟩:=hy
 exact⟨A*B,a+b,map_mul ..,by rw[map_mul];exact h₁.mul h₂,map_add ..⟩
theorem ne(hx:Depth φ u x m)(hm:aAx (RingHom.ker φ) u):x≠0:=by
 obtain⟨A,a,rfl,h₁,_⟩:=hx
 exact fun h=>h₁.ne hm (Ideal.Quotient.eq_zero_iff_mem.mpr h)
theorem auP(hx:Depth φ u x m)(hy:Depth φ u x n)
  (hm:aAx (RingHom.ker φ) u):m=n:=by
 obtain⟨A,a,rfl,h₁,rfl⟩:=hx
 obtain⟨B,b,hb,h₂,rfl⟩:=hy
 have hh:Ideal.Quotient.mk (RingHom.ker φ) B=Ideal.Quotient.mk _ A:=
  Ideal.Quotient.eq.mpr (by rw[RingHom.mem_ker,map_sub,hb,sub_self])
 rw[hh] at h₂
 rw[h₁.unique h₂ hm]
theorem aN9(hx:Depth φ u (φ P) m)(hm:aAx (RingHom.ker φ) u):
  ajV φ u n P↔n≤m:=by
 obtain⟨A,a,ha,h₁,rfl⟩:=hx
 have hh:Ideal.Quotient.mk (RingHom.ker φ) A=Ideal.Quotient.mk _ P:=
  Ideal.Quotient.eq.mpr (by rw[RingHom.mem_ker,map_sub,ha,sub_self])
 rw[hh] at h₁
 constructor
 · rintro hp
   obtain⟨B,hB,C₀,hC,rfl⟩:=Submodule.mem_sup.mp hp
   have he:Ideal.Quotient.mk (RingHom.ker φ) C₀=Ideal.Quotient.mk _ (B+C₀):=by
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hB,zero_add]
   have hn:C₀≠0:=fun he'=>h₁.ne hm (by rw[←he,he',map_zero])
   obtain⟨b,hb⟩:=aAA.aAQ (aAD u hn)
   have h':=h₁.bound hm he hb
   have hn':n≤b.degree:=le_of_not_gt fun h=>hb.nonzero (aku.mp hC _ h)
   exact hn'.trans (le_of_not_gt fun h=>h'.not_gt (Finsupp.DegLex.lt_iff.mpr (.inl h)))
 intro hn
 obtain⟨Q,hQ,hq⟩:=h₁.2
 have h₀:=RingHom.mem_ker.mp (Ideal.Quotient.eq.mp hQ)
 rw[map_sub,sub_eq_zero] at h₀
 exact akZ h₀.symm (al0 u hn hq.afE)
end Depth
end aaa.Gauge
end
end
section
/-! Extend intrinsic order to rational functions by clearing a common denominator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Depth.plus(hx:Depth φ u x m)(hy:Depth φ u y n)(hz:Depth φ u (x+y) i)
  (hm:aAx (RingHom.ker φ) u):min m n≤ i:=by
 obtain⟨A,hA⟩:∃A,φ A=x:=by obtain⟨A,_,ha,_⟩:=hx;exact⟨A,ha⟩
 obtain⟨B,hB⟩:∃B,φ B=y:=by obtain⟨B,_,hb,_⟩:=hy;exact⟨B,hb⟩
 subst x y
 rw[←map_add] at hz
 exact(hz.aN9 hm).mp (Ideal.add_mem _ ((hx.aN9 hm).mpr (min_le_left _ _))
  ((hy.aN9 hm).mpr (min_le_right _ _)))
def aNE(φ:MvPolynomial Coord E →+* Φ)(u:Coord→E)(x:Φ)(α:ℚ):=
 ∃y m n,Depth φ u (x*y) m∧Depth φ u y n∧α=(m:ℚ)-n
theorem Depth.aOk(hx:Depth φ u x m):aNE φ u x m:=
 ⟨1,m,0,by rw[mul_one];exact hx,Depth.one ..,by simp⟩
namespace aNE
theorem aNU(hm:aAx (RingHom.ker φ) u)(hφ:Fractions φ)(hx:x≠0):
  ∃α,aNE φ u x α:=by
 obtain⟨A,B,hb,he⟩:=hφ x
 obtain⟨m,hm₁⟩:=Depth.aNU hm (show φ A≠0 by rw[he];exact mul_ne_zero hx hb)
 obtain⟨n,hn⟩:=Depth.aNU hm hb
 rw[he] at hm₁
 exact⟨_,_,m,n,hm₁,hn,rfl⟩
theorem integral(hx:aNE φ u x α):∃i:ℤ,α=i:=by
 obtain⟨_,m,n,_,_,rfl⟩:=hx
 exact⟨(m:ℤ)-n,by push_cast;rfl⟩
theorem auP(hx:aNE φ u x α)(hy:aNE φ u x β)
  (hm:aAx (RingHom.ker φ) u):α=β:=by
 obtain⟨s,m,n,h₀,h₁,rfl⟩:=hx
 obtain⟨t,i,j,h₂,h₃,rfl⟩:=hy
 have h:=h₀.mul h₃
 rw[mul_right_comm] at h
 have he:=h.auP (h₂.mul h₁) hm
 have h':(m:ℚ)+j=i+n:=by exact_mod_cast he
 linarith
theorem mul(hx:aNE φ u x α)(hy:aNE φ u y β):
  aNE φ u (x*y) (α+β):=by
 obtain⟨s,m,n,h₀,h₁,rfl⟩:=hx
 obtain⟨t,i,j,h₂,h₃,rfl⟩:=hy
 refine⟨s*t,m+i,n+j,?_,h₁.mul h₃,by push_cast;ring⟩
 rw[mul_mul_mul_comm]
 exact h₀.mul h₂
theorem plus(hx:aNE φ u x α)(hy:aNE φ u y β)
  (hz:aNE φ u (x+y) γ)(hm:aAx (RingHom.ker φ) u):min α β≤γ:=by
 obtain⟨s,m,n,h₀,h₁,rfl⟩:=hx
 obtain⟨t,i,j,h₂,h₃,rfl⟩:=hy
 obtain⟨w,k,l,h₄,h₅,rfl⟩:=hz
 have hh:=h₄.mul (h₁.mul h₃)
 rw[show(x+y)*w*(s*t)=x*s*(t*w)+y*t*(s*w) by ring] at hh
 have he:=(h₀.mul (h₃.mul h₅)).plus (h₂.mul (h₁.mul h₅)) hh hm
 rcases min_le_iff.mp he with h|h
 · refine min_le_of_left_le ?_
   have:(m:ℚ)+(j+l)≤k+(n+j):=by exact_mod_cast h
   linarith
 refine min_le_of_right_le ?_
 have:(i:ℚ)+(n+l)≤k+(n+j):=by exact_mod_cast h
 linarith
end aNE
end aaa.Gauge
end
end
section
/-! Intrinsic order at a smooth sample is a discrete valuation on the coordinate field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
structure Local(v:abn Φ) (φ:MvPolynomial Coord E →+* Φ) (u:Coord→E):Prop where
 aAN:aAx (RingHom.ker φ) u
 aNT:∀x n,Depth φ u x n→v.val x=n
theorem aN3(hφ:Fractions φ)(hm:aAx (RingHom.ker φ) u):
  ∃v,Local v φ u:=by
 have ht (x:Φ):∃α,(x=0→α=0)∧(x≠0→aNE φ u x α):=by
  by_cases hx:x=0
  · exact⟨0,fun _=>rfl,fun h=>(h hx).elim⟩
  obtain⟨α,ha⟩:=aNE.aNU hm hφ hx
  exact⟨α,fun h=>(hx h).elim,fun _=>ha⟩
 choose w hw₀ hw using ht
 have hi (x:Φ):∃i:ℤ,w x=i:=by
  by_cases hx:x=0
  · exact⟨0,by rw[hw₀ x hx,Int.cast_zero]⟩
  exact(hw x hx).integral
 let v:abn Φ:={
  val:=w
  integral:=hi
  times:=fun x y hx hy=>
   (hw _ (mul_ne_zero hx hy)).auP ((hw x hx).mul (hw y hy)) hm
  plus:=fun x y hx hy hxy=>(hw x hx).plus (hw y hy) (hw _ hxy) hm }
 exact⟨v,hm,fun x _ h=>(hw x (h.ne hm)).auP h.aOk hm⟩
namespace Local
theorem order(hv:Local v φ u)(hn:φ P≠0):∃m:ℕ,v.val (φ P)=m∧ajV φ u m P:=by
 obtain⟨m,hm⟩:=Depth.aNU hv.aAN hn
 exact⟨m,hv.aNT _ _ hm,(hm.aN9 hv.aAN).mpr le_rfl⟩
theorem aN4(hv:Local v φ u):aMy v (φ P) n↔ajV φ u n P:=by
 by_cases hn:φ P=0
 · exact iff_of_true (fun he=>(he hn).elim)
    (Ideal.mem_sup_left (RingHom.mem_ker.mpr hn))
 obtain⟨m,hm⟩:=Depth.aNU hv.aAN hn
 rw[hm.aN9 hv.aAN,aMy,hv.aNT _ _ hm]
 simp[hn]
theorem positive(hv:Local v φ u)(P:MvPolynomial Coord E):aMy v (φ P) 0:=by
 intro hn
 obtain⟨m,he,_⟩:=hv.order hn
 rw[he]
 positivity
theorem unit(hv:Local v φ u)(hn:φ P≠0)(hu:MvPolynomial.eval u P≠0):v.val (φ P)=0:=by
 obtain⟨m,he,hm⟩:=hv.order hn
 rw[he]
 suffices m=0 by simp[this]
 by_contra h
 have ht:P∈afE u 1:=
  (sup_le hv.aAN.agn (al0 u (Nat.pos_of_ne_zero h))) hm
 rw[afF,aeval_eq_eval] at ht
 exact hu ht
end Local
end aaa.Gauge
end
end
section
/-! A tangent polynomial derivation preserves the discrete order even on fractions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →+* Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Local
theorem aOc(hv:Local v φ u)
  (hd:∀P,δ (φ P)=φ (D P))(ht:∀n,Tangent D (afE u n))
  (hn:φ P≠0):aMy v (δ (φ P)) (v.val (φ P)):=by
 obtain⟨m,he,hm⟩:=hv.order hn
 obtain⟨A,hA,B,hB,heq⟩:=Submodule.mem_sup.mp hm
 rw[he,←heq,map_add,RingHom.mem_ker.mp hA,zero_add,hd,hv.aN4]
 exact Ideal.mem_sup_right (ht m _ hB)
theorem aOz(hv:Local v φ u)(hφ:Fractions φ)
  (hd:∀P,δ (φ P)=φ (D P))(ht:∀n,Tangent D (afE u n)):
  aNF v δ:=by
 intro x q hx hn
 have hx':x≠0:=fun he=>hn (by rw[he,map_zero])
 obtain⟨A,B,hb,he⟩:=hφ x
 have ha:φ A≠0:=by rw[he];exact mul_ne_zero hx' hb
 have h₁:=hv.aOc hd ht ha
 have h₂:=hv.aOc hd ht hb
 rw[show v.val (φ A)=v.val x+v.val (φ B) by rw[he,v.times _ _ hx' hb]] at h₁
 have h₃:=h₁.sub ((aMy.self v x).mul h₂)
 rw[he,δ.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left] at h₃
 have h₄:=h₃ (mul_ne_zero hb hn)
 rw[v.times _ _ hb hn] at h₄
 linarith only[hx hx',h₄]
theorem constant{φ:MvPolynomial Coord E →ₐ[E] Φ}
  (hv:Local v φ.toRingHom u)(a:E):aMy v (algebraMap E Φ a) 0:=by
 rw[←φ.commutes]
 exact hv.positive _
theorem germ{φ:MvPolynomial Coord E →ₐ[E] Φ}
  (hv:Local v φ.toRingHom u)(hx:x∈aeV.germ φ u n):aMy v x n:=by
 obtain⟨A,hA,rfl⟩:=hx
 exact hv.aN4.mpr (Ideal.mem_sup_right hA)
end Local
end aaa.Gauge
end
end
section
/-! Transfer the integer contact triangle on a rational label polynomial to a weighted Gauss order. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
open aeV aab
def afy(φ:MvPolynomial Coord E →ₐ[E] Φ)(u:Coord→E)
  (μ τ:ℚ)(z:Φ)(h:Polynomial Φ):=
 ∀i j:ℕ,j+μ*i<μ*τ→h∈afM φ u z i (j+1)
theorem abn.whole(hv:0≤v.val x):∃i:ℕ,v.val x=i:=by
 obtain⟨m,hm⟩:=v.integral x
 rw[hm] at hv ⊢
 have he:0≤m:=by exact_mod_cast hv
 exact⟨m.toNat,by exact_mod_cast (Int.toNat_of_nonneg he).symm⟩
theorem Local.afq(hv:Local v φ.toRingHom u)(hh:h≠0)
  (hp:h∈aab.afq φ l a b n):0≤score v 0 h:=by
 refine aMZ hh fun i=> ?_
 obtain⟨P,_,he⟩:=(ag5.mp hp).2 i
 rw[zero_mul,sub_zero,←he]
 exact hv.positive _
theorem Local.aOt(hv:Local v φ.toRingHom u)(hz:aMy v z 0)
  (hh:h≠0)(hu:0≤score v 0 h)(hs:afy φ u μ τ z h):
  μ*τ≤score v μ (taylor z h):=by
 refine aMZ (aOC z hh) fun i hi=> ?_
 have h₁:=hu.trans ((aOG hz hh).trans (v.plain _ i hi))
 obtain⟨j,hj⟩:=abn.whole h₁
 rw[hj,sub_le_iff_le_add]
 by_contra! he
 have h₂:=hv.germ (aNu.mp (hs i j he)) hi
 rw[hj] at h₂
 exact_mod_cast (Nat.not_succ_le_self j) (by exact_mod_cast h₂:j+1≤j)
theorem afx{g h r e ε:ℕ}(hκ:0<κ)(hg:(g:ℚ)≤κ)(hh:(h:ℚ)≤κ*μ)
  (hμ:0≤μ)(hr:κ*(μ*τ)<r+1)(he:ε*(μ*τ)≤e)
  (ht:j+μ*i<μ*τ):g*j+h*i≤r∧ε*j≤e:=by
 have h₁:=mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg j)
 have h₂:=mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg i)
 have h₃:=mul_lt_mul_of_pos_left ht hκ
 have h₄:(g:ℚ)*j+h*i<r+1:=by linarith only[h₁,h₂,h₃,hr]
 have h₅:(ε:ℚ)*j≤e:=(mul_le_mul_of_nonneg_left
  ((le_add_of_nonneg_right (mul_nonneg hμ (Nat.cast_nonneg i))).trans ht.le)
   (Nat.cast_nonneg ε)).trans he
 exact⟨Nat.le_of_lt_succ (by exact_mod_cast h₄),by exact_mod_cast h₅⟩
end aaa.Gauge
end
end
section
/-! The sample valuation is trivial on every nonzero element algebraic over the base. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Local
theorem scalar(hv:Local v φ.toRingHom u){a:E}(ha:a≠0):
  v.val (algebraMap E Φ a)=0:=by
 have hn:algebraMap E Φ a≠0:=(map_ne_zero_iff _ (algebraMap E Φ).injective).mpr ha
 rw[←φ.commutes] at hn ⊢
 exact hv.unit (P:=MvPolynomial.C a) hn (by rw[MvPolynomial.eval_C];exact ha)
theorem aNH(hv:Local v φ.toRingHom u)(hx:IsAlgebraic E x)(hn:x≠0):
  v.val x≤0:=by
 by_contra! hp
 let p:=minpoly E x
 let t (j:ℕ):=algebraMap E Φ (p.coeff j)*x^j
 let I:=range (p.natDegree+1)
 have he: ∑j∈I,t j=0:=by
  rw[←minpoly.aeval E x,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
 have hh:aMx v (∑j∈I,t j) 0:=by rw[he];exact fun h=>(h rfl).elim
 have ht (j) (_:j∈I) (hj:j≠0):aMx v (t j) 0:=by
  intro hne
  exact(show(0:ℚ)<0+j*v.val x by have:=Nat.pos_of_ne_zero hj;positivity).trans_le
   (((hv.constant _).mul ((aMy.self v x).pow j)) hne)
 have h₀:(0:ℕ)∈I:=mem_range.mpr (Nat.succ_pos _)
 have h₁:=aMx.single h₀ hh ht
 have hc:p.coeff 0≠0:=minpoly.coeff_zero_ne_zero hx.isIntegral hn
 unfold t at h₁
 rw[pow_zero,mul_one] at h₁
 have h₂:=h₁ ((map_ne_zero_iff _ (algebraMap E Φ).injective).mpr hc)
 rw[hv.scalar hc] at h₂
 exact lt_irrefl _ h₂
theorem aNI(hv:Local v φ.toRingHom u)(hx:IsAlgebraic E x)(hn:x≠0):
  v.val x=0:=by
 have hi:=hv.aNH hx.inv (inv_ne_zero hn)
 have he:=v.times _ _ hn (inv_ne_zero hn)
 rw[mul_inv_cancel₀ hn,v.one] at he
 linarith only[he,hi,hv.aNH hx hn]
end Local
end aaa.Gauge
end
end
section
/-! Outside the label roots one of the two aggregate resultants carries the assigned charge. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
def agQ(E:Type)[Field E][Algebra E Φ](δ:Derivation ℤ Φ Φ)
  (h:Polynomial Φ)(a:ℕ):=
 ∀f∈parts h,ab0 δ f=0→a<agW h f→ ∀i,IsAlgebraic E (f.coeff i)
theorem aNG(hf:∀i,IsAlgebraic E (f.coeff i))(hz:IsAlgebraic E z):
  IsAlgebraic E (f.eval z):=by
 rw[Polynomial.eval_eq_sum_range]
 exact(IsIntegral.sum _ fun i _=>
  ((hf i).isIntegral.mul (hz.isIntegral.pow i))).isAlgebraic
theorem Local.aOa(hv:Local v φ.toRingHom u)(hz:IsAlgebraic E z)
  (hμ:0<μ)(hf:f≠0)(he:f.eval z≠0)
  (ha:∀i,IsAlgebraic E (f.coeff i)):lift v μ z f≤0:=by
 have hu:0≤score v 0 f:=by
  refine aMZ hf fun i hi=> ?_
  rw[hv.aNI (ha i) hi,zero_mul,sub_zero]
 have he₀:(taylor z f).coeff 0≠0:=by rw[taylor_coeff_zero];exact he
 have hh:=v.aMY μ he₀
 rw[taylor_coeff_zero,hv.aNI (aNG ha hz) he,Nat.cast_zero,mul_zero,add_zero] at hh
 exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh.trans hu)) hμ.le
theorem Local.choice(hv:Local v φ.toRingHom u)(hd:aNF v δ)(hc:δ z=0)
  (hz:aMy v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:agQ E δ h a)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:afy φ u μ τ z h):
  aMy v (collision h l) (μ*τ*(τ-a))∨aMy v (agu δ h l (a+1)) ((a+1:ℚ)^2):=by
 by_cases ht:free v μ z h a
 · exact Or.inl (alf ht hz hμ hh hl hu ha hl' (hv.aOt hz hh hu hs))
 unfold free at ht
 push Not at ht
 obtain⟨f,hf,hg,hb⟩:=ht
 have hd':ab0 δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hv.aOa hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
 right
 simpa only[Nat.cast_add,Nat.cast_one] using
  aN8 hd hz hc hμ hu hh hf hl hg (show a+1≤agW h f from hb) hd'
end aaa.Gauge
end
end
section
/-! Two simultaneous degree caps on representatives in the coordinate field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaf
open Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
def ag9(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(a b:ℕ):
  Submodule E Φ where
 carrier:={x | ∃P,abo w₁ a P∧abo w₂ b P∧φ P=x}
 zero_mem':=⟨0,abo.zero,abo.zero,map_zero _⟩
 add_mem':=by
  rintro _ _ ⟨P,h₀,h₁,rfl⟩ ⟨Q,h₂,h₃,rfl⟩
  exact⟨P+Q,h₀.add h₂,h₁.add h₃,map_add ..⟩
 smul_mem':=by
  rintro x _ ⟨P,h₀,h₁,rfl⟩
  refine⟨MvPolynomial.C x*P,h₀.alo _,h₁.alo _,?_⟩
  rw[map_mul,Algebra.smul_def]
  exact congrArg (· * φ P) (φ.commutes x)
theorem frame:x∈ag9 φ B₀.S B₀.T a b↔ ∃P∈B₀.frame E a b,φ P=x:=by
 constructor
 · rintro ⟨P,h₁,h₂,rfl⟩
   exact⟨P,B₀.azZ.mpr ⟨h₁,h₂⟩,rfl⟩
 rintro ⟨P,hP,rfl⟩
 exact⟨P,(B₀.azZ.mp hP).1,(B₀.azZ.mp hP).2,rfl⟩
theorem aOI(ha:a≤c)(hb:b≤d):ag9 φ w₁ w₂ a b≤ag9 φ w₁ w₂ c d:=by
 rintro _ ⟨P,h₁,h₂,rfl⟩
 exact⟨P,h₁.mono ha,h₂.mono hb,rfl⟩
theorem one(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(a b:ℕ):
  (1:Φ)∈ag9 φ w₁ w₂ a b:=
 ⟨1,abo.one.mono (Nat.zero_le _),abo.one.mono (Nat.zero_le _),map_one _⟩
theorem combine(hx:x∈ag9 φ w₁ w₂ a b)(hy:y∈ag9 φ w₁ w₂ c d):
  x*y∈ag9 φ w₁ w₂ (a+c) (b+d):=by
 obtain⟨P,h₁,h₂,rfl⟩:=hx
 obtain⟨Q,h₃,h₄,rfl⟩:=hy
 exact⟨P*Q,h₁.mul h₃,h₂.mul h₄,map_mul ..⟩
theorem mul(hS:S≤ag9 φ w₁ w₂ a b)(hT:T≤ag9 φ w₁ w₂ c d):
  S*T≤ag9 φ w₁ w₂ (a+c) (b+d):=
 Submodule.mul_le.mpr fun _ hx _ hy=>combine (hS hx) (hT hy)
theorem pow(hS:S≤ag9 φ w₁ w₂ a b)(n:ℕ):
  S^n≤ag9 φ w₁ w₂ (n*a) (n*b):=by
 induction n with
 | zero=>rw[pow_zero];exact Submodule.one_le.mpr (one ..)
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact mul ih hS
theorem prod{ι:Type}{I:Finset ι}{S:ι→ Submodule E Φ}{a b:ι→ℕ}
  (hS:∀i∈I,S i≤ag9 φ w₁ w₂ (a i) (b i)):
  (∏i∈I,S i)≤ag9 φ w₁ w₂ (∑i∈I,a i) (∑i∈I,b i):=by
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty];exact Submodule.one_le.mpr (one ..)
 | @insert i I hi ih=>
  rw[prod_insert hi,sum_insert hi,sum_insert hi]
  exact mul (hS i (mem_insert_self ..)) (ih fun j hj=>hS j (mem_insert_of_mem hj))
end aaa.aaf
end
end
section
/-! A single polynomial denominator clears any finite family with a fixed loss in both weights. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaf
open Gauge
open abm
open Finset Polynomial Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.agR
theorem aNJ(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)
  (P:MvPolynomial Coord E):∃c,φ P∈ag9 φ w₁ w₂ c c:=
 ⟨max (weightedTotalDegree w₁ P) (weightedTotalDegree w₂ P),P,
  agS.mp (le_max_left ..),agS.mp (le_max_right ..),rfl⟩
def aNC(φ:MvPolynomial Coord E →ₐ[E] Φ)(w₁ w₂:Coord→ℕ)(S:Submodule E Φ):=
 ∃c z,z≠0∧z∈ag9 φ w₁ w₂ c c∧ ∀x∈S,z*x∈ag9 φ w₁ w₂ c c
theorem aNN(hφ:Fractions φ.toRingHom)(x:Φ):
  aNC φ w₁ w₂ (Submodule.span E {x}):=by
 obtain⟨P,Q,hQ,he⟩:=hφ x
 change φ P=x*φ Q at he
 obtain⟨a,hp⟩:=aNJ φ w₁ w₂ P
 obtain⟨b,hq⟩:=aNJ φ w₁ w₂ Q
 refine⟨a+b,φ Q,hQ,aOI (Nat.le_add_left ..) (Nat.le_add_left ..) hq,?_⟩
 intro y hy
 obtain⟨r,rfl⟩:=Submodule.mem_span_singleton.mp hy
 rw[mul_smul_comm,mul_comm,←he]
 exact Submodule.smul_mem _ _ (aOI (Nat.le_add_right ..) (Nat.le_add_right ..) hp)
theorem aNC.sup(hS:aNC φ w₁ w₂ S)(hT:aNC φ w₁ w₂ T):
  aNC φ w₁ w₂ (S⊔T):=by
 obtain⟨a,x,hx,ha,hs⟩:=hS
 obtain⟨b,y,hy,hb,ht⟩:=hT
 refine⟨a+b,x*y,mul_ne_zero hx hy,combine ha hb,?_⟩
 intro z hz
 obtain⟨r,hr,s,hs',rfl⟩:=Submodule.mem_sup.mp hz
 rw[mul_add,mul_right_comm x y r,mul_assoc x y s]
 exact add_mem (combine (hs _ hr) hb) (combine ha (ht _ hs'))
theorem aNM(hφ:Fractions φ.toRingHom)(hs:S.FG):aNC φ w₁ w₂ S:=by
 exact Submodule.fg_induction (motive:=fun S _=>aNC φ w₁ w₂ S)
  (aNN hφ) (fun _ _ _ _ hx hy=>hx.sup hy) S hs
theorem aNV(E:Type)[Field E][Algebra E Φ](h:Polynomial Φ):
  (aNp E h).FG:=by
 refine(Submodule.fg_span_singleton _).mul ?_
 generalize parts h=I
 induction I using Finset.induction_on with
 | empty=>rw[prod_empty,Submodule.one_eq_span];exact Submodule.fg_span_singleton _
 | @insert f I hi ih=>
  rw[prod_insert hi]
  exact((Submodule.fg_span (Finsupp.finite_range f.coeff)).pow _).mul ih
end aaa.aaf
end
end
end
