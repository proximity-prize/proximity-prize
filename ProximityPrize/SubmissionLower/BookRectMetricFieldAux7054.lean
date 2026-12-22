import ProximityPrize.SubmissionLower.BookRectMetricFieldTriple7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricFieldAux7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

def sideways (A₀ : Factors S) (p : Poly4) := ∏ q ∈ A₀.s.erase p, q

lemma sideways.dvd (A₀ : Factors S) (hp : p ∈ A₀.s) : p * sideways A₀ p ∣ S := by
  have hh := A₀.prod_dvd (Subset.refl _) (fun _ => 1) (G:=S)
    (fun _ h => by rw [pow_one];exact A₀.dvd h)
  simp only [pow_one] at hh
  rwa [sideways,mul_prod_erase _ (fun q => q) hp]

lemma sideways.free (A₀ : Factors S) (hp : p ∈ A₀.s) : ¬p ∣ sideways A₀ p := by
  intro hd
  obtain ⟨q,hq,hg⟩ := ((A₀.irr _ hp).prime.dvd_finsetProd_iff (fun q => q)).mp hd
  exact A₀.not_dvd hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm hg

lemma relative_deriv (h : Room L) (hn : S ≠ 0) (hc : HasCap4 S (L,0))
    (A₀ : Factors S) (hp : p ∈ A₀.s) :
    ∃ i : Fin 4, ¬ p ∣ pderiv i p * sideways A₀ p ∧
      HasCap4 (pderiv i p * sideways A₀ p) (L,0) := by
  have hi := A₀.irr _ hp
  have hc1 := divides_cap hn hc (A₀.dvd hp)
  have hc2 := divides_cap hn hc (sideways.dvd A₀ hp)
  have hy : sideways A₀ p ≠ 0 := right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hn (sideways.dvd A₀ hp))
  have hZ2 := isZFree_of_hasCap4 (divides_cap hn hc
    ((dvd_mul_left _ p).trans (sideways.dvd A₀ hp)))
  have hZ1 := isZFree_of_hasCap4 hc1
  obtain ⟨i,hd,hl⟩ := can_fall ((Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime)
    hi.ne_zero (Ideal.mem_span_singleton_self p) (h.limit hc1)
  refine ⟨i,fun hm => ?_,?_⟩
  · obtain ⟨q,hq⟩ := (hi.prime.dvd_or_dvd hm).resolve_right (sideways.free A₀ hp)
    rw [hq,totalDegree_mul_of_isDomain hi.ne_zero (right_ne_zero_of_mul (hq ▸ hd))] at hl
    omega
  have hx := leCap4_exactCap4_of_hasCap4 hc2
  rw [exactCap4_mul hi.ne_zero hy] at hx
  exact hasCap4_mono (c1:=addClass4 (exactCap4 p,0) (exactCap4 (sideways A₀ p),0))
    ⟨hx,Nat.le_refl 0⟩
    (hasCap4_mul (static_deriv (hasCap4_exactCap4 hZ1) i) (hasCap4_exactCap4 hZ2))


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldAux7054

section RectMetricFieldOver7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

def load (A₀ : Factors S) (I : Ideal Poly4) := ∑ p ∈ A₀.s, A₀.m p * level I p

def mild (A₀ : Factors S) (r : ℕ) (I : Ideal Poly4) :=
  ∀ p ∈ A₀.s, p ∈ I → A₀.m p ≤ r

lemma overload (h : mild A₀ r I) (hr : r < load A₀ I) (hp : p ∈ A₀.s) (i : Fin 4) :
    pderiv i p * sideways A₀ p ∈ I := by
  by_contra he
  have hd : pderiv i p ∉ I := fun hm => he (I.mul_mem_right _ hm)
  have hg : sideways A₀ p ∉ I := fun hm => he (I.mul_mem_left _ hm)
  have hf : level I p ≤ 1 := Depth.le ⟨[i],rfl,hd⟩
  have hu (q) (hq : q ∈ A₀.s) (hne : q ≠ p) : q ∉ I := by
    intro hh
    apply hg
    obtain ⟨s,hs⟩ := Finset.dvd_prod_of_mem (fun q => q) (mem_erase.mpr ⟨hne,hq⟩)
    rw [sideways,hs]
    exact I.mul_mem_right _ hh
  have hv (q) (hn : q ∉ I) : level I q = 0 := Nat.eq_zero_of_le_zero (Depth.le ⟨[],rfl,hn⟩)
  apply hr.not_ge
  rw [load,sum_eq_single_of_mem p hp (fun q hq hn => by rw [hv q (hu _ hq hn),mul_zero])]
  by_cases hm : p ∈ I
  · exact (Nat.mul_le_mul_left _ hf).trans (by rw [mul_one];exact h _ hp hm)
  rw [hv _ hm,mul_zero]
  exact Nat.zero_le _

lemma overload_fee (h : Room L) (hm : RangeOK M) (hn : S ≠ 0) (hc : HasCap4 S (L,0))
    (A₀ : Factors S) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, mild A₀ r (origin M F γ) ∧ r < load A₀ (origin M F γ))
    (hp : p ∈ A₀.s) :
    (∑ γ ∈ Δ, (level (origin M F γ) p:ℚ)) ≤ 1100000 * (M4 (exactCap4 p) L L:ℚ) := by
  have hh := divides_cap hn hc (A₀.dvd hp)
  obtain ⟨i,hi,hc'⟩ := relative_deriv h hn hc A₀ hp
  let E := Δ.filter fun γ => p ∈ origin M F γ
  have ht : E ⊆ Δ := filter_subset _ _
  rw [←sum_subset ht (fun γ hγ h => by
    have hx : p ∉ origin M F γ := fun hv => h (mem_filter.mpr ⟨hγ,hv⟩)
    simp [Nat.eq_zero_of_le_zero (Depth.le (p:=p) (I:=origin M F γ) ⟨[],rfl,hx⟩)])]
  refine h.pair_weighted hm (A₀.irr _ hp) hi
    (hasCap4_exactCap4 (isZFree_of_hasCap4 hh)) hc' hh (chamber4_exactCap4 _)
    ⟨i,dvd_mul_right _ _⟩ (ht.trans hs) ?_
  intro γ hγ
  obtain ⟨hg,hv⟩ := ho _ (ht hγ)
  exact ⟨(mem_filter.mp hγ).2,overload hg hv hp i⟩


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldOver7054

section RectMetricFieldCost7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

theorem overload_total (h : Room L) (hm : RangeOK M) (hn : S ≠ 0) (hc : HasCap4 S (L,0))
    (A₀ : Factors S) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, mild A₀ r (origin M F γ) ∧ r < load A₀ (origin M F γ)) :
    ((r:ℚ)+1)*Δ.card ≤ 1100000 * (J4 L : ℚ) := by
  have ht : ((r:ℚ)+1)*Δ.card ≤ ∑ γ ∈ Δ, (load A₀ (origin M F γ) : ℚ) := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun γ hγ => by exact_mod_cast (show r+1 ≤ _ from (ho γ hγ).2)
  apply ht.trans
  simp only [load,Nat.cast_sum,Nat.cast_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_ceiling h hn hc A₀) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [←mul_sum,mul_left_comm (1100000:ℚ)]
  exact mul_le_mul_of_nonneg_left (overload_fee h hm hn hc A₀ hs ho hp) (Nat.cast_nonneg _)

lemma fact_hit (A₀ : Factors S) (hi : I.IsPrime) (h : S ∈ I) :
    ∃ p ∈ A₀.s, p ∈ I := by
  have hm : ∏ p ∈ A₀.s, p^A₀.m p ∈ I := by
    obtain ⟨t,ht⟩ := A₀.repr.symm.dvd
    rw [ht]
    exact I.mul_mem_right _ h
  obtain ⟨p,hp,hh⟩ := hi.prod_mem_iff.mp hm
  exact ⟨p,hp,hi.mem_of_pow_mem _ hh⟩


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldCost7054

section RectMetricFieldSignal7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

open Koala7000.FloorBeforeFrob (Poly3 emb34 proj43 proj43_emb34 emb34_proj43_of_isZFree coeff_zCoeff)

lemma zero_coeff (hi : p.degreeOf 3 < i) : zCoeff i p = 0 := by
  ext m
  rw [coeff_zCoeff,show (0:Poly4).coeff m = 0 by simp]
  split
  · by_contra hn
    have h := power_up (mem_support_iff.mpr hn) 3
    simp at h
    omega
  exact rfl

lemma blackout (h : ¬Visible f (mark M F γ)) (i j : ℕ) :
    zCoeff i (f.coeff j) ∈ origin M F γ := by
  by_cases hi : i ≤ (f.coeff j).degreeOf 3
  · have hv : Polynomial.C (zCoeff i (f.coeff j)) ∈ mark M F γ :=
      Classical.byContradiction (fun hn => h ⟨j,i,hi,hn⟩)
    rw [mark,point,mem_locus,Polynomial.eval_C] at hv
    exact RingHom.mem_ker.mpr ((eval_staticJetPoint_eq_jetPoint M F γ (isZFree_zCoeff _ _)).trans
      (RingHom.mem_ker.mp hv))
  rw [zero_coeff (lt_of_not_ge hi)]
  exact Ideal.zero_mem _

def pureForm (f : Poly5) := ∀ p : Poly3, Irreducible p → ¬∀ j i, emb34 p ∣ zCoeff i (f.coeff j)

lemma proj_irr (hp : Irreducible p) (h : IsZFree p) : Irreducible (proj43 p) := by
  have he := emb34_proj43_of_isZFree h
  refine ⟨fun hv => hp.not_isUnit (he ▸ hv.map emb34),?_⟩
  intro x y hxy
  have ht : p = emb34 x * emb34 y := by rw [←he,hxy,map_mul]
  rcases hp.isUnit_or_isUnit ht with hu|hu
  · exact .inl (by simpa only [proj43_emb34] using hu.map proj43)
  exact .inr (by simpa only [proj43_emb34] using hu.map proj43)

lemma pureForm.cross (hf : pureForm f) (hp : Irreducible p) (hz : IsZFree p) :
    ∃ j i, ¬ p ∣ zCoeff i (f.coeff j) := by
  by_contra! hx
  exact hf _ (proj_irr hp hz) (by rw [emb34_proj43_of_isZFree hz];exact hx)

lemma live_term (hn : f ≠ 0) :
    ∃ i j, zCoeff i (f.coeff j) ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, f.coeff j ≠ 0 := by
    by_contra! hm
    exact hn (by ext j;rw [hm,Polynomial.coeff_zero])
  obtain ⟨i,hi⟩ := exists_zCoeff_ne_zero hj
  exact ⟨i,j,hi⟩


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldSignal7054

section RectMetricFieldVisible7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

lemma pureForm.price (hf : pureForm f) (h : Room L) (hm : RangeOK M) (hn : f ≠ 0)
    (hc : ∀ j, HasCap4 (f.coeff j) (L,a))
    (hs : Δ ⊆ Γ) (ho : ∀ γ ∈ Δ, ¬Visible f (mark M F γ)) :
    (Δ.card:ℚ) ≤ 542000*(J4 L:ℚ) := by
  obtain ⟨i,j,h0⟩ := live_term hn
  let S := zCoeff i (f.coeff j)
  have hS : HasCap4 S (L,0) := hasCap4_zCoeff (hc j) i
  obtain ⟨A₀⟩ := factors_exist (P:=S) h0
  have hu : ∀ γ ∈ Δ, ∃ p ∈ A₀.s, p ∈ origin M F γ :=
    fun γ hγ => fact_hit A₀ (origin.prime _ _ _) (blackout (ho _ hγ) i j)
  have ht := element_cover A₀.s (fun p γ => p ∈ origin M F γ) (fun _ => (1:ℚ)) (by simp) hu
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (mass_ceiling h h0 hS A₀) (by norm_num)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hP := divides_cap h0 hS (A₀.dvd hp)
  have hZ := isZFree_of_hasCap4 hP
  obtain ⟨l,r,he⟩ := hf.cross (A₀.irr p hp) hZ
  let B := Δ.filter fun γ => p ∈ origin M F γ
  have hb : B ⊆ Δ := filter_subset _ _
  refine le_trans (h.pair (F:=F) hm (A₀.irr p hp) he (hasCap4_exactCap4 hZ)
    (hasCap4_zCoeff (hc l) r) hP (chamber4_exactCap4 p) (hb.trans hs)
      (fun _ hγ => ⟨(mem_filter.mp hγ).2,blackout (ho _ (hb hγ)) r l⟩)) ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (term_nonneg h p)
    (by exact_mod_cast A₀.pos _ hp)) (by norm_num)


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldVisible7054

section RectMetricFieldMarks7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

def found (J : Ideal Jets5) (m : ℕ) (x : Jets5) := ¬high J 1 1 (m+1) x

lemma found.times (hp : J.IsPrime) (hl : n+m < p7000)
    (hn : found J n x) (hm : found J m y) : found J (n+m) (x*y) :=
  fun h => hm (h.divide hn hp (by decide) (by decide) hl)

lemma found.one (hp : J.IsPrime) : found J 0 1 :=
  fun h => hp.one_notMem (h.here (by simp))

lemma found.powers (hp : J.IsPrime) (h : found J n x)
    (hl : m*n < p7000) : found J (m*n) (x^m) := by
  induction m with
  | zero => rw [zero_mul,pow_zero];exact found.one hp
  | succ m ih =>
    rw [Nat.succ_mul] at hl ⊢
    rw [pow_succ]
    exact found.times hp hl (ih (by omega)) h

lemma found.prod (hp : J.IsPrime) (s : Finset Poly4) (g : Poly4 → Jets5) (m : Poly4 → ℕ)
    (hf : ∀ p ∈ s, found J (m p) (g p)) (hl : (∑ p ∈ s, m p) < p7000) :
    found J (∑ p ∈ s, m p) (∏ p ∈ s, g p) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact found.one hp
  | insert p s h ih =>
    rw [sum_insert h] at hl ⊢
    rw [prod_insert h]
    exact found.times hp hl (hf _ (mem_insert_self _ _))
      (ih (fun q hq => hf _ (mem_insert_of_mem hq)) (by omega))

lemma lift_jet (l : List (Fin 4)) (p : Poly4) :
    iterateD (l.map Fin.castSucc) (base p) = base (jet l p) := by
  induction l <;> simp only [List.map_nil,List.map_cons,jet,iterateD,deriv_base, *]

lemma watch (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K)
    (hn : p ≠ 0) (hl : p.totalDegree < p7000) (hc : HasCap4 p (L,0)) :
    found (liftIdeal (mark M F γ)) (level (origin M F γ) p) (base p) := by
  obtain ⟨l,he,hx⟩ := level.exists (origin.prime M F γ) hn hl
  intro h
  have hw : wordWt 1 1 (l.map Fin.castSucc) = level (origin M F γ) p := by
    simp [wordWt,stepWt,Function.comp_def,he]
  have hh := h (l.map Fin.castSucc) (by omega)
  rw [lift_jet,base,mem_pack,mark,point,mem_locus,Polynomial.eval_C] at hh
  apply hx
  exact RingHom.mem_ker.mpr ((eval_staticJetPoint_eq_jetPoint M F γ
    (isZFree_of_hasCap4 (static_jet hc l))).trans (RingHom.mem_ker.mp hh))


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldMarks7054

section RectMetricFieldRemoval7054

set_option maxHeartbeats 1370000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

open Koala7000.Cascade26A (exactClass4_mul exactClass4_one exactClass4_pow
  exactClass4_le_of_dvd leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {A₀ : Factors S}

lemma locate (h : Room L) (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A₀ : Factors S)
    (hh : load A₀ (origin M F γ) ≤ r) (hl : r < p7000) :
    found (liftIdeal (mark M F γ)) r (base S) := by
  let J := liftIdeal (mark M F γ)
  have hP : (mark M F γ).IsPrime := point_prime _ _
  have hp : J.IsPrime := Ideal.map_isPrime_of_equiv _
  let O := origin M F γ
  have he : found J (load A₀ O) (∏ p ∈ A₀.s, (base p)^A₀.m p) := by
    refine found.prod hp A₀.s _ _ ?_ (hh.trans_lt hl)
    intro p hpm
    have hg := divides_cap hn hc (A₀.dvd hpm)
    exact found.powers hp (watch M F γ (A₀.irr p hpm).ne_zero (h.limit hg) hg)
      (lt_of_le_of_lt (Finset.single_le_sum (f:=fun p => A₀.m p * level O p)
        (fun _ _ => Nat.zero_le _) hpm) (hh.trans_lt hl))
  obtain ⟨q,hq⟩ := A₀.repr.symm.dvd
  have hg : (∏ p ∈ A₀.s, (base p)^A₀.m p) = base q * base S := by
    rw [mul_comm,base,base,←map_mul,←map_mul,←hq,map_prod,map_prod]
    simp only [base,map_pow]
  intro hs
  apply he
  rw [hg]
  exact (hs.weaken (Nat.succ_le_succ hh)).mul (by decide) (by decide) _

lemma reduce_order {q₀ : ℕ} (h : Room L) (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A₀ : Factors S)
    (hh : load A₀ (origin M F γ) ≤ r) (hr : r < p7000)
    (ht : 0 < a') (hq : 0 < q₀) (he : 0 < e) (hl : n < p7000)
    (h0 : reserve (liftIdeal (mark M F γ)) a' t n (base S * x))
    (hb : a'*r + spend a' t e q₀ m ≤ n) :
    high (liftIdeal (mark M F γ)) e q₀ (m+1) x := by
  have hp : (mark M F γ).IsPrime := point_prime _ _
  have hw : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have h3 : pderiv 3 (base S) = 0 := by
    change pderiv (3:Fin 4).castSucc (base S) = 0
    rw [deriv_base,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (slice_degree hc)),
      base,map_zero,map_zero]
  have h4 : pderiv 4 (base S) = 0 := by rw [base,pack_v,Polynomial.derivative_C,map_zero]
  exact (h0.drop hw h3 h4 ht (locate h hn hc A₀ hh hr) hb hl).budget hq he le_rfl


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldRemoval7054
