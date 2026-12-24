import ProximityPrize.SubmissionLower.BookRectMetricViewHorizon7054
import ProximityPrize.SubmissionLower.Fees7024

set_option autoImplicit false
set_option Elab.async false

section RectMetricFieldTriple7054

set_option maxHeartbeats 2200000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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
open IsLocalRing
variable (D : Derivation BaseField Poly4 Poly4) {B : Ideal Poly4}

private lemma iter_add (n : ℕ) (x y : Poly4) :
    D^[n] (x + y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma iter_product (n : ℕ) {y : Poly4} (hy : ∀ k ≤ n, D^[k] y ∈ B) (x : Poly4) :
    D^[n] (x*y) ∈ B := by
  induction n generalizing x y with
  | zero => exact B.mul_mem_left _ (hy 0 le_rfl)
  | succ n ih =>
    rw [Function.iterate_succ_apply,D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y (D x),iter_add]
    exact B.add_mem (ih (fun k hk => hy (k+1) (Nat.succ_le_succ hk)) _)
      (ih (fun k hk => hy k (Nat.le_succ_of_le hk)) _)

/-- The transverse derivative detects a unit times the nth power at order n.
The entire argument uses ordinary derivatives only up to order r-1. -/
theorem length_triple {r : ℕ} (hr : r ≤ p7000) (hb : B.IsPrime) {x p q z : Poly4}
    (hx : x ∈ B) (hd : D x ∉ B)
    (hz : ∀ i < r, D^[i] z ∈ B)
    (hp : ∀ i < r, D^[i] p ∈ B) (hq : ∀ i < r, D^[i] q ∈ B) :
    (r : ℕ∞) ≤ LengthAt4 (Ideal.span {p,z} ⊔ Ideal.span {q}) B hb := by
  let I := Ideal.span {p,z} ⊔ Ideal.span {q}
  have hm (n : ℕ) (hn : n < r) (f : Poly4) (h : f ∈ I) : D^[n] f ∈ B := by
    obtain ⟨f,hf,g,hg,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp hf
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hg
    rw [←e,mul_comm q c,iter_add,iter_add]
    exact B.add_mem (B.add_mem (iter_product D n (fun k hk => hp k (hk.trans_lt hn)) a)
      (iter_product D n (fun k hk => hz k (hk.trans_lt hn)) b))
      (iter_product D n (fun k hk => hq k (hk.trans_lt hn)) c)
  let L:=Localization.AtPrime B
  let j:=algebraMap Poly4 L
  let J:=I.map j
  let m:=maximalIdeal L
  let «Y» :=Ideal.span {j x}
  have out (n:ℕ) (hn:n < p7000): ∀ s ∉ B,D^[n] (s * x ^ n) ∉ B:=by
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero,mul_one]
      exact hs
    | succ n ih =>
      intro s hs h
      let t:=s * ((n+1:ℕ):Poly4) * D x + x * D s
      have ht:t ∉ B:=by
        intro htB
        have hh:s * ((n+1:ℕ):Poly4) * D x ∈ B:=
          (B.add_mem_iff_left (B.mul_mem_right (D s) hx)).mp htB
        have hh' := (hb.mem_or_mem hh).resolve_right hd
        exact small_cast4 B (Nat.succ_pos n) hn ((hb.mem_or_mem hh').resolve_left hs)
      apply ih (Nat.lt_of_succ_lt hn) t ht
      have eq:D (s * x ^ (n+1)) = t * x ^ n:=by
        rw [D.leibniz,D.leibniz_pow]
        simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ x n,t]
        ring
      rw [Function.iterate_succ_apply,eq] at h
      exact h
  have hno (n:ℕ) (hn:n < r): ¬ «Y» ^ n ≤ J:=by
    intro h
    have hmem:j (x^n) ∈ I.map j:=by
      rw [map_pow]
      exact h (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (j x)) n)
    obtain ⟨s,hs,hprod⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      B.primeCompl L I (x^n)).mp hmem
    exact out n (hn.trans_le hr) s hs (hm n hn _ hprod)
  have hYm: «Y» ≤ m:= (Ideal.span_singleton_le_iff_mem _).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff L B _).mpr hx)
  have step (n:ℕ) (hn:n < r):J ⊔ «Y» ^ (n+1) < J ⊔ «Y» ^ n:=by
    refine lt_of_le_of_ne (sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ n))) ?_
    intro he
    apply hno n hn
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (R:=L) (M:=L) (I:=m) (IsNoetherian.noetherian («Y» ^ n))
    · exact (IsLocalRing.jacobson_eq_maximalIdeal (R:=L) (⊥ : Ideal L) (show (⊥:Ideal L) ≠ ⊤ from bot_ne_top)).ge
    · change «Y» ^ n ≤ J ⊔ m • «Y» ^ n
      rw [smul_eq_mul]
      have h' : «Y» ^ n ≤ J ⊔ «Y» ^ (n+1):=by rw [he]; exact le_sup_right
      rw [pow_succ'] at h'
      exact h'.trans (sup_le_sup le_rfl (Ideal.mul_mono hYm le_rfl))
  have chain (n:ℕ) (hn:n ≤ r): (n:ℕ∞) ≤ Order.coheight (J ⊔ «Y» ^ n):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hn)) 1).trans
        (Order.coheight_add_one_le (step n hn))
  have hc : (r : ℕ∞) ≤ Order.coheight J :=
    (chain r le_rfl).trans (Order.coheight_anti le_sup_left)
  exact hc.trans_eq (Module.length_quotient (R := L) (M := L) (N := J)).symm


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldTriple7054

section RectMetricFieldLength7054

set_option maxHeartbeats 1130000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

lemma chain (i : Fin 4) (n : ℕ) (p : Poly4) :
    jet (List.replicate n i) p = (pderiv i)^[n] p := by
  induction n <;> simp [List.replicate_succ,jet,Function.iterate_succ_apply', *]

lemma deep_length (hp : I.IsPrime) (hn : p ≠ 0) (hl : p.totalDegree < p7000)
    (hi : p ∈ I) (hz : MvPolynomial.X 3 ∈ I) (hc : HasCap4 p (c,0))
    (hq : ∃ i : Fin 4, pderiv i p ∣ q) :
    ((level I p - 1 : ℕ) : ℕ∞) ≤ LengthAt4 (staticSurfaceIdeal p ⊔ Ideal.span {q}) I hp := by
  obtain ⟨x,hx,i,hi3,hd⟩ := level.pivot hp hn hl hi hc
  have hr := (level.upper hp hn hl).trans_lt hl
  apply length_triple (pderiv i) (by omega) hp hx hd
  · intro j hj
    cases j with
    | zero => exact hz
    | succ j =>
      rw [Function.iterate_succ_apply,pderiv_X_of_ne (Ne.symm hi3),Function.iterate_fixed
        (map_zero (pderiv i))]
      exact I.zero_mem
  · intro j hj
    rw [←chain]
    exact level.below (by simp;omega)
  obtain ⟨t,g,rfl⟩ := hq
  intro j hj
  rw [mul_comm]
  refine iter_product _ j ?_ g
  intro k hk
  have ht := level.below (I:=I) (p:=p) (l₀:=(List.replicate k i)++[t])
    (by simp;omega)
  rwa [concat,chain] at ht

def rank (p : Poly4) (I : Ideal Poly4) := max 1 (level I p-1)

lemma rank_ge (p : Poly4) (I : Ideal Poly4) : 1 ≤ rank p I := le_max_left _ _

lemma rank_bound (p : Poly4) (I : Ideal Poly4) : level I p ≤ 2*rank p I := by
  unfold rank
  omega

def join (p q : Poly4) := staticSurfaceIdeal p ⊔ Ideal.span {q}

lemma rank_le (hn : p ≠ 0) (hl : p.totalDegree < p7000)
    (hc : HasCap4 p (c,0)) (hq : ∃ i : Fin 4, pderiv i p ∣ q)
    (hm : (join p q).IsMinimalPrime I) : (rank p I : ℕ∞) ≤ LengthAt4 (join p q) I hm.isPrime := by
  have hp : p ∈ I := hm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _)))
  have hz : MvPolynomial.X 3 ∈ I :=
    hm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  unfold rank
  rw [max_def]
  split
  · exact deep_length hm.isPrime hn hl hp hz hc hq
  simpa using one_le_lengthAt4 hm


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldLength7054

section RectMetricFieldDivisor7054

set_option maxHeartbeats 1750000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

def crosses (p q : Poly4) := (join p q).minimalPrimesFinset

lemma crosses.dim (hp : Irreducible p) (hz : IsZFree p) (hq : q ∉ staticSurfaceIdeal p)
    (hm : I ∈ crosses p q) : DimLE4 I 1 ∧ ¬DimLE4 I 0 := by
  have hCm : (staticSurfaceIdeal p ⊔ Ideal.span {q}).IsMinimalPrime I :=
    Ideal.mem_minimalPrimesFinset.mp hm
  obtain ⟨hs,hd,_,_⟩ := staticSurfaceIdeal_isPrime_and_dim hp hz
  have hcut := natDegree_ext5_principalCut hs hq hCm
  rw [natDegree_affineHilbertPolynomial_ext5_eq (staticSurfaceIdeal p),hd] at hcut
  exact ⟨(dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega),
    fun h => by have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h;omega⟩

lemma divisor_sum (hp : Irreducible p) (hq : q ∉ staticSurfaceIdeal p)
    (hc : HasCap4 p (c,0)) (ht : HasCap4 q (L,0))
    (hh : Chamber4 c) (hL : Chamber4 L) (hx : leCap4 J0Class4.1 L)
    (rate : Ideal Poly4 → ℕ)
    (hw : ∀ I (hm : (join p q).IsMinimalPrime I),
        (rate I:ℕ∞) ≤ LengthAt4 (join p q) I hm.isPrime) :
    (∑ I ∈ crosses p q, (rate I:ℚ) * curveDeg4 I (L,0)) ≤ (M4 c L L : ℚ) := by
  have hz := isZFree_of_hasCap4 hc
  obtain ⟨hs,_,hd,_⟩ := staticSurfaceIdeal_isPrime_and_dim hp hz
  let cs : Fin 4 → Class4 := ![(c,0),(L,0),(L,0),UClass4]
  have hch : ∀ i, Chamber4 (cs i).1 := by
    intro i
    fin_cases i <;> [exact hh;exact hL;exact hL;exact chamber4_U]
  obtain ⟨hd1,ht1,hu1,hw1⟩ := hx
  simp only [J0Class4] at hd1 ht1 hu1 hw1
  have hcov : CoversCoords4 cs := by
    refine ⟨⟨1,hd1⟩,⟨1,ht1,?_,hd1⟩,⟨1,hu1,ht1,?_,hd1⟩,⟨3,by simp [cs,UClass4]⟩⟩
    all_goals change 1 ≤ L.2.2.2;omega
  have hv := divisorBound4_poly4 hcov (staticSurfaceIdeal p) {1} 2 hs (by decide) (by simpa using hd)
    q (by simpa [cs] using ht) hq (crosses p q) id rate (Set.injOn_id _)
    (fun I hI => ⟨Ideal.mem_minimalPrimesFinset.mp hI,hw _ (Ideal.mem_minimalPrimesFinset.mp hI)⟩)
  have hsurf := mixedDeg4_staticSurfaceIdeal_le hch hp hz (by simpa [cs] using hc)
    (by simpa [cs] using hasCap4_X_3)
  simp only [id_eq,show insert (2:Fin 4) ({1}:Finset (Fin 4)) = {1,2} by decide] at hv
  refine le_trans (le_of_eq ?_) (hv.trans (hsurf.trans_eq ?_))
  · refine Finset.sum_congr rfl fun I hI => ?_
    rw [mixedDeg4_curve_eq_curveDeg4_at (crosses.dim hp hz hq hI).1 hch (i:=1) (by
      simp only [cs,Equiv.swap_apply_def,Fin.reduceEq,ite_true,ite_false,leClass4,leCap4,
        addClass4,addCap4,unitClass4,unitCap4,UClass4,Matrix.cons_val_zero,
        Matrix.cons_val]
      exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩)]
    rfl
  simp [I4,cs,UClass4]


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldDivisor7054

section RectMetricFieldSmall7054

set_option maxHeartbeats 1130000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

abbrev origin (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (γ : K) := pointKer4 (staticJetPoint M F γ)

lemma origin.prime (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (γ : K) : (origin M F γ).IsPrime := RingHom.ker_isPrime _

lemma constant_le (hm : RangeOK M) : Cstat (b7000 + M.overhead.toNat) ≤ 542000 := by
  have hv := hm.hi
  unfold Cstat n7000 T7000 b7000
  rw [max_le_iff]
  refine ⟨by omega,?_⟩
  apply le_trans (b:=2+541998) _ (by decide)
  apply Nat.add_le_add_left
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

lemma small_curve (hm : RangeOK M) (hh : Chamber4 L) (hx : leCap4 J0Class4.1 L)
    (hd : L.1 ≤ 16000) (hp : I.IsPrime) (hi : DimLE4 I 1) (hn : ¬DimLE4 I 0)
    (hz : MvPolynomial.X 3 ∈ I) (hc : HasCap4 p (L,0)) (hp0 : p ≠ 0)
    (hp' : p ∈ I) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, I ≤ origin M F γ) :
    (Δ.card:ℚ) ≤ 542000 * curveDeg4 I (L,0) := by
  have hnn : 0 ≤ curveDeg4 I (L,0) := mixedDeg4_nonneg _ I {0} (by simpa using hi)
  by_cases ht : Δ = ∅
  · rw [ht,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨γ,hγ⟩ := nonempty_iff_ne_empty.mpr ht
  have hJ : 1 ≤ curveDeg4 I J0Class4 :=
    one_le_curveDeg4_J0_of_vertical hp hi hn (ho γ hγ) (by
      simpa [staticJetPoint,polyJetPoint] using hz)
  have hdeg := hJ.trans (curveDeg4_mono hi chamber4_J0 hh (c2:= (L,0)) ⟨hx,le_rfl⟩)
  have hf := static_curve_count_of_mem M F hm.lo (hm.hi.trans (by decide)) hp hi hh (hd.trans_lt (by decide))
    hdeg hp0 hc hp' hs ho
  exact hf.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast constant_le hm) hnn)


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldSmall7054

section RectMetricFieldTax7054

set_option maxHeartbeats 1510000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

lemma weighted_curve (hm : RangeOK M) (hh : Chamber4 L) (hx : leCap4 J0Class4.1 L)
    (hd : L.1 ≤ 16000) (hp : I.IsPrime) (hi : DimLE4 I 1) (hn : ¬DimLE4 I 0)
    (hz : MvPolynomial.X 3 ∈ I) (hc : HasCap4 p (L,0)) (hp0 : p ≠ 0)
    (hp' : p ∈ I) (hs : Δ ⊆ Γ) (ho : ∀ γ ∈ Δ, I ≤ origin M F γ) :
    (∑ γ ∈ Δ, (level (origin M F γ) p:ℚ)) ≤ 1100000 * ((rank p I:ℚ) * curveDeg4 I (L,0)) := by
  have hnn : 0 ≤ curveDeg4 I (L,0) := mixedDeg4_nonneg _ I {0} (by simpa using hi)
  have hr := small_curve hm hh hx hd hp hi hn hz hc hp0 hp' hs ho
  have hdeg := (total_static hc).trans hd
  have hlt := hdeg.trans_lt (show 16000 < p7000 by decide)
  obtain ⟨l,he,hl⟩ := level.exists hp hp0 hlt
  let bad := fun γ => eval (staticJetPoint M F γ) (jet l p) = 0
  have hbad : ((Δ.filter bad).card:ℚ) ≤ curveDeg4 I (L,0) :=
    curve_proper_cut_count (c:=(L,0)) M F hp hi hh (static_jet hc l) hl _
      (staticJetPoint_injOn M F) ((filter_subset _ _).trans hs)
      (fun γ h => ho γ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hv (γ : K) : (level (origin M F γ) p:ℚ) ≤
      2*(rank p I:ℚ)+(if bad γ then 16000 else 0) := by
    split
    · have hx : (level (origin M F γ) p:ℚ) ≤ 16000 := by
        exact_mod_cast (level.upper (origin.prime M F γ) hp0 hlt).trans hdeg
      exact hx.trans (le_add_of_nonneg_left (by positivity))
    next hbg =>
      rw [add_zero]
      have hl' : jet l p ∉ origin M F γ := fun h => hbg (RingHom.mem_ker.mp h)
      exact_mod_cast (Depth.le (I:=origin M F γ) (p:=p) ⟨l,he,hl'⟩).trans (rank_bound p I)
  apply le_trans (sum_le_sum fun γ (_ : γ ∈ Δ) => hv γ)
  rw [sum_add_distrib,←Finset.sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have htop := mul_le_mul_of_nonneg_right hr (show (0:ℚ) ≤ 2*(rank p I:ℚ) by positivity)
  have hu : curveDeg4 I (L,0) ≤ (rank p I:ℚ)*curveDeg4 I (L,0) :=
    le_mul_of_one_le_left hnn (by exact_mod_cast rank_ge p I)
  linarith only [htop,hu,hbad]


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldTax7054

section RectMetricFieldAdd7054

set_option maxHeartbeats 1420000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

lemma element_cover {α : Type} (t : Finset α) (P : α → K → Prop)
    [∀ a, DecidablePred (P a)] (Q : K → ℚ) (hq : ∀ γ, 0 ≤ Q γ)
    (hc : ∀ γ ∈ Δ, ∃ a ∈ t, P a γ) :
    (∑ γ ∈ Δ, Q γ) ≤ ∑ a ∈ t, ∑ γ ∈ Δ.filter (P a), Q γ := by
  simp only [sum_filter]
  rw [sum_comm (s:=t)]
  refine sum_le_sum fun γ hγ => ?_
  obtain ⟨a,ha,hp⟩ := hc γ hγ
  refine le_trans ?_ (single_le_sum (f:=fun i => if P i γ then Q γ else 0)
    (fun i _ => by split;exact hq _;exact le_rfl) ha)
  rw [ite_eq_left hp]

lemma accumulate (hp : Irreducible p) (hq : q ∉ staticSurfaceIdeal p)
    (hc : HasCap4 p (c,0)) (ht : HasCap4 q (L,0))
    (hh : Chamber4 c) (hL : Chamber4 L) (hx : leCap4 J0Class4.1 L)
    (rate : Ideal Poly4 → ℕ)
    (hw : ∀ I (hm : (join p q).IsMinimalPrime I),
        (rate I:ℕ∞) ≤ LengthAt4 (join p q) I hm.isPrime)
    (hs : Δ ⊆ Γ)
    (H : ℚ) (hH : 0 ≤ H) (Q : K → ℚ) (hQ : ∀ γ, 0 ≤ Q γ)
    (ho : ∀ γ ∈ Δ, p ∈ origin M F γ ∧ q ∈ origin M F γ)
    (hu : ∀ I, I.IsPrime → DimLE4 I 1 → ¬DimLE4 I 0 →
      MvPolynomial.X 3 ∈ I → p ∈ I →
      ∀ A ⊆ Γ, (∀ γ ∈ A, I ≤ origin M F γ) →
      (∑ γ ∈ A, Q γ) ≤ H*((rate I:ℚ) * curveDeg4 I (L,0))) :
    (∑ γ ∈ Δ, Q γ) ≤ H * (M4 c L L:ℚ) := by
  have hd := divisor_sum hp hq hc ht hh hL hx rate hw
  refine le_trans (element_cover (crosses p q) (fun I γ => I ≤ origin M F γ) Q hQ ?_)
    (le_trans ?_ (mul_le_mul_of_nonneg_left hd hH))
  · intro γ hγ
    obtain ⟨h1,h2⟩ := ho γ hγ
    have he : join p q ≤ origin M F γ := by
      apply sup_le _ ((Ideal.span_singleton_le_iff_mem _).mpr h2)
      apply Ideal.span_le.mpr
      rintro t (rfl|ht)
      · exact h1
      change t = MvPolynomial.X 3 at ht
      rw [ht]
      exact RingHom.mem_ker.mpr (by simp [staticJetPoint,polyJetPoint])
    have hi := origin.prime M F γ
    obtain ⟨I,hI,hj⟩ := Ideal.exists_minimalPrimes_le he
    exact ⟨I,Ideal.mem_minimalPrimesFinset.mpr hI,hj⟩
  rw [mul_sum]
  refine sum_le_sum fun I hI => ?_
  obtain ⟨h1,h2⟩ := crosses.dim hp (isZFree_of_hasCap4 hc) hq hI
  have hi : (join p q).IsMinimalPrime I := Ideal.mem_minimalPrimesFinset.mp hI
  exact hu I hi.isPrime h1 h2
    (hi.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
    (hi.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))))
    _ ((filter_subset _ _).trans hs) (fun _ h => (mem_filter.mp h).2)


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldAdd7054

section RectMetricFieldRoom7054

set_option maxHeartbeats 1130000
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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

structure Room (L : Cap4) : Prop where
  ok : Chamber4 L
  big : leCap4 J0Class4.1 L
  low : L.1 ≤ 16000

lemma Room.limit (h : Room L) (hc : HasCap4 p (L,0)) : p.totalDegree < p7000 :=
  ((total_static hc).trans h.low).trans_lt (by decide)

lemma Room.pair (h : Room L) (hm : RangeOK M)
    (hp : Irreducible p) (hq : ¬ p ∣ q)
    (hc : HasCap4 p (c,0)) (ht : HasCap4 q (L,0)) (hc' : HasCap4 p (L,0))
    (hh : Chamber4 c) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, p ∈ origin M F γ ∧ q ∈ origin M F γ) :
    (Δ.card:ℚ) ≤ 542000 * (M4 c L L:ℚ) := by
  have hn : q ∉ staticSurfaceIdeal p := mt
    (Koala7044.Graph.zpart (isZFree_of_hasCap4 hc) (isZFree_of_hasCap4 ht)).mp hq
  have hh' := accumulate hp hn hc ht hh h.ok h.big (fun _ => 1)
    (fun _ hi => by simpa using one_le_lengthAt4 hi) hs 542000 (by decide)
      (fun _ => 1) (by simp) ho (by
        intro I hI h1 h2 hz hP A hA hH
        simpa using small_curve hm h.ok h.big h.low hI h1 h2 hz hc' hp.ne_zero hP hA hH)
  simpa using hh'

lemma Room.pair_weighted (h : Room L) (hm : RangeOK M)
    (hp : Irreducible p) (hq : ¬ p ∣ q)
    (hc : HasCap4 p (c,0)) (ht : HasCap4 q (L,0)) (hc' : HasCap4 p (L,0))
    (hh : Chamber4 c) (hd : ∃ i : Fin 4, pderiv i p ∣ q) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, p ∈ origin M F γ ∧ q ∈ origin M F γ) :
    (∑ γ ∈ Δ, (level (origin M F γ) p:ℚ)) ≤ 1100000 * (M4 c L L:ℚ) := by
  have hn : q ∉ staticSurfaceIdeal p := mt
    (Koala7044.Graph.zpart (isZFree_of_hasCap4 hc) (isZFree_of_hasCap4 ht)).mp hq
  exact accumulate hp hn hc ht hh h.ok h.big (rank p)
    (fun _ hi => rank_le hp.ne_zero (h.limit hc') hc hd hi) hs 1100000 (by decide)
      (fun γ => (level (origin M F γ) p:ℚ)) (fun _ => Nat.cast_nonneg _) ho
      (fun _ hI h1 h2 hz hP _ hA hH =>
        weighted_curve hm h.ok h.big h.low hI h1 h2 hz hc' hp.ne_zero hP hA hH)


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldRoom7054

section RectMetricFieldStack7054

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
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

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

lemma divides_cap (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (hp : p ∣ S) : HasCap4 p (L,0) :=
  hasCap4_mono (leClass4_trans (exactClass4_le_of_dvd hn hp) (leClass4_exactClass4_of_hasCap4 hc))
    (hasCap4_exactClass4 _)

lemma mass_eq (s : Finset Poly4) (m : Poly4 → ℕ) (hs : ∀ p ∈ s, p ≠ 0) (L : Cap4) :
    (∑ p ∈ s, (m p:ℚ) * M4 (exactCap4 p) L L) =
    (M4 (exactCap4 (∏ p ∈ s, p^m p)) L L : ℚ) := by
  induction s using Finset.induction_on with
  | empty =>
    have hh : exactCap4 1 = (0,0,0,0) := congrArg Prod.fst exactClass4_one
    simp [hh,M4,M4Z,cap4Z]
  | insert p s hp ih =>
    have h0 := hs p (mem_insert_self _ _)
    have ht : ∀ p ∈ s, p ≠ 0 := fun q hq => hs _ (mem_insert_of_mem hq)
    have hq : exactCap4 (p^m p) = scaleCap4 (m p) (exactCap4 p) :=
      congrArg Prod.fst (exactClass4_pow h0 _)
    rw [sum_insert hp,prod_insert hp,ih ht,exactCap4_mul (pow_ne_zero _ h0)
      (prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (ht q hq)),M4_add_left,hq,M4_scale_left]
    push_cast
    rfl

lemma mass_ceiling (h : Room L) (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A₀ : Factors S) :
    (∑ p ∈ A₀.s, (A₀.m p:ℚ) * M4 (exactCap4 p) L L) ≤ (J4 L:ℚ) := by
  rw [mass_eq _ _ (fun p hp => (A₀.irr p hp).ne_zero),←M4_diag]
  exact_mod_cast M4_mono (chamber4_exactCap4 _) h.ok h.ok h.ok h.ok h.ok
    (leCap4_exactCap4_of_hasCap4 (divides_cap hn hc A₀.repr.dvd)) (leCap4_refl _) (leCap4_refl _)

lemma term_nonneg (h : Room L) (p : Poly4) : (0:ℚ) ≤ (M4 (exactCap4 p) L L:ℚ) := by
  exact_mod_cast M4_nonneg (chamber4_exactCap4 p) h.ok h.ok


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldStack7054
