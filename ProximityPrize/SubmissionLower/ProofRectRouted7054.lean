import ProximityPrize.SubmissionLower.ProofRectRay7054
import ProximityPrize.SubmissionLower.ProofRectFlatCost7054

set_option autoImplicit false
set_option Elab.async false

section RectRouted7054

set_option maxHeartbeats 430000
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
local instance : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open Koala6979
open Koala6979.Solve15 (branches branch_mem wt_eq local_upper)
open K1_13_7_2_5_4 (saturate le_saturate regular_saturate)
variable {I P : Ideal Poly5} {n w : ℕ} {l : List Poly5}

variable {g₀ : Ideal Poly5 → Poly5} {S : Finset (Fin 5)} {i : Fin 5} {k : ℚ}

def allot (D : Bounds) (l : List Poly5) (i : Fin 5) (S : Finset (Fin 5)) :=
  Bound (seq l) (insert i S).card ∧ mass D.shape (seq l) (insert i S) ≤ (volume D.c D.b : ℚ)

def Meets (l : List Poly5) (g₀ : Ideal Poly5 → Poly5) (w : ℕ) (W : Ideal Poly5) :=
  Routed l g₀ W ∧ w ≤ tally (Ideal.ofList l) W g₀

theorem routed_count (hi : i ∉ S) (h : allot D l i S)
    (hf : ∀ V, Size (g₀ V) (D.c i) (D.b i)) (hk : 0 ≤ κ)
    (price : Ideal Poly5 → Prop)
    (ho : ∀ γ ∈ Δ, ∃ W, Meets l g₀ w W ∧ price W ∧ W ≤ mark M F γ)
    (hc : ∀ W, W.IsPrime → Bound W S.card → price W →
      ∀ E : Finset K, E ⊆ Δ → (∀ γ ∈ E, W ≤ mark M F γ) →
        (E.card : ℚ) ≤ κ * mass D.shape W S) :
    (w : ℚ) * Δ.card ≤ κ * (volume D.c D.b : ℚ) := by
  let H := fun W => Meets l g₀ w W ∧ price W
  have hh (γ) (hγ : γ ∈ Δ) : ∃ W, H W ∧ W ≤ mark M F γ := by
    obtain ⟨W,h1,h2,h3⟩ := ho γ hγ
    exact ⟨W,⟨h1,h2⟩,h3⟩
  have hb : Bound (seq l) (S.card+1) := by simpa only [card_insert_of_notMem hi] using h.1
  apply fiber_charge Δ H (fun W γ => W ≤ mark M F γ) w
    (fun W => κ * ((tally (Ideal.ofList l) W g₀ : ℚ) * mass D.shape W S)) _ hh
  · rintro W ⟨⟨ht,h1⟩,h2⟩ E he hs
    have h3 := hc _ ht.prime (ht.bound hb) h2 E he hs
    rw [mul_left_comm]
    exact mul_le_mul (le_refl (w : ℚ)) h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) ((Nat.cast_nonneg _).trans h3))
  · intro T ht
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (Routed.sum (D:=D) hi h (fun V => D.fits _ (hf V)) T
      (fun W hw => (ht W hw).1.1)) hk

lemma allot.pair (hf : Size f (D.c 0) (D.b 0)) (hr : Size r (D.c 1) (D.b 1)) :
    allot D [f,r] 2 {3,4} := by
  obtain ⟨h1,e1⟩ := strict_step D.shape ⊥ {1,2,3,4} 0 (by decide) ambient f (D.fits _ hf)
  rw [show ({0,1,2,3,4} : Finset (Fin 5)) = univ by decide,D.full] at e1
  obtain ⟨h2,e2⟩ := strict_step D.shape _ {2,3,4} 1 (by decide) h1 r (D.fits _ hr)
  exact ⟨h2,e2.trans e1⟩

lemma allot.trio (h : Scheme D f r s) : allot D [f,r,s] 3 {4} := h.total
end Rect

end
end Koala7054

end RectRouted7054

section RectFlatTotal7054

set_option maxHeartbeats 580000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count)
variable {d : ℕ}


variable {b N : ℕ} {l : List Poly5} {g₀ : Ideal Poly5 → Poly5}

abbrev area (D : Bounds) := (volume D.c D.b : ℚ)
abbrev weight (b N : ℕ) := (N:ℚ) * (2 * b)
def bill (k d b N : ℕ) (D : Bounds) := ((Cstat k : ℚ) * d) * area D / weight b N
def fitsFlat (d b N : ℕ) (D : Bounds) : Prop :=
  d * area D + weight b N < ((d+3).choose 3 : ℚ) * weight b N

def attached (D : Bounds) (l : List Poly5) (g₀ : Ideal Poly5 → Poly5)
    (b N : ℕ) (W : Ideal Poly5) : Prop :=
  Routed l g₀ W ∧ (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 ∧
  weight b N * affineDegree (flatIdeal W) ≤
    (tally (Ideal.ofList l) W g₀ : ℚ) * mass D.shape W {3,4}

theorem flat_total (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4248)
    (hd : 0 < d) (hdp : d < p7000) (hb : 0 < b) (hN : 0 < N)
    (h : allot D l 2 {3,4}) (hf : ∀ V, Size (g₀ V) (D.c 2) (D.b 2))
    (ha : fitsFlat d b N D)
    (hsub : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, attached D l g₀ b N W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ bill (b7000 + M.overhead.toNat) d b N D := by
  have hw : 0 < weight b N := by unfold weight; positivity
  rw [bill,le_div_iff₀ hw,mul_comm]
  have ht (T : Finset (Ideal Poly5)) (hh : ∀ W ∈ T, attached D l g₀ b N W) :
      ∑ W ∈ T, weight b N * affineDegree (flatIdeal W) ≤ area D :=
    (sum_le_sum (fun W hW => (hh W hW).2.2)).trans (Routed.sum (D:=D) (by decide : (2:Fin 5) ∉ ({3,4}:Finset (Fin 5)))
      h (fun V => D.fits _ (hf V)) T (fun W hW => (hh W hW).1))
  let r : ℚ := Cstat (b7000 + M.overhead.toNat)
  apply fiber_charge Δ (attached D l g₀ b N) (fun W γ => W ≤ mark M F γ) _
    (fun W => (r*d) * (weight b N * affineDegree (flatIdeal W))) _ ho
  · intro W hW E he hh
    have hv := ht {W} (fun W' hW' => (mem_singleton.mp hW').symm ▸ hW)
    rw [sum_singleton] at hv
    have hl : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ) := by
      apply lt_of_mul_lt_mul_right _ hw.le
      calc
        _ = d * (weight b N * affineDegree (flatIdeal W)) + weight b N := by ring
        _ ≤ d * area D + weight b N := add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _
        _ < _ := ha
    have hu := count_flat hlo hhi hW.1.prime hW.2.1 (he.trans hsub) hh hd hdp hl
    refine (mul_le_mul_of_nonneg_left hu hw.le).trans_eq ?_
    dsimp [r]
    ring
  · intro T hh
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (ht T hh) (by unfold r;positivity)

end Ladder
end Rect

end
end Koala7054

end RectFlatTotal7054

section RectFlatSum7054

set_option maxHeartbeats 550000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count)
variable {d : ℕ}


variable {b n z v dz dv : ℕ} {D₁ D₂ : Bounds} {l : List Poly5} {g₀ : Ideal Poly5 → Poly5}

structure Allowance (l : List Poly5) (g₀ : Ideal Poly5 → Poly5) (b n d : ℕ)
    (D : Bounds) : Prop where
  size : ∀ V, Size (g₀ V) (D.c 2) (D.b 2)
  cost : allot D l 2 {3,4}
  fit : fitsFlat d b n D
  positive : 0 < d ∧ d < p7000 ∧ 0 < n ∧ n ≤ p7000

def allocated (l : List Poly5) (g₀ : Ideal Poly5 → Poly5) (z v : ℕ) (W : Ideal Poly5) : Prop :=
  Routed l g₀ W ∧ d5 W = 2 ∧ (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 ∧
    let k := tally (Ideal.ofList l) W g₀
    1 ≤ k ∧ (movingAt (liftIdeal W) 4 → z ≤ k) ∧ (movingAt (liftIdeal W) 3 → v ≤ k)

theorem collect_flat (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4248)
    (hb : 0 < b) (hz : Allowance l g₀ b z dz D₁) (hv : Allowance l g₀ b v dv D₂)
    (hZ : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₁.c i = (ray3,b) ∧ D₁.b i = 0)
    (hV : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₂.c i = J0Class4 ∧ D₂.b i = b)
    (hsub : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, allocated l g₀ z v W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ bill (b7000 + M.overhead.toNat) dz b z D₁ +
      bill (b7000 + M.overhead.toNat) dv b v D₂ := by
  let H := fun γ => ∃ W, attached D₁ l g₀ b z W ∧ W ≤ mark M F γ
  have he (γ) (hγ : γ ∈ Δ) (hne : ¬H γ) :
      ∃ W, attached D₂ l g₀ b v W ∧ W ≤ mark M F γ := by
    obtain ⟨W,⟨hr,hd,hs,hk,h1,h2⟩,hm⟩ := ho γ hγ
    have hw : Bound W 2 := hr.bound (by simpa using hz.cost.1)
    have hh := flat_charge hr.prime hw hd hs hZ hV hk hz.positive.2.2.2 hv.positive.2.2.2 h1 h2
    rcases hh with hz'|hv'
    · exact (hne ⟨W,⟨hr,hs,by rw [weight,mul_assoc];exact hz'⟩,hm⟩).elim
    exact ⟨W,⟨hr,hs,by rw [weight,mul_assoc];exact hv'⟩,hm⟩
  obtain ⟨a₁,a₂,a₃,_⟩ := hz.positive
  obtain ⟨c₁,c₂,c₃,_⟩ := hv.positive
  have h₁ := flat_total hlo hhi a₁ a₂ hb a₃ hz.cost hz.size hz.fit
    ((filter_subset H Δ).trans hsub) (fun _ h => (mem_filter.mp h).2)
  have h₂ := flat_total hlo hhi c₁ c₂ hb c₃ hv.cost hv.size hv.fit
    ((filter_subset (fun γ => ¬H γ) Δ).trans hsub)
    (fun γ h => he γ (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [←card_filter_add_card_filter_not H,Nat.cast_add]
  exact add_le_add h₁ h₂

end Ladder
end Rect

end
end Koala7054

end RectFlatSum7054

section RectFrozen7054

set_option maxHeartbeats 430000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Polynomial (hasseDeriv)
variable {c : Class4} {b : ℕ}

lemma frozen_coeff (hp : W.IsPrime) (he : ¬movingAt (liftIdeal W) 4)
    (hf : f ∈ W) (hl : f.natDegree < p7000) (i : ℕ) :
    Polynomial.C (f.coeff i) ∈ W := by
  by_cases h : i ≤ f.natDegree
  · let v := fun a : Fin (f.natDegree+1) => rename Fin.castSucc (f.coeff a.val)
    have ha : ∑ a : Fin (f.natDegree+1), MvPolynomial.X 4 ^ a.val * v a ∈ liftIdeal W := by
      have hh := (mem_pack (I:=W)).mpr hf
      rw [f.as_sum_range_C_mul_X_pow,map_sum] at hh
      dsimp only [v]
      rw [Fin.sum_univ_eq_sum_range (fun a => MvPolynomial.X 4 ^ a * rename Fin.castSucc (f.coeff a))]
      have ht : ∑ a ∈ range (f.natDegree + 1), (MvPolynomial.X 4 ^ a * rename Fin.castSucc (f.coeff a)) =
          ∑ a ∈ range (f.natDegree + 1), pack BaseField (Polynomial.C (f.coeff a) * Polynomial.X ^ a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul,pack_C,map_pow,pack_X,mul_comm]
      rw [ht]
      exact hh
    have hw : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
    rw [←mem_pack,pack_C]
    exact freeze hw he hl v (fun _ => pd_last _) ha ⟨i,Nat.lt_succ_of_le h⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h),map_zero]
    exact Ideal.zero_mem _

lemma frozen_size (hf : Size f c b) (i : ℕ) : Size (Polynomial.C (f.coeff i)) c 0 := by
  refine ⟨by simp,fun j => ?_⟩
  rw [Polynomial.coeff_C]
  split
  · exact hf.cap i
  · intro m hm
    simp at hm

end Ladder
end Rect

end
end Koala7054

end RectFrozen7054

section RectMobile7054

set_option maxHeartbeats 430000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Polynomial (hasseDeriv)
variable {c : Class4} {b : ℕ}

lemma moving_strict (he : movingAt (liftIdeal W) 4) : (ordinary W).map Polynomial.C < W := by
  refine lt_of_le_not_ge (Ideal.map_comap_le) ?_
  obtain ⟨x,hx,hd⟩ := he
  obtain ⟨f,rfl⟩ := (pack BaseField).surjective x
  rw [pack_v] at hd
  intro h
  apply hd
  rw [liftIdeal,mem_pack]
  have hl : (ordinary W).map Polynomial.C ≤ W := Ideal.map_comap_le
  apply hl
  rw [Ideal.mem_map_C_iff]
  intro i
  have hf := Ideal.mem_map_C_iff.mp (h (mem_pack.mp hx)) (i+1)
  rw [Polynomial.coeff_derivative]
  exact (ordinary W).mul_mem_right _ hf

lemma live_first (he : movingAt (liftIdeal V) 4)
    (hm : (pair f r).IsMinimalPrime V) : Live f V ∨ Live r V := by
  by_contra! h
  have hs : (ordinary V).IsPrime := hm.isPrime.comap _
  have he' := moving_strict he
  have h₁ (a : Poly5) (ha : ¬Live a V) : a ∈ (ordinary V).map Polynomial.C := by
    rw [Ideal.mem_map_C_iff]
    exact fun i => Classical.byContradiction fun hn => ha ⟨i,hn⟩
  have hl : pair f r ≤ (ordinary V).map Polynomial.C :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (h₁ f h.1))
      ((Ideal.span_singleton_le_iff_mem _).mpr (h₁ r h.2))
  exact he'.not_ge (hm.2 ⟨cylinder_prime hs,hl⟩ he'.le)

lemma ordinary_dim (hp : W.IsPrime) (he : movingAt (liftIdeal W) 4) :
    d5 W ≤ d4 (ordinary W) := by
  have hs : (ordinary W).IsPrime := hp.comap _
  have hv := strict_dim (cylinder_prime hs) hp (moving_strict he)
  rw [dim_cylinder hs] at hv
  omega

end Ladder
end Rect

end
end Koala7054

end RectMobile7054

section RectFourColumns7054

set_option maxHeartbeats 510000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

lemma ordinary_exact (hp : W.IsPrime) (hd : d5 W = 2) (he : movingAt (liftIdeal W) 4) :
    d4 (ordinary W) = 2 := by
  rw [←hd]
  refine le_antisymm ?_ (ordinary_dim hp he)
  rw [ordinary.eq]
  exact natDegree_affineHilbertPolynomial_le_of_injective
    (Ideal.quotientMapₐ (liftIdeal W) (rename Fin.castSucc) le_rfl) Ideal.quotientMap_injective

lemma emb_front : (rename Fin.castSucc).comp emb34 = rename front3 := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,emb_rename,rename_X]
  fin_cases i <;> rfl

lemma flat_eq (W : Ideal Poly5) :
    (ordinary W).comap emb34.toRingHom = flatIdeal W := by
  rw [ordinary.eq]
  ext f
  change ((rename Fin.castSucc).comp emb34) f ∈ liftIdeal W ↔ _
  rw [emb_front]
  rfl

lemma four_columns (hp : S.IsPrime) (hd : d4 S = 2)
    (hr : (affineHilbertPolynomial R).natDegree = 1) (he : S.comap emb34.toRingHom = R)
    (m : ℕ) (f : Fin m → Tri)
    (ha : ∑ i : Fin m, MvPolynomial.X (3:Fin 4) ^ (i:ℕ) * emb34 (f i) ∈ S) :
    ∀ i, f i ∈ R := by
  let e := Ideal.quotientMapₐ S emb34 he.ge
  have hi : Function.Injective e := Ideal.quotientMap_injective' (H:=he.ge) he.le
  have hP : R.IsPrime := by rw [←he];exact hp.comap _
  have hh := trdeg hp
  have ht := trdeg hP
  unfold d4 at hd
  rw [hr,Nat.cast_one] at ht
  rw [hd,Nat.cast_ofNat] at hh
  let p : Fin 5 → Fin 4 := ![0,1,2,3,3]
  have hy (i : Fin 3) : (gen S ∘ p) (front3 i) ∈ Set.range e := by
    refine ⟨gen R i,?_⟩
    change Ideal.Quotient.mk S (emb34 (MvPolynomial.X i)) = _
    rw [emb_rename,rename_X]
    fin_cases i <;> rfl
  have hg : Algebra.adjoin BaseField (Set.range (gen S ∘ p)) = ⊤ := by
    rw [Set.range_comp,Set.range_eq_univ.mpr (show Function.Surjective p by decide),
      Set.image_univ,generate]
  obtain ⟨j,hj,h⟩ := lifts e hi ht hh (gen S ∘ p) hg hy
  have hx : (gen S ∘ p) j = gen S 3 := by rcases hj with rfl|rfl <;> rfl
  rw [hx] at h
  have ha' := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [map_sum] at ha'
  simp only [map_mul,map_pow] at ha'
  exact fun i => Ideal.Quotient.eq_zero_iff_mem.mp (h m (fun k => Ideal.Quotient.mk R (f k)) ha' i)

end Ladder
end Rect

end
end Koala7054

end RectFourColumns7054

section RectMobileColumns7054

set_option maxHeartbeats 430000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

lemma mobile_columns (hp : W.IsPrime) (hd : d5 W = 2) (he : movingAt (liftIdeal W) 4)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1) :
    Extraneous W 3 := by
  intro m f hf
  apply four_columns (hp.comap (Polynomial.C : Poly4 →+* Poly5)) (ordinary_exact hp hd he)
    hs (flat_eq W) m f
  change _ ∈ ordinary W
  rw [ordinary.eq]
  change rename Fin.castSucc (∑ i : Fin m, MvPolynomial.X (3:Fin 4) ^ (i:ℕ) * emb34 (f i)) ∈ liftIdeal W
  rw [map_sum]
  have h1 (a : Tri) : rename Fin.castSucc (emb34 a) = rename front3 a :=
    DFunLike.congr_fun emb_front a
  simp only [map_mul,map_pow,rename_X,h1]
  exact hf

end Ladder
end Rect

end
end Koala7054

end RectMobileColumns7054

section RectRoot7054

set_option maxHeartbeats 430000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Polynomial (hasseDeriv)
variable {c : Class4} {b : ℕ}

local instance ringRoot7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


structure MainBranch (l : List Poly5) (w : ℕ) (V : Ideal Poly5) : Prop where
  seen : seenAt l V
  low : (Ideal.ofList l).IsMinimalPrime V
  weight : (w : ℕ∞) ≤ localLength (Ideal.ofList l) V low.isPrime

lemma MainBranch.bound (h : MainBranch l w V) (hh : Bound (seq l) n) : Bound V n := by
  obtain ⟨z,x,hc,hx⟩ := h.seen
  exact Bound.mono (seq_min hc h.low hx).le hh

lemma min_cut (hp : V.IsPrime) (hq : W.IsPrime) (hv : V ≤ W)
    (hd : d5 V = d5 W + 1) (ho : s ∉ V) (hs : s ∈ W) :
    (V ⊔ Ideal.span {s}).IsMinimalPrime W := by
  refine ⟨⟨hq,sup_le hv ((Ideal.span_singleton_le_iff_mem _).mpr hs)⟩,?_⟩
  intro U hu hle
  by_contra hh
  have h1 : V < U := lt_of_le_not_ge (le_sup_left.trans hu.2)
    (fun e => ho (e (hu.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))))
  have h2 := strict_dim hp hu.1 h1
  have h3 := strict_dim hu.1 hq (lt_of_le_not_ge hle hh)
  omega

def cutsAll (V : Ideal Poly5) (P : Ideal Poly5 → Prop) (c : Class4) (b : ℕ) :=
  ∃ s, Size s c b ∧ s ∉ V ∧ ∀ W, P W → (V ⊔ Ideal.span {s}).IsMinimalPrime W

lemma cutsAll.sum {P : Ideal Poly5 → Prop} (hp : V.IsPrime) (hi : i ∉ S)
    (hb : Bound V (S.card+1)) (hc : cutsAll V P (D.c i) (D.b i))
    (T : Finset (Ideal Poly5)) (ht : ∀ W ∈ T, P W) :
    ∑ W ∈ T, mass D.shape W S ≤ mass D.shape V (insert i S) := by
  obtain ⟨s,hs,hse,hall⟩ := hc
  have he := divisor D.shape V S i hp hi hb s (D.fits i hs) hse T id (fun _ => 1)
    (Set.injOn_id _) (fun W hW => ⟨hall _ (ht W hW),by simpa using one_le_localLength (hall _ (ht W hW))⟩)
  simpa only [id_eq,Nat.cast_one,one_mul] using he

end Ladder
end Rect

end
end Koala7054

end RectRoot7054

section RectSweep7054

set_option maxHeartbeats 540000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Polynomial (hasseDeriv)
variable {c : Class4} {b : ℕ}

local instance ringSweep7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


def assigned (D : Bounds) (l : List Poly5) (w : ℕ) (i : Fin 5)
    (H : Ideal Poly5 → Ideal Poly5 → Prop) (W : Ideal Poly5) :=
  ∃ V, MainBranch l w V ∧ cutsAll V (H V) (D.c i) (D.b i) ∧ H V W

lemma sweep (hi : i ∉ S) (h : allot D l i S) (T : Finset (Ideal Poly5))
    (ht : ∀ W ∈ T, assigned D l w i H W) :
    (w:ℚ) * ∑ W ∈ T, mass D.shape W S ≤ area D := by
  classical
  unfold assigned at ht
  choose! v hv using ht
  have he (V) (hV : V ∈ T.image v) :
      MainBranch l w V ∧ cutsAll V (H V) (D.c i) (D.b i) := by
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hV
    exact ⟨(hv W hW).1, (hv W hW).2.1⟩
  have hb : Bound (seq l) (S.card+1) := by simpa only [card_insert_of_notMem hi] using h.1
  rw [← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem v),mul_sum]
  refine le_trans ?_ (charge_seq (D:=D) (I:=insert i S) h (T.image v) (fun _ => w) ?_)
  · refine sum_le_sum fun V hV => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨h₁,h₂⟩ := he V hV
    apply cutsAll.sum h₁.low.isPrime hi (h₁.bound hb) h₂
    intro W hW
    obtain ⟨hh,rfl⟩ := mem_filter.mp hW
    exact (hv W hh).2.2
  · intro V hV
    have hm := (he V hV).1
    exact ⟨hm.seen,hm.low,hm.weight⟩

end Ladder
end Rect

end
end Koala7054

end RectSweep7054

section RectMulti7054

set_option maxHeartbeats 430000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

open Koala7000.StaticDiff (curve_proper_cut_count)
variable {d : ℕ}


variable {b N : ℕ} {l : List Poly5} {H : Ideal Poly5 → Ideal Poly5 → Prop}


def swept (D : Bounds) (l : List Poly5) (H : Ideal Poly5 → Ideal Poly5 → Prop)
    (b N : ℕ) (W : Ideal Poly5) : Prop :=
  W.IsPrime ∧ (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 ∧
    2 * (b:ℚ) * affineDegree (flatIdeal W) ≤ mass D.shape W {3,4} ∧ assigned D l N 2 H W

theorem sweep_flat (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4248)
    (hd : 0 < d) (hdp : d < p7000) (hb : 0 < b) (hN : 0 < N)
    (h : allot D l 2 {3,4})
    (ha : fitsFlat d b N D)
    (hsub : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, swept D l H b N W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ bill (b7000 + M.overhead.toNat) d b N D := by
  have hw : 0 < weight b N := by unfold weight; positivity
  rw [bill,le_div_iff₀ hw,mul_comm]
  have ht (T : Finset (Ideal Poly5)) (hh : ∀ W ∈ T, swept D l H b N W) :
      ∑ W ∈ T, weight b N * affineDegree (flatIdeal W) ≤ area D :=
    by
      refine le_trans ?_ (sweep (D:=D) (by decide : (2:Fin 5) ∉ ({3,4}:Finset (Fin 5)))
        h T (fun W hW => (hh W hW).2.2.2))
      rw [mul_sum]
      refine sum_le_sum fun W hW => ?_
      rw [weight,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh W hW).2.2.1 (Nat.cast_nonneg _)
  let r : ℚ := Cstat (b7000 + M.overhead.toNat)
  apply fiber_charge Δ (swept D l H b N) (fun W γ => W ≤ mark M F γ) _
    (fun W => (r*d) * (weight b N * affineDegree (flatIdeal W))) _ ho
  · intro W hW E he hh
    have hv := ht {W} (fun W' hW' => (mem_singleton.mp hW').symm ▸ hW)
    rw [sum_singleton] at hv
    have hl : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ) := by
      apply lt_of_mul_lt_mul_right _ hw.le
      calc
        _ = d * (weight b N * affineDegree (flatIdeal W)) + weight b N := by ring
        _ ≤ d * area D + weight b N := add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _
        _ < _ := ha
    have hu := count_flat hlo hhi hW.1 hW.2.1 (he.trans hsub) hh hd hdp hl
    refine (mul_le_mul_of_nonneg_left hu hw.le).trans_eq ?_
    dsimp [r]
    ring
  · intro T hh
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (ht T hh) (by unfold r;positivity)

end Ladder
end Rect

end
end Koala7054

end RectMulti7054
