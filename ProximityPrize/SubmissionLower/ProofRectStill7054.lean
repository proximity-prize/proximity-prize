import ProximityPrize.SubmissionLower.ProofRectRouted7054

set_option autoImplicit false
set_option Elab.async false

section RectStill7054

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

local instance ringStill7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


lemma of_two : Ideal.ofList [f,r] = pair f r := by
  rw [pair,←Ideal.span_union,Ideal.ofList]
  congr 1
  ext
  simp [or_comm]

def below (V W : Ideal Poly5) : Prop := W.IsPrime ∧ d5 W = 2 ∧ V ≤ W
def still (V W : Ideal Poly5) : Prop := below V W ∧ ¬movingAt (liftIdeal W) 4

lemma frozen_all (hp : V.IsPrime) (hd : d5 V = 3) (hc : Size f c b)
    (hl : b < p7000) (hf : f ∈ V) (he : Live f V) : cutsAll V (still V) c 0 := by
  obtain ⟨i,hi⟩ := he
  refine ⟨Polynomial.C (f.coeff i),frozen_size hc i,hi,?_⟩
  rintro W ⟨⟨hw,dw,hv⟩,hme⟩
  exact min_cut hp hw hv (by rw [hd,dw]) hi (frozen_coeff hw hme (hv hf) (hc.deg.trans_lt hl) i)

lemma still_all (hh : MainBranch [f,r] w V) (hd : d5 V = 3)
    (he : movingAt (liftIdeal V) 4)
    (hf : Size f c b) (hr : Size r c b) (hl : b < p7000) :
    cutsAll V (still V) c 0 := by
  have hm := hh.low
  rw [of_two] at hm
  rcases live_first he hm with h|h
  · exact frozen_all hm.isPrime hd hf hl (hm.le (Ideal.mem_sup_left (Ideal.subset_span rfl))) h
  · exact frozen_all hm.isPrime hd hr hl (hm.le (Ideal.mem_sup_right (Ideal.subset_span rfl))) h

end Ladder
end Rect

end
end Koala7054

end RectStill7054

section RectDivide7054

set_option maxHeartbeats 560000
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

local instance ringDivide7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


variable {D₁ D₂ : Bounds} {N A₀ : ℕ}


lemma assigned.bound (ha : assigned D l w 2 H W) (hc : allot D l 2 {3,4}) : Bound W 2 := by
  obtain ⟨V,hm,⟨s,_,he,h⟩,hv⟩ := ha
  exact after_prime hm.low.isPrime (hm.bound (by simpa using hc.1)) he (h W hv).le

def parent (D : Bounds) (f r : Poly5) (w : ℕ)
    (H : Ideal Poly5 → Ideal Poly5 → Prop) (W : Ideal Poly5) :=
  (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 ∧
  ∃ V, MainBranch [f,r] w V ∧ d5 V = 3 ∧ movingAt (liftIdeal V) 4 ∧
    cutsAll V (H V) (D.c 2) (D.b 2) ∧ H V W ∧ below V W

lemma parent.split (hh : parent D₁ f r w H W) (ha : allot D₁ [f,r] 2 {3,4})
    (hf : Size f (D₂.c 2) A₀) (hr : Size r (D₂.c 2) A₀)
    (hl : A₀ < p7000) (he : D₂.b 2 = 0)
    (hZ : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₁.c i = (ray3,b) ∧ D₁.b i = 0)
    (hV : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₂.c i = J0Class4 ∧ D₂.b i = b) :
    swept D₁ [f,r] H b w W ∨ swept D₂ [f,r] still b w W := by
  obtain ⟨hs,V,hv,h₀,hm,hc,hh,hb⟩ := hh
  have hp := hb.1
  have hd := hb.2.1
  have hA : assigned D₁ [f,r] w 2 H W := ⟨V,hv,hc,hh⟩
  have hw := hA.bound ha
  by_cases hx : Extraneous W 3
  · left
    refine ⟨hp,hs,surface_degree hw ?_ hs hx,hA⟩
    intro i hi
    rw [columnZ]
    change slab (scaleClass4 2 (D₁.c i)) (2 * D₁.b i) = _
    rw [(hZ i hi).1,(hZ i hi).2,mul_zero]
  have hy : ¬ movingAt (liftIdeal W) 4 := fun h => hx (mobile_columns hp hd h hs)
  have hz := still_all hv h₀ hm hf hr hl
  rw [← he] at hz
  obtain ⟨j,hj,ht⟩ := free_slot hp hd hs
  rcases hj with rfl|rfl
  · exact (hx ht).elim
  right
  refine ⟨hp,hs,surface_degree hw ?_ hs ht,V,hv,hz,hb,hy⟩
  intro i hi
  rw [columnV]
  change slab (scaleClass4 2 (D₂.c i)) (2 * D₂.b i) = _
  rw [(hV i hi).1,(hV i hi).2]

end Ladder
end Rect

end
end Koala7054

end RectDivide7054

section RectChildren7054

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

local instance ringChildren7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


variable {D₁ D₂ : Bounds} {N A₀ : ℕ}


variable {dz dv : ℕ}
theorem children (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4248)
    (hb : 0 < b) (hw : 0 < w)
    (ha : allot D₁ [f,r] 2 {3,4}) (ht : allot D₂ [f,r] 2 {3,4})
    (hz : 0 < dz ∧ dz < p7000 ∧ fitsFlat dz b w D₁)
    (hv : 0 < dv ∧ dv < p7000 ∧ fitsFlat dv b w D₂)
    (hf : Size f (D₂.c 2) A₀) (hr : Size r (D₂.c 2) A₀)
    (hl : A₀ < p7000) (he : D₂.b 2 = 0)
    (hZ : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₁.c i = (ray3,b) ∧ D₁.b i = 0)
    (hV : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₂.c i = J0Class4 ∧ D₂.b i = b)
    (hsub : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, parent D₁ f r w H W ∧ W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ bill (b7000 + M.overhead.toNat) dz b w D₁ +
      bill (b7000 + M.overhead.toNat) dv b w D₂ := by
  let P := fun γ => ∃ W, swept D₁ [f,r] H b w W ∧ W ≤ mark M F γ
  have hh (γ) (hγ : γ ∈ Δ) (hne : ¬P γ) :
      ∃ W, swept D₂ [f,r] still b w W ∧ W ≤ mark M F γ := by
    obtain ⟨W,hm,hp⟩ := ho γ hγ
    exact ⟨W,(hm.split ha hf hr hl he hZ hV).resolve_left (fun h => hne ⟨W,h,hp⟩),hp⟩
  have h₁ := sweep_flat (H:=H) (F:=F) hlo hhi hz.1 hz.2.1 hb hw ha hz.2.2
    ((filter_subset P Δ).trans hsub) (fun _ h => (mem_filter.mp h).2)
  have h₂ := sweep_flat hlo hhi hv.1 hv.2.1 hb hw ht hv.2.2
    ((filter_subset (fun γ => ¬P γ) Δ).trans hsub)
    (fun γ h => hh γ (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [←card_filter_add_card_filter_not P,Nat.cast_add]
  exact add_le_add h₁ h₂

end Ladder
end Rect

end
end Koala7054

end RectChildren7054

section RectPillar7054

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

local instance ringPillar7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


variable {D₁ D₂ : Bounds} {N A₀ : ℕ}


def pillar (W : Ideal Poly5) := (ordinary W).map Polynomial.C = W
lemma pillar_of_frozen (hp : (Ideal.ofList l).IsMinimalPrime W)
    (hd : ∀ a ∈ l, a.natDegree < p7000) (he : ¬movingAt (liftIdeal W) 4) : pillar W := by
  have hs : (ordinary W).IsPrime := hp.isPrime.comap _
  have h : Ideal.ofList l ≤ (ordinary W).map Polynomial.C := by
    rw [Ideal.ofList,Ideal.span_le]
    intro a ha
    have hm : a ∈ l := by simpa using ha
    have hu : a ∈ W := hp.le (by rw [Ideal.ofList];apply Ideal.subset_span;exact ha)
    change a ∈ (ordinary W).map Polynomial.C
    rw [Ideal.mem_map_C_iff]
    exact fun j => frozen_coeff hp.isPrime he hu (hd _ hm) j
  exact le_antisymm Ideal.map_comap_le (hp.2 ⟨cylinder_prime hs,h⟩ Ideal.map_comap_le)

lemma pillar.dim (hh : pillar W) (hp : W.IsPrime) : d5 W = d4 (ordinary W) + 1 := by
  have hs : (ordinary W).IsPrime := hp.comap _
  exact (congrArg d5 hh.symm).trans (dim_cylinder hs)

lemma pillar.face (hh : pillar W) (z : Poly4) : locus z (ordinary W) = W ⊔ Ideal.span {graph z} := by
  rw [locus_eq,show (ordinary W).map Polynomial.C = W from hh]

lemma pillar.away (hh : pillar W) (hp : W.IsPrime) (z : Poly4) : graph z ∉ W := by
  intro hz
  have hx := (hh.face z).trans (sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz))
  have h₁ := hh.dim hp
  have h₂ := congrArg d5 hx
  rw [locus_dim] at h₂
  omega

end Ladder
end Rect

end
end Koala7054

end RectPillar7054

section RectFace7054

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

local instance ringFace7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


variable {D₁ D₂ : Bounds} {N A₀ : ℕ}


lemma empty_gate (hd : 1 ≤ b) : Size (graph 0) c b := by
  rw [graph,map_zero,sub_zero]
  refine ⟨by simpa,fun j => ?_⟩
  rw [Polynomial.coeff_X]
  split
  · simpa using hasCap4_C c 1
  · exact hasCap4_zero _

lemma pillar.bound (hh : pillar W) (hp : W.IsPrime) (hw : Bound W 2)
    (hd : d5 W = 2) (hcov : leClass4 unitClass4 (D.c 0)) (hh₁ : 1 ≤ D.b 3) :
    curveDeg4 (ordinary W) (D.c 4) ≤ mass D.shape W {3,4} := by
  have hs : (ordinary W).IsPrime := hp.comap _
  have h0 : DimLE4 (ordinary W) 1 := by
    rw [dimLE4_iff_hilbert_le hs.ne_top,natDegree_affineHilbertPolynomial_ext5_eq]
    change d4 (ordinary W) ≤ 1
    have := hh.dim hp
    omega
  have ha := hh.away hp 0
  have hb := after_prime hp (d:=1) hw ha (hh.face 0).ge
  have hu := mass_curve D hcov 0 h0 hb
  have hm : (W ⊔ Ideal.span {graph 0}).IsMinimalPrime (locus 0 (ordinary W)) := by
    rw [←hh.face]
    exact ⟨⟨locus_prime hs 0,le_rfl⟩,fun _ h _ => h.2⟩
  have hv := divisor D.shape W {4} 3 hp (by decide) hw (graph 0) (D.fits _ (empty_gate hh₁))
    ha {locus 0 (ordinary W)} id (fun _ => 1) (Set.injOn_id _) (by
      intro V hV
      obtain rfl := mem_singleton.mp hV
      exact ⟨hm,by simpa using one_le_localLength hm⟩)
  exact hu.trans (by simpa using hv)

end Ladder
end Rect

end
end Koala7054

end RectFace7054

section RectStand7054

set_option maxHeartbeats 575000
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

local instance ringStand7054 : CommRing Poly5 := inferInstance
variable {l : List Poly5} {w n : ℕ} {I : Ideal Poly5} {S : Finset (Fin 5)} {i : Fin 5}
  {H : Ideal Poly5 → Ideal Poly5 → Prop}


variable {D₁ D₂ : Bounds} {N A₀ : ℕ}


lemma pillar.count (hh : pillar W) (hw : Bound W 2) (hd : d5 W = 2)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hp : W.IsPrime)
    (hcov : leClass4 unitClass4 (D.c 0)) (hh₁ : 1 ≤ D.b 3)
    (he : Eligible D M κ (locus parameter (ordinary W)))
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * mass D.shape W {3,4} := by
  obtain ⟨C,L,he,iso,cap,hκ⟩ := he
  have he' : ordinary W = C := by
    simpa only [locus_comap] using congrArg (fun I : Ideal Poly5 => I.comap Polynomial.C) he
  subst C
  have hm' (γ) (hγ : γ ∈ Δ) : holds M F (ordinary W) γ := by
    apply holds_of_contained
    rw [hh.face]
    exact sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _))
  have ha := iso.bound rule hm F hs hm'
  have cm : DimLE4 (ordinary W) 1 := by
    rw [dimLE4_iff_hilbert_le iso.isPrime.ne_top,natDegree_affineHilbertPolynomial_ext5_eq]
    change d4 (ordinary W) ≤ 1
    have := hh.dim hp
    omega
  have hc : deg4Cap (ordinary W) L ≤ curveDeg4 (ordinary W) (D.c 4) := by
    rw [deg4Cap_eq_curveDeg4 cm iso.chamber]
    exact curveDeg4_mono cm iso.chamber (D.valid _) cap
  exact ha.trans ((mul_le_mul_of_nonneg_left (hc.trans (hh.bound hp hw hd hcov hh₁))
    (cost_nn M L)).trans (mul_le_mul_of_nonneg_right hκ (mass_nonneg _ _ _ (by simpa using hw))))

end Ladder
end Rect

end
end Koala7054

end RectStand7054
