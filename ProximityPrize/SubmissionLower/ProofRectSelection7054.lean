import ProximityPrize.SubmissionLower.ProofRectBright7054

set_option autoImplicit false
set_option Elab.async false

section RectSelection7054

set_option maxHeartbeats 2700000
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

open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace)

abbrev System := Submodule BaseField Poly5

def baseOf (U : System) (P : Ideal Poly5) : Prop := ∀ a ∈ U, a ∈ P

variable {U : System} {P I : Ideal Poly5}

lemma baseOf.up (h : baseOf U I) (he : I ≤ P) : baseOf U P :=
  fun a ha => he (h a ha)

lemma choose_at (U : System) (T : Finset (Ideal Poly5)) :
    ∃ a ∈ U, ∀ V ∈ T, a ∈ V → baseOf U V := by
  have hInf : Infinite BaseField := Infinite.of_injective _
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
  let W : Ideal Poly5 → Submodule BaseField U := fun V =>
    (V.restrictScalars BaseField).comap U.subtype
  let T' := T.filter (fun V => ¬ baseOf U V)
  have hn : ∀ V ∈ T', W V ≠ ⊤ := by
    intro V hV he
    apply (mem_filter.mp hV).2
    intro b hb
    change (⟨b,hb⟩ : U) ∈ W V
    rw [he]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := exists_not_mem_finset_proper_subspace T' W hn
  refine ⟨a,a.property,fun V hv he => ?_⟩
  by_contra h
  exact ha V (mem_filter.mpr ⟨hv,h⟩) he

def avoids (U : System) (I : Ideal Poly5) (a : Poly5) :=
  ∀ V, I.IsMinimalPrime V → a ∈ V → baseOf U V

theorem choose_after (U : System) (I : Ideal Poly5) : ∃ a ∈ U, avoids U I a := by
  obtain ⟨a,ha,he⟩ := choose_at U I.minimalPrimesFinset
  exact ⟨a,ha,fun _ h => he _ (Ideal.mem_minimalPrimesFinset.mpr h)⟩

def dropBound (U : System) (I : Ideal Poly5) (n : ℕ) :=
  ∀ V : Ideal Poly5, V.IsPrime → I ≤ V → ¬ baseOf U V → d5 V ≤ n

lemma drop_step {n : ℕ} (h : dropBound U I (n+1)) (ha : avoids U I a) :
    dropBound U (I ⊔ Ideal.span {a}) n := by
  intro V hv hle hb
  have := hv
  obtain ⟨J,hj,hjv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hh : ¬ baseOf U J := fun h' => hb (h'.up hjv)
  have hd := h J hj.isPrime hj.le hh
  have hne : a ∉ J := fun hm => hh (ha _ hj hm)
  have ht := strict_dim hj.isPrime hv (lt_of_le_not_ge hjv (fun h => hne
    (h (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))))
  omega

theorem ambient_dim : d5 ⊥ = 5 := by
  simp [d5,MvPolynomial.natDegree_affineHilbertPolynomial_bot]

theorem first_drop {q : Poly5} (hq : q ≠ 0) (U : System) :
    dropBound U (Ideal.span {q}) 4 := by
  intro V hv hle _
  have hn : (⊥ : Ideal Poly5) < V := lt_of_le_not_ge bot_le (fun h =>
    hq (h (hle (Ideal.mem_span_singleton_self q))))
  have hi := strict_dim (show (⊥ : Ideal Poly5).IsPrime by infer_instance) hv hn
  rw [ambient_dim] at hi
  omega

end Rect

end
end Koala7054

end RectSelection7054

section RectSelect7054

set_option maxHeartbeats 2700000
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

variable {U H : System} {P : Ideal Poly5} {q : Poly5}

def systemIdeal (U : System) : Ideal Poly5 := Ideal.span (U : Set Poly5)

lemma systemIdeal_le : systemIdeal U ≤ P ↔ baseOf U P := by
  rw [systemIdeal,Ideal.span_le]
  exact Iff.rfl

/-- The two incidence conditions needed at a marked point. -/
structure Admissible (U H : System) (P : Ideal Poly5) : Prop where
  small : ∀ V : Ideal Poly5, V.IsPrime → V < P → baseOf U V → d5 V ≤ 3
  both : ∀ V : Ideal Poly5, V.IsPrime → V < P → baseOf U V → baseOf H V → d5 V ≤ 2

lemma Admissible.cut (h : Admissible U H P) (he : avoids H (systemIdeal U) q)
    (hv : V.IsPrime) (hlt : V < P) (hb : baseOf U V) (hq : q ∈ V) : d5 V ≤ 2 := by
  by_cases hmin : (systemIdeal U).IsMinimalPrime V
  · exact h.both _ hv hlt hb (he _ hmin hq)
  have := hv
  obtain ⟨J,hj,hjv⟩ := Ideal.exists_minimalPrimes_le (systemIdeal_le.mpr hb)
  have hne : J ≠ V := by rintro rfl; contradiction
  have hd := h.small J hj.isPrime (lt_of_le_of_lt hjv hlt) (systemIdeal_le.mp hj.le)
  have hh := strict_dim hj.isPrime hv (lt_of_le_of_ne hjv hne)
  omega

theorem select (U H : System) (hh : ¬ baseOf H ⊥) :
    ∃ q ∈ H, ∃ f ∈ U, ∃ r ∈ U, ∀ P, Admissible U H P →
        localBound (triple q f r) P 2 := by
  obtain ⟨q,hq,he⟩ := choose_at H (insert ⊥ (systemIdeal U).minimalPrimesFinset)
  have hn : q ≠ 0 := fun h => hh (he _ (mem_insert_self ..) h)
  have ha : avoids H (systemIdeal U) q :=
    fun J hj => he _ (mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hj))
  obtain ⟨f,hf,h1⟩ := choose_after U (Ideal.span {q})
  obtain ⟨r,hr,h2⟩ := choose_after U (pair q f)
  have h : dropBound U (triple q f r) 2 := drop_step (drop_step (first_drop hn U) h1) h2
  refine ⟨q,hq,f,hf,r,hr,?_⟩
  intro P hp V hv hle hlt
  by_cases hb : baseOf U V
  · exact hp.cut ha hv hlt hb (hle (Ideal.mem_sup_left
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self q))))
  exact h V hv hle hb

end Rect

end
end Koala7054

end RectSelect7054

section RectFour7054

set_option maxHeartbeats 2700000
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

variable {P : Ideal Poly5} {b : Poly5}

def quad (f r s a : Poly5) : Ideal Poly5 := triple f r s ⊔ Ideal.span {a}

lemma of_four : Ideal.ofList [f,r,s,a] = quad f r s a := by
  rw [show [f,r,s,a] = [f,r,s] ++ [a] from rfl,Ideal.ofList_append,of_three,
    Ideal.ofList_singleton,quad]

lemma localBound.four (h : localBound (quad f r s a) P 1)
    (hp : P.IsPrime) (hle : quad f r s a ≤ P) : complete P [f,r,s,a] := by
  obtain ⟨b,hb,h1⟩ := h.step
  refine ⟨[b],rfl,?_⟩
  rw [Ideal.ofList_append,Ideal.ofList_singleton,of_four]
  exact h1.close hp (sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hb))

lemma localBound.five (h : localBound (quad f r s a ⊔ Ideal.span {b}) P 0)
    (hp : P.IsPrime) (hle : quad f r s a ⊔ Ideal.span {b} ≤ P) :
    complete P [f,r,s,a,b] := by
  refine ⟨[],rfl,?_⟩
  rw [List.append_nil,show [f,r,s,a,b] = [f,r,s,a] ++ [b] from rfl,
    Ideal.ofList_append,Ideal.ofList_singleton,of_four]
  exact h.close hp hle

structure Four (D : Bounds) (f r s a : Poly5)  : Prop extends Scheme D f r s where
  ha : Size a (D.c 3) (D.b 3)

theorem Four.total (h : Four D f r s a) :
    Bound (seq [f,r,s,a]) 1 ∧
    mass D.shape (seq [f,r,s,a]) {4} ≤ (volume D.c D.b : ℚ) := by
  obtain ⟨hs,es⟩ := h.toScheme.total
  obtain ⟨ha,ea⟩ := strict_step D.shape _ {4} 3 (by decide) hs a (D.fits _ h.ha)
  exact ⟨ha,ea.trans es⟩

theorem Four.last (h : Four D f r s a) (hb : Size b (D.c 4) (D.b 4)) :
    Bound (seq [f,r,s,a,b]) 0 ∧
    mass D.shape (seq [f,r,s,a,b]) ∅ ≤ (volume D.c D.b : ℚ) := by
  obtain ⟨hs,es⟩ := h.total
  obtain ⟨ha,ea⟩ := strict_step D.shape _ ∅ 4 (by decide) hs b (D.fits _ hb)
  exact ⟨ha,ea.trans es⟩

def seenAt (l : List Poly5) (W : Ideal Poly5) :=
  ∃ z x, complete (point z x) l ∧ W ≤ point z x

theorem charge_seq {l : List Poly5} {I : Finset (Fin 5)} {k : ℚ}
    (h : Bound (seq l) I.card ∧ mass D.shape (seq l) I ≤ k)
    (T : Finset (Ideal Poly5)) (w : Ideal Poly5 → ℕ)
    (hm : ∀ W ∈ T, seenAt l W ∧ ∃ hw : (Ideal.ofList l).IsMinimalPrime W,
      (w W : ℕ∞) ≤ localLength (Ideal.ofList l) W hw.isPrime) :
    (∑ W ∈ T, (w W : ℚ) * mass D.shape W I) ≤ k := by
  refine le_trans (cycleComparison D.shape _ I h.1 T id w (Set.injOn_id _) ?_) h.2
  intro W hw
  obtain ⟨⟨z,x,hc,hx⟩,hmin,hl⟩ := hm W hw
  exact ⟨seq_min hc hmin hx,hl.trans (same_length hc hmin.isPrime hx).ge⟩

end Rect

end
end Koala7054

end RectFour7054

section RectFifth7054

set_option maxHeartbeats 2700000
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

variable {b : Poly5} {x y : Jets5}

theorem length4 (hw : W.IsPrime) (h : Axes (liftIdeal W) x y) (hm : m < p7000)
    (hg : g < p7000) (hf : orderAt W m g f) (hr : orderAt W m g r)
    (hs : orderAt W m g s) (ha : orderAt W m g a) :
    (((m+1)*(g+1) : ℕ) : ℕ∞) ≤ localLength (quad f r s a) W hw := by
  rw [←of_four,Ideal.ofList]
  apply length_span hw h _ hm hg
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> assumption

theorem length5 (hw : W.IsPrime) (h : Axes (liftIdeal W) x y) (hm : m < p7000)
    (hg : g < p7000) (hf : orderAt W m g f) (hr : orderAt W m g r)
    (hs : orderAt W m g s) (ha : orderAt W m g a) (hb : orderAt W m g b) :
    (((m+1)*(g+1) : ℕ) : ℕ∞) ≤ localLength (Ideal.ofList [f,r,s,a,b]) W hw := by
  rw [Ideal.ofList]
  apply length_span hw h _ hm hg
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem Four.points (h : Four D f r s a) (hb : Size b (D.c 4) (D.b 4))
    {n : ℕ} (hd : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ hp : (Ideal.ofList [f,r,s,a,b]).IsMinimalPrime (mark M F γ),
      (n : ℕ∞) ≤ localLength (Ideal.ofList [f,r,s,a,b]) (mark M F γ) hp.isPrime) :
    (n : ℚ) * Δ.card ≤ (volume D.c D.b : ℚ) := by
  have hi : Set.InjOn (mark M F) (Δ : Set K) :=
    (point_inj parameter).comp_injOn ((Koala7000.StaticDiff.jetPoint_injOn M F).mono (show (Δ : Set K) ⊆ Γ from hd))
  let T := Δ.image (mark M F)
  have hs : ∀ V ∈ T, seenAt [f,r,s,a,b] V ∧ ∃ hw : (Ideal.ofList [f,r,s,a,b]).IsMinimalPrime V,
      (n : ℕ∞) ≤ localLength (Ideal.ofList [f,r,s,a,b]) V hw.isPrime := by
    intro V hv
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hl⟩ := ho γ hγ
    exact ⟨⟨parameter,_,⟨[],rfl,by rwa [List.append_nil]⟩,le_rfl⟩,hp,hl⟩
  have ht := h.last hb
  apply le_trans _ (charge_seq (D:=D) (I:=∅) ht T (fun _ => n) hs)
  have eq : T.card = Δ.card := card_image_of_injOn hi
  rw [←eq]
  calc
    (n : ℚ) * T.card = ∑ _ ∈ T, (n : ℚ) * 1 := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro V hv
      obtain ⟨⟨z,x,hc,hx⟩,hp,-⟩ := hs V hv
      have hh := (seq_min hc hp hx).le
      obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hv
      exact mul_le_mul_of_nonneg_left (mass_one D.shape (Bound.mono hh ht.1)
        (point_proper parameter _)) (Nat.cast_nonneg _)

end Rect

end
end Koala7054

end RectFifth7054

section RectFourth7054

set_option maxHeartbeats 2700000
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

def Prepared4 (D : Bounds) (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (A : Finset K) (κ : ℚ) (f r s a : Poly5)
    (W : Ideal Poly5) :=
  ∃ hw : (quad f r s a).IsMinimalPrime W, ∃ n : ℕ,
    (n : ℕ∞) ≤ localLength (quad f r s a) W hw.isPrime ∧
    d5 W = 1 ∧ Priced D M F A (κ * n) W

theorem Four.estimate (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (cov : leClass4 unitClass4 (D.c 0)) (cp : Four D f r s a) (hk : 0 ≤ κ)
    (hd : Δ ⊆ Γ) (hda : Δ ⊆ A)
    (hb : ∀ γ ∈ Δ, localBound (quad f r s a) (mark M F γ) 1)
    (ho : ∀ γ ∈ Δ, ∃ W, Prepared4 D M F A κ f r s a W ∧ W ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * (volume D.c D.b : ℚ) := by
  let P := fun W => seenAt [f,r,s,a] W ∧ Prepared4 D M F A κ f r s a W
  have ho' (γ : K) (hγ : γ ∈ Δ) : ∃ W, P W ∧ W ≤ mark M F γ := by
    obtain ⟨W,hp,hm⟩ := ho γ hγ
    have hh : quad f r s a ≤ mark M F γ := by
      obtain ⟨hw,-⟩ := hp
      exact hw.le.trans hm
    exact ⟨W,⟨⟨parameter,jetPoint M F γ,(hb γ hγ).four (point_prime _ _) hh,hm⟩,hp⟩,hm⟩
  have ex : ∀ W, P W → ∃ n : ℕ, ∃ hw : (Ideal.ofList [f,r,s,a]).IsMinimalPrime W,
      (n : ℕ∞) ≤ localLength (Ideal.ofList [f,r,s,a]) W hw.isPrime ∧
      d5 W = 1 ∧ Priced D M F A (κ * n) W := by
    rw [of_four]
    rintro W ⟨_,hw,n,h1,h2,h3⟩
    exact ⟨n,hw,h1,h2,h3⟩
  choose! n data using ex
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P (fun W γ => W ≤ mark M F γ) 1
    (fun W => κ * ((n W : ℚ) * mass D.shape W {4})) _ ho'
  · intro W hw E he hs
    obtain ⟨hmin,_,hdim,hp⟩ := data W hw
    obtain ⟨z,x,hc,hx⟩ := hw.1
    rw [one_mul,←mul_assoc]
    exact hp.count rule hm cov hmin.isPrime hdim (Bound.mono (seq_min hc hmin hx).le cp.total.1)
      (he.trans hda) (he.trans hd) hs
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ hk
    refine charge_seq (D:=D) (I:={4}) (l:=[f,r,s,a]) cp.total T n ?_
    intro W hw
    obtain ⟨hmin,h,_⟩ := data W (ht W hw)
    exact ⟨(ht W hw).1,hmin,h⟩

end Rect

end
end Koala7054

end RectFourth7054

section RectDimension7054

set_option maxHeartbeats 2700000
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

variable {I P : Ideal Poly5} {n : ℕ}

def below (I : Ideal Poly5) (n : ℕ) :=
  ∀ W, I.IsMinimalPrime W → n ≤ d5 W

lemma below.adjoin (h : below I (n+1)) (a : Poly5) : below (I ⊔ Ideal.span {a}) n := by
  intro W hw
  have := hw.isPrime
  obtain ⟨V,hv,hvw⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ W from le_sup_left.trans hw.le)
  have hd := h _ hv
  by_cases ha : a ∈ V
  · have he : W ≤ V := hw.2 ⟨hv.isPrime,sup_le hv.le
      ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩ hvw
    rw [le_antisymm he hvw]
    omega
  have hmin : (V ⊔ Ideal.span {a}).IsMinimalPrime W := by
    refine ⟨⟨hw.isPrime,sup_le hvw (le_sup_right.trans hw.le)⟩,?_⟩
    intro J hj hle
    exact hw.2 ⟨hj.1,(sup_le_sup_right hv.le _).trans hj.2⟩ hle
  have := next_dim hv.isPrime ha hmin
  omega

lemma below.single (f : Poly5) : below (Ideal.span {f}) 4 := by
  have h : below ⊥ 5 := by
    intro W hw
    have hb : W ≤ ⊥ := hw.2 ⟨by infer_instance,le_rfl⟩ bot_le
    rw [le_bot_iff.mp hb,ambient_dim]
  simpa using h.adjoin f

lemma below.triple_bound (f r s : Poly5) : below (triple f r s) 2 :=
  ((below.single f).adjoin r).adjoin s

lemma dim_point (z : Poly4) (x : Fin 4 → BaseField) : d5 (point z x) = 0 := by
  rw [point,locus_dim]
  have hx := Koala7000.StaticDiff.dimLE4_pointKer4 x
  rw [dimLE4_iff_hilbert_le (show pointKer4 x ≠ ⊤ from (RingHom.ker_isPrime _).ne_top),natDegree_affineHilbertPolynomial_ext5_eq] at hx
  exact Nat.eq_zero_of_le_zero hx

lemma localBound.dimension (h : localBound I P n) (hh : below I n)
    (hz : d5 P = 0) (hw : I.IsMinimalPrime W) (hp : W ≤ P) :
    d5 W = n := by
  refine le_antisymm ?_ (hh W hw)
  rcases hp.eq_or_lt with rfl|ht
  · omega
  exact h _ hw.isPrime hw.le ht

lemma localBound.minimal (h : localBound I P n)
    (he : I ≤ W) (hw : W.IsPrime) (hwp : W ≤ P) (hd : n ≤ d5 W) : I.IsMinimalPrime W := by
  refine ⟨⟨hw,he⟩,?_⟩
  intro V hv hvw
  by_contra hn
  have hlt := lt_of_le_not_ge hvw hn
  have h1 := strict_dim hv.1 hw hlt
  have h2 := h V hv.1 hv.2 (lt_of_lt_of_le hlt hwp)
  omega

end Rect

end
end Koala7054

end RectDimension7054

section RectBank7054

set_option maxHeartbeats 2700000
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

open Koala7000.FloorBeforeFrob (hasseZ5 hasseZ5_add hasseZ5_smul hasseDeriv_C_mul_poly5
  coeff_hasseZ5 coeff_hasseZ4 hasseDeriv_hasseZ5_comm)
open Koala7049.Lift (box_slice)
variable {c : Class4} {b i j : ℕ}

lemma scalar_eq (k : BaseField) (f : Poly5) :
    k • f = Polynomial.C (MvPolynomial.C k) * f := by
  ext t
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_smul, MvPolynomial.smul_eq_C_mul]

lemma sum_size (hf : Size f c b) (hr : Size r c b) : Size (f+r) c b := by
  refine ⟨Polynomial.natDegree_add_le _ _ |>.trans (max_le hf.deg hr.deg),fun t => ?_⟩
  rw [Polynomial.coeff_add]
  exact hasCap4_add (hf.cap t) (hr.cap t)

lemma smul_size (hf : Size f c b) (k : BaseField) : Size (k • f) c b := by
  rw [scalar_eq]
  refine ⟨?_,fun t => ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hf.deg
  rw [Polynomial.coeff_C_mul]
  exact hasCap4_C_mul k (hf.cap t)

def bank (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (A : Finset K) (c : Class4) (b m g : ℕ) : System where
  carrier := {f | Size f c b ∧ ∀ γ ∈ A, box (mark M F γ) m g f}
  zero_mem' := by
    refine ⟨⟨by simp,by intro i; simpa using hasCap4_zero c⟩,?_⟩
    intro γ hγ i hi j hj
    simp [hasseZ5]
  add_mem' := by
    intro f r hf hr
    refine ⟨sum_size hf.1 hr.1,?_⟩
    intro γ hγ i hi j hj
    rw [hasseZ5_add,map_add]
    exact (mark M F γ).add_mem (hf.2 γ hγ i hi j hj) (hr.2 γ hγ i hi j hj)
  smul_mem' := by
    intro k f hf
    refine ⟨smul_size hf.1 k,?_⟩
    intro γ hγ i hi j hj
    rw [scalar_eq,hasseZ5_smul,hasseDeriv_C_mul_poly5]
    exact (mark M F γ).mul_mem_left _ (hf.2 γ hγ i hi j hj)

lemma mem_bank : f ∈ bank M F A c b m g ↔ Size f c b ∧ ∀ γ ∈ A, box (mark M F γ) m g f := Iff.rfl

lemma bank_marks {γ : K} (hγ : γ ∈ A) : baseOf (bank M F A c b m g) (mark M F γ) :=
  fun _ hf => (hf.2 γ hγ).first

end Rect

end
end Koala7054

end RectBank7054

section RectShift7054

set_option maxHeartbeats 2700000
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

open Koala7000.FloorBeforeFrob (hasseZ5 hasseZ5_add hasseZ5_smul hasseDeriv_C_mul_poly5
  coeff_hasseZ5 coeff_hasseZ4 hasseDeriv_hasseZ5_comm)
open Koala7049.Lift (box_slice)
variable {c : Class4} {b i j : ℕ}

open Koala7000.FloorBeforeFrob (poly4EquivPolyZ)
variable {m' g' : ℕ}

lemma z_iter (i j : ℕ) (p : Poly4) :
    hasseZ4 i (hasseZ4 j p) = (i+j).choose i • hasseZ4 (i+j) p := by
  have he := LinearMap.congr_fun (Polynomial.hasseDeriv_comp i j) (poly4EquivPolyZ p)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at he
  simp only [hasseZ4, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.coe_restrictScalars, AlgEquiv.apply_symm_apply, he, map_nsmul]

lemma z5_iter (i j : ℕ) (f : Poly5) :
    hasseZ5 i (hasseZ5 j f) = (i+j).choose i • hasseZ5 (i+j) f := by
  ext k
  simp only [coeff_hasseZ5,z_iter,Polynomial.coeff_smul]

def pick (i j : ℕ) (f : Poly5) := Polynomial.hasseDeriv j (hasseZ5 i f)

lemma box.slice (hf : box W m g f) (hi : m'+i ≤ m) (hj : g'+j ≤ g) :
    box W m' g' (pick i j f) := by
  intro s hs t ht
  rw [pick,←hasseDeriv_hasseZ5_comm,Koala7044.Seed.iter,z5_iter,map_nsmul]
  exact W.mul_mem_left _ (W.nsmul_mem (hf _ (by omega) _ (by omega)) _)

lemma pick_mem (hf : f ∈ bank M F A c b m g) (hi : m'+i ≤ m) (hj : g'+j ≤ g) :
    pick i j f ∈ bank M F A c b m' g' :=
  ⟨box_slice hf.1 i j,fun γ hγ => (hf.2 γ hγ).slice hi hj⟩

lemma baseOf.contact (he : baseOf (bank M F A c b m' g') W)
    (hf : f ∈ bank M F A c b m g) (hi : m'+i ≤ m) (hj : g'+j ≤ g) :
    box W i j f :=
  fun _ _ _ _ => he _ (pick_mem hf (by omega) (by omega))

end Rect

end
end Koala7054

end RectShift7054

section RectLeading7054

set_option maxHeartbeats 2700000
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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {f a : Jets5}

def earlier (W : Ideal Jets5) (f : Jets5) (i j : ℕ) :=
  ∀ k ≤ i, ∀ l ≤ j, k+l < i+j → mix k l f ∈ W

lemma leading (hf : earlier W f i j) (a : Jets5) :
    mix i j (a*f) - a * mix i j f ∈ W := by
  induction i generalizing a f with
  | zero =>
    induction j generalizing a f with
    | zero => simpa [mix] using W.zero_mem
    | succ j ih =>
      rw [←v_mix,←v_mix,dmix,dmix,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        mul_comm f (pderiv 4 a),mix_add,add_sub_right_comm]
      refine W.add_mem (ih ?_ a) (mix_mul _ _ ?_ (pderiv 4 a))
      · intro k hk l hl hlt
        rw [←dmix,v_mix]
        exact hf k hk _ (by omega) (by omega)
      · exact fun k hk l hl => hf k hk l (by omega) (by omega)
  | succ i ih =>
    rw [←z_mix,←z_mix,dmix,dmix,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_comm f (pderiv 3 a),mix_add,add_sub_right_comm]
    refine W.add_mem (ih ?_ a) (mix_mul _ _ ?_ (pderiv 3 a))
    · intro k hk l hl hlt
      rw [←dmix,z_mix]
      exact hf _ (by omega) _ hl (by omega)
    · exact fun k hk l hl => hf k (by omega) l hl (by omega)

abbrev Steps := Finset (ℕ × ℕ)

def lower (S : Steps) :=
  ∀ u ∈ S, ∀ k ≤ u.1, ∀ l ≤ u.2, (k,l) ∈ S

variable {S : Steps} {u : ℕ × ℕ}

lemma filtered_iff (h : lower S) : f ∈ filtered W S ↔ ∀ v ∈ S, mix v.1 v.2 f ∈ W := by
  refine ⟨fun hf v hv => ?_,fun hf v hv s => ?_⟩
  · simpa only [one_mul] using hf v hv 1
  exact mix_mul _ _ (fun k hk l hl => hf (k,l) (h v hv k hk l hl)) s

lemma lower.pred (h : lower S) (hmax : ∀ v ∈ S, v.1+v.2 ≤ u.1+u.2) :
    lower (S.erase u) := by
  intro v hv k hk l hl
  obtain ⟨hn,hs⟩ := mem_erase.mp hv
  refine mem_erase.mpr ⟨?_,h v hs k hk l hl⟩
  intro he
  subst u
  have hh := hmax v hs
  exact hn (Prod.ext (by dsimp at *; omega) (by dsimp at *; omega))

lemma lower.early (h : lower S) (hu : u ∈ S) (hf : f ∈ filtered W (S.erase u)) :
    earlier W f u.1 u.2 := by
  intro k hk l hl hlt
  have he : (k,l) ≠ u := by rintro rfl; simp at hlt
  simpa only [one_mul] using hf (k,l) (mem_erase.mpr ⟨he,h _ hu k hk l hl⟩) 1

end Rect

end
end Koala7054

end RectLeading7054

section RectColength7054

set_option maxHeartbeats 2700000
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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


open K1_13_6_3 K1_13_6_3_5 K1_13_6_3_6
variable {R : Type} [CommRing R] {P : Ideal R}
theorem length_cyclic (I P : Ideal (R)) (hp : P.IsPrime)
    (g : R) :
    localLength I P hp =
      localLength (I.colon {g}) P hp + localLength (I ⊔ Ideal.span {g}) P hp := by
  let _ : P.IsPrime := hp
  let L := Localization.AtPrime P
  let r := algebraMap (R) L
  let J := I.map r
  let a := r g
  have h := Module.length_eq_add_of_exact (quotientMul J a)
    (Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {a}))
    (quotientMul_injective J a) (Submodule.factor_surjective le_sup_left)
    (quotientMul_exact J a)
  change Module.length L (L ⧸ I.map r) =
    Module.length L (L ⧸ (I.colon {g}).map r) +
      Module.length L (L ⧸ (I ⊔ Ideal.span {g}).map r)
  rw [colon_map_localization P.primeCompl, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  exact h

lemma length_mono {I J : Ideal R} (hp : P.IsPrime) (hi : I ≤ J) :
    localLength J P hp ≤ localLength I P hp := by
  have := hp
  unfold localLength
  rw [Module.length_quotient,Module.length_quotient]
  exact Order.coheight_anti (Ideal.map_mono hi)

lemma length_vertex (hp : P.IsPrime) : localLength P P hp = 1 := by
  have := hp
  let L := Localization.AtPrime P
  have hs : IsSimpleModule L (L ⧸ IsLocalRing.maximalIdeal L) :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal L).1
  change Module.length L (L ⧸ P.map (algebraMap R L)) = 1
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  exact Module.length_eq_one L (L ⧸ IsLocalRing.maximalIdeal L)

end Rect

end
end Koala7054

end RectColength7054
