import ProximityPrize.SubmissionLower.ProofRectStill7054
import ProximityPrize.SubmissionLower.ProofSlimCut7054

set_option autoImplicit false
set_option Elab.async false

section RectRankAt7054

set_option maxHeartbeats 720000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


def variesAt (C : Ideal Poly4) (i : Fin 4) :=
  ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X i) f ∉ C

structure FiniteAt (C : Ideal Poly4) : Prop where
  prime : (C.map toPoly3Z).IsPrime
  finite : Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)
  positive : 1 ≤ Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z)
  small : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000
  price : (Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) : ℚ) ≤ curveDeg4 C UClass4

-- Generic degree argument from FloorBeforeFrob7000 before choosing the three equations.
lemma rank_at (hC_prime : C.IsPrime) (hC_dim : DimLE4 C 1)
    (hdomZ : variesAt C 3) (hdegU : curveDeg4 C UClass4 < (p7000 : ℚ)) :
    FiniteAt C := by
  classical
  have hli_bound : ∀ {m : ℕ} (v : Fin m → Poly3Z ⧸ C.map toPoly3Z),
      LinearIndependent RatZ v → (m : ℚ) ≤ curveDeg4 C UClass4 := by
    intro m v hv
    choose gOf hgOf using fun j : Fin m => Ideal.Quotient.mk_surjective (v j)
    choose dOf fOf hd_ne hf_eq using fun j : Fin m => exists_clear_denom_toPoly3Z (gOf j)
    apply finrank_le_curveDeg4_var 3 UClass4 chamber4_U hasCap4_X_3 hC_prime hC_dim fOf
    intro c hc
    have hsum_zero : ∑ j : Fin m, (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) • v j = 0 := by
      have h1 : toPoly3Z (∑ j : Fin m, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j) * fOf j) ∈ C.map toPoly3Z :=
        Ideal.mem_map_of_mem toPoly3Z hc
      rw [map_sum] at h1
      have h2 : (∑ j : Fin m, MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) * gOf j) ∈ C.map toPoly3Z := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        symm
        rw [map_mul, ← hf_eq j]
        have hc_eq : Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (3 : Fin 4)) (c j) =
            Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) := rfl
        rw [hc_eq, toPoly3Z_aeval_X3, toPoly3Z_aeval_X3, ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h2
      convert h2 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hgOf j, ← MvPolynomial.smul_eq_C_mul]
      rfl
    have hcoeff0 := Fintype.linearIndependent_iff.mp hv (fun j => algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) hsum_zero
    intro j
    have hj := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp (hcoeff0 j)
    exact (mul_eq_zero.mp hj).resolve_right (hd_ne j)
  let M3 := Poly3Z ⧸ C.map toPoly3Z
  let b := Module.Basis.ofVectorSpace RatZ M3
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex RatZ M3) := by
    by_contra hinf
    have : Infinite (Module.Basis.ofVectorSpaceIndex RatZ M3) := not_finite_iff_infinite.mp hinf
    let emb : Fin p7000 → Module.Basis.ofVectorSpaceIndex RatZ M3 :=
      fun i => Infinite.natEmbedding _ i.1
    have hemb_inj : Function.Injective emb := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding _).injective hij)
    have hli : LinearIndependent RatZ (b ∘ emb) := b.linearIndependent.comp emb hemb_inj
    have hle := hli_bound (b ∘ emb) hli
    linarith
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex RatZ M3) := Fintype.ofFinite _
  have hfin : Module.Finite RatZ M3 := Module.Finite.of_basis b
  have hfinrank_le : (Module.finrank RatZ M3 : ℚ) ≤ curveDeg4 C UClass4 := by
    let eFin : Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3)) ≃
        Module.Basis.ofVectorSpaceIndex RatZ M3 := (Fintype.equivFin _).symm
    have hli : LinearIndependent RatZ (b ∘ eFin) := b.linearIndependent.comp eFin eFin.injective
    have hcard : Module.finrank RatZ M3 = Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3) :=
      Module.finrank_eq_card_basis b
    rw [hcard]; exact hli_bound (b ∘ eFin) hli
  have hdeg_lt : Module.finrank RatZ M3 < p7000 := by
    have : (Module.finrank RatZ M3 : ℚ) < (p7000 : ℚ) := hfinrank_le.trans_lt hdegU
    exact_mod_cast this
  have hprime3 : (C.map toPoly3Z).IsPrime := isPrime_map_toPoly3Z hC_prime hdomZ
  have hdeg_pos : 1 ≤ Module.finrank RatZ M3 := by
    have : Nontrivial M3 := Ideal.Quotient.nontrivial_iff.mpr hprime3.ne_top
    exact Module.finrank_pos
  exact ⟨hprime3,hfin,hdeg_pos,hdeg_lt,hfinrank_le⟩

end Ladder
end Rect

end
end Koala7054

end RectRankAt7054

section RectGeneral7054

set_option maxHeartbeats 590000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


structure Valid (D : Bounds) (M : P1.ModelAt 35387 u del) (κ : ℚ) (L : Cap4) : Prop where
  ch : Chamber4 L
  pos : 1 ≤ L.1
  eps : 1000 * lamMode1 178914 (131071+M.overhead.toNat) L < 129 * p7000
  cap : leClass4 (L,0) (D.c 4)
  price : cost M L ≤ κ

structure Several (C : Ideal Poly4) : Prop where
  hp : C.IsPrime
  dim : DimLE4 C 1
  dz : variesAt C 3
  dy : variesAt C 0

lemma several_of_many (hp : C.IsPrime) (hd : d4 C = 1) (hs : Δ ⊆ Γ)
    (hm : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ)) (hn : 1 < Δ.card) :
    Several C := by
  refine ⟨hp,?_,fun f hf he => ?_,fun f hf he => ?_⟩
  · rw [dimLE4_iff_hilbert_le hp.ne_top,natDegree_affineHilbertPolynomial_ext5_eq]
    exact hd.le
  · exact hn.not_ge (Koala7000.StaticDiff.vertical_prime_count M F hp ⟨f,hf,he⟩ hm)
  · exact hn.not_ge (Koala7000.StaticDiff.constY_prime_count M F hp ⟨f,hf,he⟩ hs hm)

lemma Several.offer (h : Several C) (hv : Valid D M κ L) (hb : FiniteAt C)
    (hi : Slim.isolatedWith (C.map toPoly3Z) L) : Eligible D M κ (locus parameter C) := by
  obtain ⟨s,x,hs,h1,h2,hh⟩ := hi
  exact ⟨C,L,rfl,PricedCurve.standard ⟨h.hp,hv.ch,hv.pos,hv.eps,h.dz,h.dy,hb.finite,hb.positive,hb.small,
    s,x,hs,h1.1,h1.2.1,h1.2.2.1,h1.2.2.2,fun i => Slim.room_iff.mp (h2 i),hh⟩,hv.cap,hv.price⟩

lemma Several.smaller {c : Cap4} (h : Several C) (hv : Valid D M κ L)
    (hn : n < p7000) (hd : curveDeg4 C UClass4 ≤ (n:ℚ))
    (hc : Slim.Cover c (C.map toPoly3Z)) (ρ : Slim.Reduce c L n) :
    Eligible D M κ (locus parameter C) := by
  have hf := rank_at h.hp h.dim h.dz (hd.trans_lt (Nat.cast_lt.mpr hn))
  have := hf.finite
  exact h.offer hv hf (ρ.use hf.prime hc (Nat.cast_le.mp (hf.price.trans hd)))

end Ladder
end Rect

end
end Koala7054

end RectGeneral7054

section RectShell7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


def Spaced (c : Cap4) (l : List Poly5) := ∀ f ∈ l, ∃ a b : ℕ, Size f (c,a) b

lemma cover_test (h : Several C)
    (hh : ∀ Q : Ideal Poly4, Q.IsPrime → Q ≤ C →
      (∀ f ∈ C, (∃ a, HasCap4 f (c,a)) → f ∈ Q) → C ≤ Q) :
    Slim.Cover c (C.map toPoly3Z) := by
  intro I hp hlt
  by_contra! he
  have hQ : I.comap toPoly3Z ≤ C :=
    fun f hf => (mem_map_toPoly3Z_iff h.hp h.dz f).mp (hlt.le hf)
  refine hlt.not_ge (Ideal.map_le_iff_le_comap.mpr (hh _ (hp.comap _) hQ ?_))
  rintro f hf ⟨a,ha⟩
  exact he (toPoly3Z f) ⟨Slim.room_iff.mpr (toPoly3Z_support_subset ha),Ideal.mem_map_of_mem _ hf⟩

lemma pillar.cover (hl : pillar W) (hp : (Ideal.ofList l).IsMinimalPrime W)
    (hs : Several (ordinary W)) (hc : Spaced c l) :
    Slim.Cover c ((ordinary W).map toPoly3Z) := by
  refine cover_test hs ?_
  intro Q hq hle he
  have hx : Ideal.ofList l ≤ Q.map Polynomial.C := by
    rw [Ideal.ofList,Ideal.span_le]
    intro f hf
    change f ∈ Q.map Polynomial.C
    obtain ⟨a,b,h⟩ := hc f hf
    have hf' : f ∈ W := hp.le (by rw [Ideal.ofList];exact Ideal.subset_span hf)
    have hy : f ∈ (ordinary W).map Polynomial.C := by rwa [show (ordinary W).map Polynomial.C = W from hl]
    rw [Ideal.mem_map_C_iff] at hy ⊢
    exact fun j => he _ (hy j) ⟨a,h.cap j⟩
  have hu : Q.map Polynomial.C ≤ W := Ideal.map_le_iff_le_comap.mpr hle
  have hv := hp.2 ⟨cylinder_prime hq,hx⟩ hu
  intro f hf
  have ht := Ideal.mem_map_C_iff.mp (hv (show Polynomial.C f ∈ W from hf)) 0
  simpa using ht

end Ladder
end Rect

end
end Koala7054

end RectShell7054

section RectSpecial7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


def apart (l : List Poly5) (C : Ideal Poly4) :=
  (Ideal.ofList l ⊔ Ideal.span {graph parameter}).IsMinimalPrime (locus parameter C)

lemma apart.cover (h : apart l C) (hs : Several C) (hc : Spaced c l) :
    Slim.Cover c (C.map toPoly3Z) := by
  refine cover_test hs ?_
  intro Q hq hle he
  have hx : Ideal.ofList l ≤ locus parameter Q := by
    rw [Ideal.ofList,Ideal.span_le]
    intro f hf
    change specFrob f ∈ Q
    obtain ⟨a,b,hb⟩ := hc f hf
    have hf' : f ∈ Ideal.ofList l := by rw [Ideal.ofList];exact Ideal.subset_span hf
    exact he _ (show specFrob f ∈ C from h.le (Ideal.mem_sup_left hf'))
      ⟨_,Koala7000.FloorBeforeFrob.specFrob_hasCap4 hb.deg hb.cap⟩
  have hu : locus parameter Q ≤ locus parameter C := Ideal.comap_mono hle
  have hv := h.2 ⟨locus_prime hq _,sup_le hx ((Ideal.span_singleton_le_iff_mem _).mpr
    (graph_mem _ _))⟩ hu
  simpa only [locus_comap] using Ideal.comap_mono (f:=Polynomial.C) hv

lemma apart.of_proper (hs : C.IsPrime) (hd : d4 C = 1) (hc : Ideal.ofList l ≤ locus parameter C)
    (hh : ∀ W, (Ideal.ofList l).IsMinimalPrime W → W ≤ locus parameter C →
      d5 W = 2 ∧ graph parameter ∉ W) : apart l C := by
  refine ⟨⟨locus_prime hs _,sup_le hc ((Ideal.span_singleton_le_iff_mem _).mpr
    (graph_mem _ _))⟩,?_⟩
  intro V hv hle
  have := hv.1
  obtain ⟨W,hm,hs'⟩ := Ideal.exists_minimalPrimes_le (I:=Ideal.ofList l)
    (J:=V) (le_sup_left.trans hv.2)
  obtain ⟨hd',hpr⟩ := hh W hm (hs'.trans hle)
  have hl := min_cut hm.isPrime (locus_prime hs parameter) (hs'.trans hle)
    (by rw [locus_dim,hd,hd']) hpr (graph_mem _ _)
  exact hl.2 ⟨hv.1,sup_le hs' (le_sup_right.trans hv.2)⟩ hle

end Ladder
end Rect

end
end Koala7054

end RectSpecial7054

section RectJoint7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


open Koala7000.StaticDiff (one_le_curveDeg4_U_of_domZ one_le_curveDeg4_J0_of_vertical)

lemma small_curve (h : C.IsPrime) (hd : d4 C = 1) : DimLE4 C 1 ∧ ¬ DimLE4 C 0 := by
  rw [dimLE4_iff_hilbert_le h.ne_top,dimLE4_iff_hilbert_le h.ne_top,
      natDegree_affineHilbertPolynomial_ext5_eq]
  change d4 C ≤ 1 ∧ ¬ d4 C ≤ 0
  omega

lemma point_cost {x : Fin 4 → BaseField} (h : C.IsPrime) (hd : d4 C = 1)
    (hp : C ≤ pointKer4 x) (hs : leClass4 unitClass4 (D.c 4)) :
    1 ≤ curveDeg4 C (D.c 4) := by
  obtain ⟨hc,hc'⟩ := small_curve h hd
  refine le_trans ?_ (curveDeg4_mono hc chamber4_unit (D.valid _) hs)
  by_cases hv : MvPolynomial.X 3 - MvPolynomial.C (x 3) ∈ C
  · exact (one_le_curveDeg4_J0_of_vertical h hc hc' hp hv).trans
      (curveDeg4_mono hc chamber4_J0 chamber4_unit (by unfold leClass4 leCap4;decide))
  exact (one_le_curveDeg4_U_of_domZ h hc hp hv).trans
    (curveDeg4_mono hc chamber4_U chamber4_unit (by unfold leClass4 leCap4;decide))

structure RateOK (D : Bounds) (κ : ℚ) : Prop where
  lead : leClass4 unitClass4 (D.c 0)
  last : leClass4 unitClass4 (D.c 4)
  rate : 1 ≤ κ

lemma RateOK.pay {x : Fin 4 → BaseField}
    (hr : RateOK D κ) (h : C.IsPrime) (hd : d4 C = 1)
    (hp : C ≤ pointKer4 x) : 1 ≤ κ * curveDeg4 C (D.c 4) :=
  one_le_mul_of_one_le_of_one_le hr.rate (point_cost h hd hp hr.last)

end Ladder
end Rect

end
end Koala7054

end RectJoint7054

section RectOver7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


lemma RateOK.use (hok : RateOK D κ) (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : C.IsPrime) (hd : d4 C = 1) (hs : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ))
    (hh : Several C → 1 < Δ.card → Eligible D M κ (locus parameter C)) :
    (Δ.card:ℚ) ≤ κ * curveDeg4 C (D.c 4) := by
  have hc := (small_curve hp hd).1
  by_cases he : Δ.Nonempty
  · by_cases h : 1 < Δ.card
    · have hsev := several_of_many hp hd hs hon h
      obtain ⟨C',L,ee,iso,cap,hκ⟩ := hh hsev h
      have he' : C = C' := by
        simpa only [locus_comap] using congrArg (fun I : Ideal Poly5 => I.comap Polynomial.C) ee
      subst C'
      have ha := iso.bound rule hm F hs (fun γ hγ a ha => by
        simpa only [MvPolynomial.aeval_eq_eval] using
          (show MvPolynomial.eval (jetPoint M F γ) a = 0 from hon γ hγ ha))
      have hu : deg4Cap C L ≤ curveDeg4 C (D.c 4) := by
        rw [deg4Cap_eq_curveDeg4 hc iso.chamber]
        exact curveDeg4_mono hc iso.chamber (D.valid _) cap
      obtain ⟨γ,hγ⟩ := he
      have h0 := zero_le_one.trans (point_cost hp hd (hon γ hγ) hok.last)
      exact ha.trans ((mul_le_mul_of_nonneg_left hu (cost_nn M L)).trans
        (mul_le_mul_of_nonneg_right hκ h0))
    obtain ⟨γ,hγ⟩ := he
    exact le_trans (by exact_mod_cast le_of_not_gt h : (Δ.card:ℚ) ≤ 1) (hok.pay hp hd (hon γ hγ))
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero]
  apply mul_nonneg (zero_le_one.trans hok.rate)
  rw [←curveDeg4_zero hc]
  exact curveDeg4_mono hc chamber4_zero (D.valid _) (by simp [leClass4,leCap4,zeroClass4,zeroCap4])

end Ladder
end Rect

end
end Koala7054

end RectOver7054

section RectBaseCost7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


open Slim (room rows finish combine)
structure Fit (c L : Cap4) (n : ℕ) : Prop where
  certify : ∀ {u del} {M : P1.ModelAt 35387 u del} {κ : ℚ} {D : Bounds} {C : Ideal Poly4},
    Several C → Valid D M κ L → FiniteAt C → Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) ≤ n →
    Slim.Cover c (C.map toPoly3Z) → Eligible D M κ (locus parameter C)

lemma Fit.of (h : ∀ P : Ideal Poly3Z, P.IsPrime → Module.Finite RatZ (Poly3Z ⧸ P) →
    Module.finrank RatZ (Poly3Z ⧸ P) ≤ n → Slim.Cover c P → Slim.isolatedWith P L) : Fit c L n := by
  refine ⟨?_⟩
  intro u del M κ D C hc hv hf hn ho
  exact hc.offer hv hf (h _ hf.prime hf.finite hn ho)

lemma fit_default (h : Chamber4 c)
    (hs : leCap4 (addCap4 (addCap4 c c) c) (addCap4 L (3,2,1,3))) : Fit c L n := by
  apply Fit.of
  intro P hp _ _ hc
  have hb : Slim.bound ⊥ P 3 := by
    intro Q hQ _ _
    have hv := natDegree_affineHilbertPolynomial_le_of_le (bot_le : (⊥ : Ideal Poly3Z) ≤ Q)
    rwa [natDegree_affineHilbertPolynomial_bot,Nat.card_fin] at hv
  obtain ⟨a,ha,hs₁⟩ := hb.step hc
  rw [bot_sup_eq] at hs₁
  obtain ⟨b,hb,hs₂⟩ := hs₁.step hc
  obtain ⟨q,hq,hs₃⟩ := hs₂.step hc
  exact combine h h h hs ⟨a,ha.1,b,hb.1,q,hq.1,finish ha.2 hb.2 hq.2 hp hs₃⟩

lemma fit_slim (ρ : Slim.Reduce c L n) : Fit c L n :=
  Fit.of fun _ hp _ hn hc => ρ.use hp hc hn

lemma fit_first {e : Cap4} (h : Chamber4 c) (he : Chamber4 e) (hn : n < Slim.count e)
    (hs : leCap4 (addCap4 (addCap4 e c) c) (addCap4 L (3,2,1,3))) : Fit c L n :=
  Fit.of fun _ hp _ hq hc => combine he h h hs (hc.replace_one hp he (hq.trans_lt hn))

lemma Several.fit (h : Several C) (hv : Valid D M κ L)
    (hn : n < p7000) (hd : curveDeg4 C UClass4 ≤ (n:ℚ))
    (hc : Slim.Cover c (C.map toPoly3Z)) (ρ : Fit c L n) :
    Eligible D M κ (locus parameter C) := by
  have hf := rank_at h.hp h.dim h.dz (hd.trans_lt (Nat.cast_lt.mpr hn))
  exact ρ.certify h hv hf (Nat.cast_le.mp (hf.price.trans hd)) hc

end Ladder
end Rect

end
end Koala7054

end RectBaseCost7054

section RectRankEnd7054

set_option maxHeartbeats 680000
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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtRankEnd : CommRing Poly5 := inferInstance


structure Ceil (D : Bounds) (f r s : Poly5) (w n : ℕ) : Prop where
  sch : Scheme D f r s
  lead : leClass4 unitClass4 (D.c 0)
  last : D.c 4 = UClass4
  limit : area D ≤ (w:ℚ) * n
  pos : 0 < w
  small : n < p7000

lemma Ceil.limit_mass (h : Ceil D f r s w n) (hh : Seen f r s W)
    (hw : (w : ℕ∞) ≤ localLength (triple f r s) W hh.2.isPrime) :
    mass D.shape W {3,4} ≤ (n:ℚ) :=
  le_of_mul_le_mul_left ((hh.weight h.sch hw).trans h.limit) (Nat.cast_pos.mpr h.pos)

theorem pillar.price (hp : pillar W) (hh : Seen f r s W) (hd : d5 W = 2)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (ho : RateOK D κ) (hD : Scheme D f r s) (hg : 1 ≤ D.b 3)
    (hD' : Ceil D' f r s w n) (hg' : 1 ≤ D'.b 3)
    (hw : (w : ℕ∞) ≤ localLength (triple f r s) W hh.2.isPrime)
    (hc : Spaced c [f,r,s]) (hv : Valid D M κ L) (ρ : Fit c L n)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ κ * mass D.shape W {3,4} := by
  have h0 := hh.2.isPrime
  have h1 : d4 (ordinary W) = 1 := by have := hp.dim h0;omega
  have hb := hp.bound h0 (hh.bounded hD) hd ho.lead hg
  have hx := hp.bound h0 (hh.bounded hD'.sch) hd hD'.lead hg'
  rw [hD'.last] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (zero_le_one.trans ho.rate))
  refine ho.use rule hm (h0.comap _) h1 hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hc' _
  exact hc'.fit hv hD'.small (hx.trans (hD'.limit_mass hh hw))
    (hp.cover (by rw [of_three];exact hh.2) hc' hc) ρ

end Ladder
end Rect

end
end Koala7054

end RectRankEnd7054

section RectSpanBound7054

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


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtSpanBound : CommRing Poly5 := inferInstance


lemma graph_mass (h : W.IsPrime) (hw : Bound W 2) (hp : graph parameter ∉ W)
    (hf : Size (graph parameter) (D.c 3) (D.b 3))
    (hv : trait W (graph parameter) V) :
    mass D.shape V {4} ≤ mass D.shape W {3,4} := by
  have hh := divisor D.shape W {4} 3 h (by decide) hw _ (D.fits _ hf) hp
    {V} id (fun _ => 1) (Set.injOn_id _) (by
      intro U hX
      obtain rfl := mem_singleton.mp hX
      exact ⟨hv,by simpa using one_le_localLength hv⟩)
  simpa using hh

lemma on_parameter (hp : trait W (graph parameter) V) (h : W.IsPrime)
    (hd : d5 W = 2) (ha : graph parameter ∉ W) :
    V = locus parameter (ordinary V) ∧ d4 (ordinary V) = 1 ∧ W ≤ V := by
  have he : V = locus parameter (ordinary V) :=
    on_graph (hp.le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have hv := next_dim h ha hp
  rw [he,locus_dim,hd] at hv
  exact ⟨he,by omega,le_sup_left.trans hp.le⟩

lemma Ceil.fiber (h : Ceil D f r s w n) (hh : Seen f r s W)
    (hw : (w : ℕ∞) ≤ localLength (triple f r s) W hh.2.isPrime)
    (hp : graph parameter ∉ W) (hd : d5 W = 2)
    (hf : Size (graph parameter) (D.c 3) (D.b 3))
    (hv : trait W (graph parameter) V) : curveDeg4 (ordinary V) UClass4 ≤ (n:ℚ) := by
  obtain ⟨he,dv,_⟩ := on_parameter hv hh.2.isPrime hd hp
  have hs : (ordinary V).IsPrime := hv.isPrime.comap _
  have h₁ := hh.bounded h.sch
  have hb := after_prime hh.2.isPrime (d:=1) h₁ hp hv.le
  have hx := mass_curve D h.lead parameter (small_curve hs dv).1
    (show Bound (locus parameter (ordinary V)) 1 by rwa [←he])
  rw [h.last,←he] at hx
  exact hx.trans ((graph_mass hh.2.isPrime h₁ hp hf hv).trans (h.limit_mass hh hw))

end Ladder
end Rect

end
end Koala7054

end RectSpanBound7054
