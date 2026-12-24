import ProximityPrize.SubmissionLower.BookRectTest7054
import ProximityPrize.SubmissionLower.IsolatedJet22JSpec7014
import ProximityPrize.SubmissionLower.FivePoint7044
import ProximityPrize.SubmissionLower.LiftConj7049
import ProximityPrize.SubmissionLower.LiftHasse7049
import ProximityPrize.SubmissionLower.SeedOrder7044

set_option autoImplicit false
set_option Elab.async false

section RectSection7054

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

open Koala7000.Bezout3Cap (proj54 mem_ext5_iff DimLE4)

def geoVal (z : Poly4) := MvPolynomial.map (algebraMap BaseField GeoField) z

def geoSection (S : Ideal Poly4) (z : Poly4) : Ideal (Polynomial Geo4) :=
  (ground S).map Polynomial.C ⊔ Ideal.span {Polynomial.X - Polynomial.C (geoVal z)}

lemma geo_locus (S : Ideal Poly4) (z : Poly4) :
    geo (locus z S) = (geoSection S z).map (pack GeoField) := by
  rw [locus_eq,geo_sup_span,geoSection,Ideal.map_sup,ground_pack,
    Ideal.map_span,Set.image_singleton,map_sub,pack_X,pack_C,graph,map_sub,up_X,up_C]
  rfl

lemma geo_section_C (S : Ideal Poly4) (z : Poly4) (p : Geo4) :
    Polynomial.C p ∈ geoSection S z ↔ p ∈ ground S := by
  constructor
  · have hle : geoSection S z ≤ (ground S).comap (Polynomial.evalRingHom (geoVal z)) := by
      apply sup_le
      · rw [Ideal.map_le_iff_le_comap]
        intro q hq
        rw [Ideal.mem_comap,Ideal.mem_comap,Polynomial.coe_evalRingHom,Polynomial.eval_C]
        exact hq
      · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,Polynomial.coe_evalRingHom,
          Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
        exact Ideal.zero_mem _
    intro h
    have hm := hle h
    rw [Ideal.mem_comap,Polynomial.coe_evalRingHom,Polynomial.eval_C] at hm
    exact hm
  · intro h
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h)

lemma rank_locus (S : Ideal Poly4) (z : Poly4) {A : Set Exponent} (ha : ∀ m ∈ A, m 4 = 0) :
    rankQ A (geo (locus z S)) = rankQ A (ext5 S) := by
  let J := geo (locus z S)
  let φ := (Ideal.Quotient.mkₐ GeoField J).toLinearMap.comp (space A).subtype
  let ψ := (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap.comp (space A).subtype
  have hk : LinearMap.ker φ = LinearMap.ker ψ := by
    ext u
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change Ideal.Quotient.mk (geo (locus z S)) (u : GeoJets5) = 0 ↔
      Ideal.Quotient.mk (ext5 S) (u : GeoJets5) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,mem_ext5_iff,geo_locus]
    have e : pack GeoField (Polynomial.C (proj54 (u : GeoJets5))) = u := by
      rw [pack_C,ground_lift ha]
    conv_lhs => rw [←e]
    rw [mem_pack,geo_section_C]
    rfl
  have he := φ.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans ψ.quotKerEquivRange)
  have hh := he.finrank_eq
  unfold φ ψ at hh
  rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype] at hh
  exact hh

lemma rank_mono {A B : Set Exponent} [Finite B] (h : A ⊆ B) (J : Ideal GeoJets5) :
    rankQ A J ≤ rankQ B J := by
  let := Fintype.ofFinite B
  have hV : Module.Finite GeoField (space B) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField B)
  exact Submodule.finrank_mono (Submodule.map_mono (MvPolynomial.restrictSupport_mono _ h))

end Rect

end
end Koala7054

end RectSection7054

section RectCurve7054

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

def reduce (c : Caps) : Fin 4 → Class4 := ![c 4,c 0,c 1,c 2]
def gs (n N : ℕ) : Grade := Finsupp.equivFunOnFinite.symm ![n,N,N,N,N]
def gt (n N : ℕ) : Grade := Finsupp.equivFunOnFinite.symm ![N,N,N,N,n]

lemma diag_extend (c : Caps) (n N : ℕ) :
    diagonalExponents (Koala7044.Five.flat (reduce c)) (gs n N) +
      N • baseSet c 3 = diagonalExponents (baseSet c) (gt n N) := by
  rw [diagonal_sum,diagonal_sum,Fin.sum_univ_castSucc,flat_last]
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,flat_first,family4_castSucc,
    nsmul_zero,add_zero]
  change (n • baseSet c 4 + (N • baseSet c 0 + (N • baseSet c 1 + N • baseSet c 2))) +
    N • baseSet c 3 =
    (N • baseSet c 0 + (N • baseSet c 1 + (N • baseSet c 2 + (N • baseSet c 3 + n • baseSet c 4))))
  ac_rfl

lemma rank_compare (D : Bounds) (S : Ideal Poly4) (z : Poly4) (n N : ℕ) :
    rankQ (diagonalExponents (family4 (reduce D.c)) (gs n N)) (ext5 S) ≤
    rankQ (diagonalExponents D.shape.B (gt n N)) (geo (locus z S)) := by
  let t := gt n N
  let A := diagonalExponents (Koala7044.Five.flat (reduce D.c)) (gs n N)
  have hs : A ⊆ diagonalExponents (prism D.c D.b) t := by
    rw [diag_prism D.valid,←(sum_base D.valid t univ).2,←diagonal_sum]
    dsimp only [t]
    rw [←diag_extend]
    intro m hm
    have hz : (0 : Exponent) ∈ N • baseSet D.c 3 := by
      rw [baseSet,support4Cap5_nsmul (chamber4_scale (D.valid 3) 2)]
      exact zero_mem_support4Cap5 _
    exact ⟨m,⟨m,hm,0,hz,add_zero _⟩,0,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  rw [←layers_simple,layers_eq]
  unfold rankQ
  rw [expand_base]
  exact (rank_locus S z (flat_eq (reduce D.c) (gs n N))).symm.le.trans (rank_mono hs _)

lemma slope {x y a b : ℚ} (N : ℕ) (h : ∀ n : ℕ, N ≤ n → a + x*n ≤ b + y*n) : x ≤ y := by
  by_contra! hh
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/(x-y))
  have hm' := (div_lt_iff₀ (sub_pos.mpr hh)).mp hm
  have hn := h (max N m) (le_max_left _ _)
  have hp : (m : ℚ) ≤ (max N m : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hh.le)]

lemma mass_curve (D : Bounds) (cov : leClass4 unitClass4 (D.c 0))
    {S : Ideal Poly4} (z : Poly4) (hd : DimLE4 S 1) (hl : Bound (locus z S) 1) :
    curveDeg4 S (D.c 4) ≤ mass D.shape (locus z S) {4} := by
  let c := reduce D.c
  have hc : ∀ i : Fin 4, Chamber4 (c i).1 := by
    intro i
    fin_cases i <;> first | exact D.valid 4 | exact D.valid 0 | exact D.valid 1 | exact D.valid 2
  have he : leClass4 unitClass4 (addClass4 (c 1) (addClass4 (c 2) (c 3))) := by
    change leClass4 unitClass4 (addClass4 (D.c 0) (addClass4 (D.c 1) (D.c 2)))
    simp only [leClass4,leCap4,addClass4,addCap4] at cov ⊢
    omega
  have := D.shape.finite
  obtain ⟨N,a,x,hx,ha⟩ := gradedHilbert_curve_linear _ (zero_mem_family4 c) (ext5 S) hd
  obtain ⟨M,b,y,hy,hb⟩ := gradedHilbert_curve_linear D.shape.B D.shape.zero (geo (locus z S)) hl
  change curveDeg4 S (c 0) ≤ mixedDegree D.shape.B (geo (locus z S)) {4}
  rw [←mixedDeg4_curve_eq_curveDeg4 hd hc he,hy,mixedDeg4,
    show ({0} : Finset (Fin 4)).image Fin.castSucc = {0} by decide,hx]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let L := max N M
  apply slope (a := x 1*L + x 2*L + x 3*L + x 4*L)
    (b := b-a + y 0*L + y 1*L + y 2*L + y 3*L) L
  intro n hn
  have hgs : ∀ i, N ≤ gs n L i := by
    intro i
    fin_cases i
    · exact (le_max_left _ _).trans hn
    all_goals exact le_max_left _ _
  have hgt : ∀ i, M ≤ gt n L i := by
    intro i
    fin_cases i
    all_goals first | exact le_max_right _ _ | exact (le_max_right _ _).trans hn
  have h := (ha (gs n L) hgs).ge.trans (le_trans
    (Nat.cast_le.mpr (rank_compare D S z n L)) (hb (gt n L) hgt).le)
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at h
  change a + (x 0*n + (x 1*L + (x 2*L + (x 3*L + x 4*L)))) ≤
    b + (y 0*L + (y 1*L + (y 2*L + (y 3*L + y 4*n)))) at h
  linarith

end Rect

end
end Koala7054

end RectCurve7054

section RectSlice7054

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}

def cost (M : P1.ModelAt 35619 u del) (L : Cap4) : ℚ :=
  (Kcost1 178798 (131071 + M.overhead.toNat) L : ℚ) / 10000

lemma cost_nn (M : P1.ModelAt 35619 u del) (L : Cap4) : 0 ≤ cost M L := by
  unfold cost
  positivity

def parameter : Poly4 := MvPolynomial.X 3 ^ p7000

structure Edge (D : Bounds) (L : Cap4) : Prop where
  cover : leClass4 unitClass4 (D.c 0)
  finalCap : D.c 4 = (L,0)
  fits : Size (graph parameter) (D.c 3) (D.b 3)

structure Cuts (D : Bounds) (f r s : Poly5) : Prop where
  reg : Regular f r s
  hf : Size f (D.c 0) (D.b 0)
  hr : Size r (D.c 1) (D.b 1)
  hs : Size s (D.c 2) (D.b 2)

structure Surface (f r s : Poly5) (W : Ideal Poly5) (m g : ℕ) : Prop where
  minimal : (triple f r s).IsMinimalPrime W
  dim : d5 W = 2
  proper : graph parameter ∉ W
  normal : ∃ x y, Axes (liftIdeal W) x y
  first : orderAt W m g f
  second : orderAt W m g r
  third : orderAt W m g s

structure Curve (W : Ideal Poly5) (M : P1.ModelAt 35619 u del)
    (L : Cap4) (C : Ideal Poly4) : Prop where
  minimal : (W ⊔ Ideal.span {graph parameter}).IsMinimalPrime (locus parameter C)
  iso : IsolatedCurve22J_7014 178798 (131071 + M.overhead.toNat) L C

def holds (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (C : Ideal Poly4) (γ : K) : Prop :=
  ∀ a ∈ C, MvPolynomial.aeval (jetPoint M F γ) a = 0

theorem fiber_charge {α β : Type*} [Nonempty β] (Δ : Finset α) (P : β → Prop)
    (Q : β → α → Prop) (R : ℚ) (p : β → ℚ) (a : ℚ)
    (hp : ∀ i ∈ Δ, ∃ j, P j ∧ Q j i)
    (hcost : ∀ j, P j → ∀ E ⊆ Δ, (∀ i ∈ E, Q j i) → R * E.card ≤ p j)
    (ht : ∀ T : Finset β, (∀ j ∈ T, P j) → (∑ j ∈ T, p j) ≤ a) :
    R * Δ.card ≤ a := by
  choose! f hf using hp
  let J := Δ.image f
  have hJ : ∀ j ∈ J, P j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hf i hi).1
  apply le_trans _ (ht J hJ)
  rw [card_eq_sum_card_fiberwise (s := Δ) (t := J) (f := f) (fun i hi => mem_image_of_mem _ hi),
    Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  apply hcost j (hJ j hj) _ (filter_subset _ _)
  intro i hi
  obtain ⟨hi,hij⟩ := mem_filter.mp hi
  rw [←hij]
  exact (hf i hi).2

lemma Curve.bound (ed : Edge D L) (cp : Cuts D f r s) (w : Surface f r s W m g)
    {C : Ideal Poly4} (c : Curve W M L C) :
    DimLE4 C 1 ∧ deg4Cap C L ≤ mass D.shape (locus parameter C) {4} := by
  have dim : d4 C + 1 = 2 := by
    rw [←locus_dim parameter,next_dim w.minimal.isPrime w.proper c.minimal,w.dim]
  have hd : DimLE4 C 1 := by
    rw [dimLE4_iff_hilbert_le c.iso.isPrime.ne_top,natDegree_affineHilbertPolynomial_ext5_eq]
    change d4 C ≤ 1
    omega
  refine ⟨hd,?_⟩
  have hwb : Bound W 2 := Bound.mono w.minimal.le cp.reg.bound3
  have hl := after_prime w.minimal.isPrime (d := 1) hwb w.proper c.minimal.le
  have h := mass_curve D ed.cover parameter hd hl
  rw [ed.finalCap] at h
  rw [deg4Cap_eq_curveDeg4 hd c.iso.chamber]
  exact h

lemma Surface.slice (ed : Edge D L) (cp : Cuts D f r s) (w : Surface f r s W m g)
    (T : Finset (Ideal Poly4)) (ht : ∀ C ∈ T, Curve W M L C) :
    ∑ C ∈ T, deg4Cap C L ≤ mass D.shape W {3,4} := by
  have hwb : Bound W 2 := Bound.mono w.minimal.le cp.reg.bound3
  have hinj : Set.InjOn (locus parameter) (T : Set (Ideal Poly4)) := by
    intro C _ C' _ he
    simpa only [locus_comap] using congrArg (fun J : Ideal Poly5 => J.comap Polynomial.C) he
  apply le_trans _ (divisor D.shape W {4} 3 w.minimal.isPrime (by decide) hwb
    (graph parameter) (D.fits _ ed.fits) w.proper T (locus parameter) (fun _ => 1)
    hinj (fun C hc => ⟨(ht C hc).minimal,by
      simpa using one_le_localLength (ht C hc).minimal⟩))
  exact sum_le_sum (fun C hc => by simpa using ((ht C hc).bound ed cp w).2)

end Rect

end
end Koala7054

end RectSlice7054

section RectEstimate7054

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}

structure RangeOK (M : P1.ModelAt 35619 u del) : Prop where
  lo : 216 ≤ M.overhead
  hi : M.overhead ≤ 4351

lemma Curve.count (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    {C : Ideal Poly4} (hC : Curve W M L C)
    {Δ : Finset K} (hd : Δ ⊆ Γ) (hf : ∀ γ ∈ Δ, holds M F C γ) :
    (Δ.card : ℚ) ≤ cost M L * deg4Cap C L := by
  have h := rule M F hm.lo (hm.hi.trans (by decide)) L C hC.iso Δ hd hf
  push_cast at h
  unfold cost
  linarith

def onCurve (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (L : Cap4) (W : Ideal Poly5) (γ : K) : Prop :=
  ∃ C, Curve W M L C ∧ holds M F C γ

theorem Surface.count (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (ed : Edge D L) (cp : Cuts D f r s) (w : Surface f r s W m g)
    {Δ : Finset K} (hd : Δ ⊆ Γ) (hf : ∀ γ ∈ Δ, onCurve M F L W γ) :
    (Δ.card : ℚ) ≤ cost M L * mass D.shape W {3,4} := by
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ (Curve W M L) (holds M F) 1 (fun C => cost M L * deg4Cap C L) _ hf
  · intro C hc E he hAll
    rw [one_mul]
    exact hc.count rule hm (he.trans hd) hAll
  · intro T ht
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (w.slice ed cp T ht) (cost_nn M L)

def active (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (L : Cap4) (f r s : Poly5) (m g : ℕ) (γ : K) : Prop :=
  ∃ W, Surface f r s W m g ∧ onCurve M F L W γ

/-- The mixed-degree contribution of components with two independent parameter
directions. The isolating equations for the generic curve can differ from the
three equations used for the multiplicity calculation. -/
theorem estimate (rule : IsolatedJet22JSpec7014) (hM : RangeOK M)
    (ed : Edge D L) (cp : Cuts D f r s) (hm : m < p7000) (hg : g < p7000)
    {Δ : Finset K} (hd : Δ ⊆ Γ) (hf : ∀ γ ∈ Δ, active M F L f r s m g γ) :
    (((m+1)*(g+1) : ℕ) : ℚ) * Δ.card ≤ cost M L * (volume D.c D.b : ℚ) := by
  let w := (m+1)*(g+1)
  apply fiber_charge Δ (fun W => Surface f r s W m g) (onCurve M F L) w
    (fun W => cost M L * ((w : ℚ) * mass D.shape W {3,4})) _ hf
  · intro W hw E he hall
    have h := hw.count rule hM ed cp (he.trans hd) hall
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (cost_nn M L)
    refine cp.reg.charge D cp.hf cp.hr cp.hs T (fun _ => w) ?_
    intro W hw
    have h := ht W hw
    obtain ⟨x,y,hxy⟩ := h.normal
    exact ⟨h.minimal,length3 h.minimal.isPrime hxy hm hg h.first h.second h.third⟩

end Rect

end
end Koala7054

end RectEstimate7054

section RectExtra7054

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


open Koala7000.StaticDiff (jetPoint_injOn)
variable {C : Ideal Poly4} {V : Ideal Poly5} {Δ : Finset K} {κ : ℚ}

abbrev mark (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (γ : K) := point parameter (jetPoint M F γ)

structure PricedCurve (M : P1.ModelAt 35619 u del) (L : Cap4) (C : Ideal Poly4) : Prop where
  isPrime : C.IsPrime
  chamber : Chamber4 L
  bound : IsolatedJet22JSpec7014 → RangeOK M →
    ∀ {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ) {Δ : Finset K}, Δ ⊆ Γ →
    (∀ γ ∈ Δ, holds M F C γ) → (Δ.card:ℚ) ≤ cost M L * deg4Cap C L

lemma PricedCurve.standard (h : IsolatedCurve22J_7014 178798 (131071+M.overhead.toNat) L C) :
    PricedCurve M L C := by
  refine ⟨h.isPrime,h.chamber,?_⟩
  intro rule hm Γ F Δ hd hon
  have hh := rule M F hm.lo (hm.hi.trans (by decide)) L C h Δ hd hon
  push_cast at hh
  unfold cost
  linarith

/-- The price is computed with the last slot of the mixed degree. It can
cover an isolated equation or an extra polynomial which cuts the curve. -/
def Eligible (D : Bounds) (M : P1.ModelAt 35619 u del) (κ : ℚ) (V : Ideal Poly5) :=
  ∃ C L, V = locus parameter C ∧
    PricedCurve M L C ∧
    leClass4 (L,0) (D.c 4) ∧ cost M L ≤ κ

def Proper (D : Bounds) (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (Δ : Finset K) (V : Ideal Poly5) :=
  ∃ a, Size a (D.c 4) (D.b 4) ∧ a ∉ V ∧ ∀ γ ∈ Δ, a ∈ mark M F γ

lemma Proper.count (h : Proper D M F Δ V) (px : V.IsPrime)
    (dx : d5 V = 1) (bx : Bound V 1) (hd : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, V ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ mass D.shape V {4} := by
  obtain ⟨a,ha,ha',hall⟩ := h
  have hinj : Set.InjOn (jetPoint M F) (Δ : Set K) :=
    (jetPoint_injOn M F).mono (show (Δ : Set K) ⊆ Γ from hd)
  rw [←card_image_of_injOn hinj]
  apply points_one (z := parameter) px dx bx _ _ _ (D.fits _ ha) ha'
  · intro x hx
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hx
    exact hall γ hγ
  · intro x hx
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hx
    exact hon γ hγ

lemma holds_of_contained {γ : K} (h : locus parameter C ≤ mark M F γ) :
    holds M F C γ := by
  intro a ha
  have hh : C ≤ pointKer4 (jetPoint M F γ) := by
    simpa only [mark,point,locus_comap] using Ideal.comap_mono (f := Polynomial.C) h
  simpa only [MvPolynomial.aeval_eq_eval] using
    (show MvPolynomial.eval (jetPoint M F γ) a = 0 from hh ha)

theorem Eligible.count (e : Eligible D M κ V)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (cov : leClass4 unitClass4 (D.c 0)) (dx : d5 V = 1) (bx : Bound V 1)
    (hd : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, V ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * mass D.shape V {4} := by
  obtain ⟨C,L,rfl,iso,cap,hκ⟩ := e
  rw [locus_dim] at dx
  have cm : DimLE4 C 1 := by
    rw [dimLE4_iff_hilbert_le iso.isPrime.ne_top,natDegree_affineHilbertPolynomial_ext5_eq]
    exact dx.le
  have ha := iso.bound rule hm F hd (fun γ hγ => holds_of_contained (hon γ hγ))
  have hs := mass_curve D cov parameter cm bx
  have he : deg4Cap C L ≤ curveDeg4 C (D.c 4) := by
    rw [deg4Cap_eq_curveDeg4 cm iso.chamber]
    exact curveDeg4_mono cm iso.chamber (D.valid _) cap
  exact ha.trans ((mul_le_mul_of_nonneg_left (he.trans hs) (cost_nn M L)).trans
    (mul_le_mul_of_nonneg_right hκ (mass_nonneg _ _ _ (by simpa using bx))))

end Rect

end
end Koala7054

end RectExtra7054

section RectPlan7054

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

def Priced (D : Bounds) (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (A : Finset K) (κ : ℚ) (V : Ideal Poly5) :=
  Eligible D M κ V ∨ (1 ≤ κ ∧ Proper D M F A V)

lemma Priced.count (cr : Priced D M F A κ V)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (cov : leClass4 unitClass4 (D.c 0)) (pv : V.IsPrime) (dv : d5 V = 1) (bv : Bound V 1)
    (hda : Δ ⊆ A) (hd : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, V ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * mass D.shape V {4} := by
  rcases cr with he|⟨hk,hp⟩
  · exact he.count rule hm cov dv bv hd hon
  · obtain ⟨t,h1,h2,h3⟩ := hp
    have hl : Proper D M F Δ V := ⟨t,h1,h2,fun γ hγ => h3 _ (hda hγ)⟩
    apply le_trans (hl.count pv dv bv hd hon)
    exact le_mul_of_one_le_left (mass_nonneg _ _ _ (by simpa using bv)) hk

def trait (W : Ideal Poly5) (a : Poly5) (V : Ideal Poly5) :=
  (W ⊔ Ideal.span {a}).IsMinimalPrime V

structure Plan (D : Bounds) (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (A : Finset K) (κ : ℚ) (W : Ideal Poly5) (a : Poly5) : Prop where
  prime : W.IsPrime
  dim : d5 W = 2
  valid : Size a (D.c 3) (D.b 3)
  proper : a ∉ W
  rate : 0 ≤ κ
  atCurve : ∀ V, trait W a V → (∃ γ ∈ A, V ≤ mark M F γ) → Priced D M F A κ V

theorem Plan.count (h : Plan D M F A κ W a)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (cov : leClass4 unitClass4 (D.c 0)) (bw : Bound W 2)
    (hda : Δ ⊆ A) (hd : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ ∧ a ∈ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * mass D.shape W {3,4} := by
  let P := fun V => trait W a V ∧ Priced D M F A κ V
  let Q := fun V γ => V ≤ mark M F γ
  have all (γ) (hγ : γ ∈ Δ) : ∃ V, P V ∧ Q V γ := by
    have := point_prime parameter (jetPoint M F γ)
    have hp : W ⊔ Ideal.span {a} ≤ mark M F γ :=
      sup_le (hon _ hγ).1 ((Ideal.span_singleton_le_iff_mem _).mpr (hon _ hγ).2)
    obtain ⟨V,hv,hsub⟩ := Ideal.exists_minimalPrimes_le hp
    exact ⟨V,⟨hv,h.atCurve V hv ⟨γ,hda hγ,hsub⟩⟩,hsub⟩
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P Q 1 (fun V => κ * mass D.shape V {4}) _ all
  · intro V hv E he ha
    rcases hv with ⟨hv,pc⟩
    unfold trait at hv
    have dv := next_dim h.prime h.proper hv
    rw [h.dim] at dv
    have bv := after_prime h.prime (d := 1) bw h.proper hv.le
    rw [one_mul]
    exact pc.count rule hm cov hv.isPrime (by omega) bv (he.trans hda) (he.trans hd) ha
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ h.rate
    have ho := divisor D.shape W {4} 3 h.prime (by decide) bw
      a (D.fits _ h.valid) h.proper T id (fun _ => 1) (Set.injOn_id _) (fun V hv =>
        ⟨(ht V hv).1,by simpa using one_le_localLength (ht V hv).1⟩)
    simpa using ho

end Rect

end
end Koala7054

end RectPlan7054

section RectPrepared7054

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


/-- Each component can use a different cut and a different local length. -/
def Prepared (D : Bounds) (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (A : Finset K) (κ : ℚ) (f r s : Poly5)
    (W : Ideal Poly5) :=
  ∃ hw : (triple f r s).IsMinimalPrime W, ∃ (n : ℕ) (a : Poly5),
    (n : ℕ∞) ≤ localLength (triple f r s) W hw.isPrime ∧
    Plan D M F A (κ * n) W a ∧
    ∀ γ ∈ A, W ≤ mark M F γ → a ∈ mark M F γ

theorem prepared_estimate (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (cov : leClass4 unitClass4 (D.c 0)) (cp : Cuts D f r s) (hk : 0 ≤ κ)
    (hd : Δ ⊆ Γ) (hda : Δ ⊆ A)
    (ho : ∀ γ ∈ Δ, ∃ W, Prepared D M F A κ f r s W ∧ W ≤ mark M F γ) :
    (Δ.card : ℚ) ≤ κ * (volume D.c D.b : ℚ) := by
  let P := Prepared D M F A κ f r s
  have ex : ∀ W, P W → ∃ n : ℕ, ∃ a : Poly5, ∃ hw : (triple f r s).IsMinimalPrime W,
      (n : ℕ∞) ≤ localLength (triple f r s) W hw.isPrime ∧
      Plan D M F A (κ * n) W a ∧ ∀ γ ∈ A, W ≤ mark M F γ → a ∈ mark M F γ := by
    rintro W ⟨hw,n,a,h1,h2,h3⟩
    exact ⟨n,a,hw,h1,h2,h3⟩
  choose! n a data using ex
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P (fun W γ => W ≤ mark M F γ) 1
    (fun W => κ * ((n W : ℚ) * mass D.shape W {3,4})) _ ho
  · intro W hw E he hs
    obtain ⟨hmin,_,hp,ha⟩ := data W hw
    rw [one_mul,←mul_assoc]
    exact hp.count rule hm cov (Bound.mono hmin.le cp.reg.bound3) (he.trans hda) (he.trans hd)
      (fun γ hγ => ⟨hs _ hγ,ha _ (hda (he hγ)) (hs _ hγ)⟩)
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ hk
    refine cp.reg.charge D cp.hf cp.hr cp.hs T n ?_
    intro W hw
    obtain ⟨hw,h,_⟩ := data W (ht W hw)
    exact ⟨hw,h⟩

theorem prepared_jac (hw : (triple f r s).IsMinimalPrime W)
    {x y : Jets5} (hxy : Axes (liftIdeal W) x y)
    (hm : m < p7000) (hg : g < p7000)
    (hf : orderAt W m g f) (hr : orderAt W m g r) (hs : orderAt W m g s)
    (hp : Plan D M F A (κ * (((m+1)*(g+1) : ℕ) : ℚ)) W a)
    (ha : ∀ γ ∈ A, W ≤ mark M F γ → a ∈ mark M F γ) :
    Prepared D M F A κ f r s W :=
  ⟨hw,(m+1)*(g+1),a,length3 hw.isPrime hxy hm hg hf hr hs,hp,ha⟩

end Rect

end
end Koala7054

end RectPrepared7054

section RectActive7054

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}


open Koala7049.Lift
open MvPolynomial
open Koala7000.StaticDiff (natCast_ne_zero_baseField)

/-- When the first seed is active on the projection and the second one
is active over that projection, both transverse directions are available. -/
lemma two_axes (hw : W.IsPrime) {p : Poly4}
    (hp : Polynomial.C p ∈ W) (hz : ∃ j < p7000, Polynomial.C (hasseZ4 j p) ∉ W)
    (lv : Live f W) (sf : Safe f) (hf : f ∈ W) :
    ∃ x y, Axes (liftIdeal W) x y := by
  let t := sInf {j : ℕ | Polynomial.C (hasseZ4 j p) ∉ W}
  obtain ⟨j,hj,hn⟩ := hz
  have ht : Polynomial.C (hasseZ4 t p) ∉ W :=
    Nat.sInf_mem (s := {j | Polynomial.C (hasseZ4 j p) ∉ W}) ⟨j,hn⟩
  have htj : t ≤ j := Nat.sInf_le (s := {j | Polynomial.C (hasseZ4 j p) ∉ W}) hn
  have pos : t ≠ 0 := by
    intro hh
    rw [hh,hasseZ4_zero] at ht
    exact ht hp
  have hsmall : t < p7000 := htj.trans_lt hj
  let u := hasseZ4 (t-1) p
  have hu : Polynomial.C u ∈ W := by
    by_contra h
    have : t ≤ t-1 := Nat.sInf_le (s := {j | Polynomial.C (hasseZ4 j p) ∉ W}) h
    omega
  have hz : Polynomial.C (pderiv 3 u) ∉ W := by
    unfold u
    rw [zstep,show t-1+1=t by omega,map_mul,map_natCast]
    intro hh
    have hunit := isUnit_iff_ne_zero.mpr (natCast_ne_zero_baseField (show 0 < t by omega) hsmall)
    have hunit' : IsUnit (t : Poly5) := by
      simpa only [map_natCast] using hunit.map (algebraMap BaseField Poly5)
    obtain ⟨v,hv⟩ := hunit'
    rw [←hv] at hh
    apply ht
    simpa using W.mul_mem_left (↑v⁻¹ : Poly5) hh
  obtain ⟨v,hv,hv'⟩ := lv.transverse sf hf
  have hwl : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hx : base u ∈ liftIdeal W := mem_pack.mpr hu
  have hy : pack BaseField v ∈ liftIdeal W := mem_pack.mpr hv
  have hux : pderiv 3 (base u) ∉ liftIdeal W := by
    change pderiv (3 : Fin 4).castSucc (base u) ∉ liftIdeal W
    rw [deriv_base,base,liftIdeal,mem_pack]
    exact hz
  have hvy : pderiv 4 (pack BaseField v) ∉ liftIdeal W := by
    rw [pack_v,liftIdeal,mem_pack,←Polynomial.hasseDeriv_one]
    exact hv'
  have hd : pderiv 4 (base u) = 0 := by
    rw [base,pack_v,Polynomial.derivative_C,map_zero]
  refine ⟨_,_,transverse hwl hx hy ?_⟩
  rw [jac,hd,zero_mul,sub_zero]
  exact fun hh => (hwl.mem_or_mem hh).elim hux hvy

end Rect

end
end Koala7054

end RectActive7054
