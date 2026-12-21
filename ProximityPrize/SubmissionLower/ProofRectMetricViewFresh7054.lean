import ProximityPrize.SubmissionLower.ProofRectMetricPoolSurface7054
import ProximityPrize.SubmissionLower.ProofRectRideOrder7054
import ProximityPrize.SubmissionLower.LiftPlane7049
import ProximityPrize.SubmissionLower.GraphSurface7044
import ProximityPrize.SubmissionLower.Multiplicity7024
import ProximityPrize.SubmissionLower.LiftOrder7049

set_option autoImplicit false
set_option Elab.async false

section RectMetricViewFresh7054

set_option maxHeartbeats 845000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {h : ¬baseOf (dense M F A (c,a) b₀ e m) ⊥}

lemma groupPool.includes (h : ¬baseOf (dense M F A (c,a) b₀ e m) ⊥) (b : ℕ) (W : Ideal Poly5) :
    (central M F A c a b₀ e m h).floor ≤ ((groupPool b h).atV W).floor := by
  simp only [groupPool,unionPool]
  split
  · exact weightedRamp.mono (resting.sub b h) h
  exact le_rfl

lemma groupPool.marks (h : ¬baseOf (dense M F A (c,a) b₀ e m) ⊥) (b : ℕ) (hγ : γ ∈ A) :
    (groupPool b h).finish m (mark M F γ) := by
  simp only [Pool.finish,groupPool,unionPool]
  split
  next hv => exact dense.marks (show γ ∈ resting b h from mem_filter.mpr ⟨hγ,hv⟩)
  exact dense.marks hγ

lemma groupPool.fixed (h : ¬baseOf (dense M F A (c,a) b₀ e m) ⊥)
    (hv : frozenAt (central M F A c a b₀ e m h) b V) (hs : V ≤ W) :
    (groupPool b h).atV W = switched b h := by
  simp only [groupPool,unionPool,ite_eq_left (hv.rise hs)]

lemma groupPool.again (h : ¬baseOf (dense M F A (c,a) b₀ e m) ⊥)
    (hs : A ⊆ Γ) (hf : f ∈ dense M F A (c,a) b₀ e (2*(m-b)))
    (hc : ∀ k, HasCap4 (f.coeff k) (c,b₀)) (hp : b₀ < p7000)
    (ht : Visible f (mark M F γ)) (hγ : γ ∈ A) (hl : V ≤ mark M F γ)
    (hv : Second (central M F A c a b₀ e m h) d b V) (hw : V ≤ W)
    (hb : baseOf (((groupPool b h).atV W).floor b) V) :
    movingAt (liftIdeal V) 4 := by
  by_contra hm
  have hr := hv.frozenAt hm (fun _ _ hx => lt_of_le_of_lt hx.1.deg hp)
  rw [groupPool.fixed h hr hw] at hb
  obtain ⟨k,hk⟩ := ht
  exact hm (hk.rev (hs hγ) (lt_of_le_of_lt (slice_degree (hc k)) hp) hl
    (hb _ (dual_mem hs h hf (hc k))))


end Ladder
end Rect

end
end Koala7054

end RectMetricViewFresh7054

section RectMetricViewPermit7054

set_option maxHeartbeats 1550000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

def cloud (R₀ : Ramp) (d b : ℕ) (P : Ideal Poly5) :=
  ∃ W, Second R₀ d b W ∧ Grounded W ∧ (∃ x y, Axes (liftIdeal W) x y) ∧ W ≤ P

lemma groupPool.allowed (h : ¬baseOf (dense M F A (cutBox d₀ w a) b₀ e m) ⊥)
    (hs : A ⊆ Γ) (hγ : γ ∈ A)
    (hf : f ∈ dense M F A (cutBox d₀ w a) b₀ e (2*(m-b)))
    (hc : ∀ k, HasCap4 (f.coeff k) (cutBox d₀ w b₀))
    (ht : Visible f (mark M F γ))
    (hq : Polynomial.C q ∈ dense M F A (cutBox d₀ w a) b₀ e (m-b))
    (hr : Signal q (mark M F γ))
    (hd : d ≤ b) (he : 0 < e) (hn : 2*((m-b)+1) ≤ g+1) (hg : g < p7000)
    (hw : w ≤ g+g) (hx : d₀+a+b₀ < p7000)
    (hu : Tuned (dense M F A (cutBox d₀ w a) b₀ e (m-b)) d₀ w a b₀ g g)
    (ha : OpenAt (weightedRamp M F A (cutBox d₀ w a) b₀ e m h) 4 d (mark M F γ))
    (hz : ¬cloud (weightedRamp M F A (cutBox d₀ w a) b₀ e m h) d b (mark M F γ)) :
    Allowed (groupPool b h) m d b (mark M F γ) := by
  refine ⟨groupPool.marks h b hγ,?_⟩
  intro W hW
  have hi := groupPool.includes h b W
  refine ⟨fun V hp hl hc hv => ha V hp (hl.trans hW) hc (fun f hf => hv f (hi _ hf)),?_⟩
  intro V hp hl hd' hb
  have hl' := hl.trans hW
  have ht' : baseOf ((weightedRamp M F A (cutBox d₀ w a) b₀ e m h).floor b) V :=
    fun f hf => hb f (hi _ hf)
  have hs' : Second (weightedRamp M F A (cutBox d₀ w a) b₀ e m h) d b V :=
    ⟨hp,le_antisymm (Nat.le_of_not_gt fun hl =>
      ha V hp hl' hl (base_weaken ht' hd)) hd',ht',ha.along hl',hd⟩
  have hm := groupPool.again h hs hf hc (by omega) ht hγ hl' hs' hl hb
  have hcq : HasCap4 q (cutBox d₀ w a) := by simpa using hq.1.cap 0
  have hv := (hr.along hl').cross hp ((slice_degree hcq).trans_lt (by omega)) (ht' _ hq) hm
  exact hz ⟨V,hs',(hu.no_peak hp hs'.dim he hn hg hw hx ht').resolve_left (not_not.mpr hv),
    hv,hl'⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricViewPermit7054

section RectMetricViewUnivariate7054

set_option maxHeartbeats 845000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

lemma power_up {s : Type} [Fintype s] {p : MvPolynomial s BaseField}
    {t : s →₀ ℕ} (ht : t ∈ p.support) (i : s) : t i ≤ p.degreeOf i := by
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f:=fun m => m i) ht

lemma just_seed (h : p ≠ 0) (h0 : p.degreeOf 0 = 0)
    (h1 : p.degreeOf 1 = 0) (h2 : p.degreeOf 2 = 0)
    (hv : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) : Δ.card ≤ p.degreeOf 3 := by
  let f : Polynomial BaseField := ∑ m ∈ p.support, Polynomial.monomial (m 3) (p.coeff m)
  have hu (m) (hm : m ∈ p.support) : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((power_up hm _).trans_eq h0),
      Nat.eq_zero_of_le_zero ((power_up hm _).trans_eq h1),
      Nat.eq_zero_of_le_zero ((power_up hm _).trans_eq h2)⟩
  have he : Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) f = p := by
    unfold f
    rw [←Polynomial.coe_eval₂RingHom,map_sum]
    conv_rhs => rw [←p.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨e0,e1,e2⟩ := hu m hm
    rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_four,e0,e1,e2]
    simp
  have hn : f ≠ 0 := fun hz => h (by rw [←he,hz,Polynomial.eval₂_zero])
  have hd : f.natDegree ≤ p.degreeOf 3 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (power_up hm 3)
  let z := fun γ => jetPoint M F γ 3
  have hi : Function.Injective z := by
    intro a b hab
    apply Koala7000.StaticDiff.label_injective M
    apply (algebraMap K K1_14.L).injective
    apply Polynomial.C_injective
    exact IsFractionRing.injective (Polynomial K1_14.L) BaseField hab
  have hr : Δ.image z ⊆ f.roots.toFinset := by
    intro v hv'
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hv'
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
    specialize hv γ hγ
    rw [←he] at hv
    suffices ∀ q : Polynomial BaseField, eval (jetPoint M F γ)
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) = q.eval (z γ) by
      rwa [this] at hv
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add,map_add,ha,hb,Polynomial.eval_add]
    | monomial n c => simp [z,Polynomial.eval_monomial]
  have hcard := card_le_card hr
  rw [card_image_of_injective _ hi] at hcard
  exact hcard.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hd))


end Ladder
end Rect

end
end Koala7054

end RectMetricViewUnivariate7054

section RectMetricViewTangent7054

set_option maxHeartbeats 1310000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

lemma just_single (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140)
    (h : Irreducible p) (h0 : p.degreeOf 0 ≤ k)
    (h1 : p.degreeOf 1 = 0) (h2 : p.degreeOf 2 = 0)
    (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    Δ.card ≤ 20*k*p.degreeOf 3 + p.degreeOf 0 := by
  by_cases hn : p.degreeOf 0 = 0
  · exact (just_seed h.ne_zero hn h1 h2 hv).trans <|
      (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
  have hc : HasCap4 p ((p.degreeOf 0,0,0,0),p.degreeOf 3) := by
    intro t ht
    have e1 := power_up ht 1
    have e2 := power_up ht 2
    have e0 := power_up ht 0
    exact ⟨power_up ht 3,by simp;omega,by simp;omega,by simp;omega,by simp;omega⟩
  have hh : 10 * Δ.card ≤ 198*p.degreeOf 0*p.degreeOf 3 + 10*p.degreeOf 0 := by
    exact_mod_cast tang_bound M F hm.lo hm.hi h h1 h2 (Nat.pos_of_ne_zero hn) (h0.trans hk') hc hs hv
  have := Nat.mul_le_mul_right (p.degreeOf 3) (show 198*p.degreeOf 0 ≤ 10*(20*k) by omega)
  rw [mul_assoc 10] at this
  omega

lemma just_plane (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140)
    (h : p ≠ 0) (h0 : p.degreeOf 0 ≤ k)
    (h1 : p.degreeOf 1 = 0) (h2 : p.degreeOf 2 = 0)
    (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    Δ.card ≤ 20*k*p.degreeOf 3 + p.degreeOf 0 := by
  induction p using UniqueFactorizationMonoid.induction_on_prime generalizing Δ with
  | h₁ => exact absurd rfl h
  | h₂ u hu =>
    have h0 : Δ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ =>
      (hu.map (eval (jetPoint M F γ))).ne_zero (hv γ hγ)
    simp [h0]
  | h₃ r q hr hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero hr] at h0 h1 h2
    let S := Δ.filter fun γ => eval (jetPoint M F γ) q = 0
    let T := Δ.filter fun γ => ¬ eval (jetPoint M F γ) q = 0
    have hS : S ⊆ Δ := filter_subset _ _
    have hT : T ⊆ Δ := filter_subset _ _
    have hq' := just_single (F:=F) hm hk hk' hq.irreducible (by omega) (by omega)
      (by omega) (Subset.trans hS hs) (fun _ h => (mem_filter.mp h).2)
    have hr' := ih hr (by omega) (by omega) (by omega) (Subset.trans hT hs) (by
      intro γ hγ
      have ht := hv γ (hT hγ)
      rw [map_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left (mem_filter.mp hγ).2)
    have hc : S.card + T.card = Δ.card := card_filter_add_card_filter_not _
    simp only [degreeOf_mul_eq hq.ne_zero hr,mul_add]
    omega


end Ladder
end Rect

end
end Koala7054

end RectMetricViewTangent7054

section RectMetricViewSee7054

set_option maxHeartbeats 1270000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

lemma spec_lives (hx : x ≠ 0) (hd : x.totalDegree < p7000) :
    specFrob ((pack BaseField).symm x) ≠ 0 := by
  intro h
  have hg : graph parameter ∣ (pack BaseField).symm x := by
    have h' : Polynomial.eval parameter ((pack BaseField).symm x) = 0 := h
    simpa [h',graph] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p:=(pack BaseField).symm x) (a:=parameter))
  have hv := map_dvd (pack BaseField) hg
  rw [AlgEquiv.apply_symm_apply] at hv
  obtain ⟨z,rfl⟩ := hv
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx),
    graph,map_sub,pack_X,pack_C,parameter,map_pow,rename_X] at hd
  have hl := totalDegree_sub (MvPolynomial.X 4 : Jets5)
    (MvPolynomial.X 4 - MvPolynomial.X 3 ^ p7000)
  rw [sub_sub_cancel,totalDegree_X_pow,totalDegree_X] at hl
  exact (show ¬p7000 ≤ 1 by decide)
    ((le_max_iff.mp hl).resolve_right (by exact not_le.mpr (lt_of_le_of_lt (Nat.le_add_right _ _) hd)))

lemma count_generator (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140)
    (h : x ≠ 0) (hd : x.totalDegree < p7000)
    (h0 : x.degreeOf 0 ≤ k) (h1 : x.degreeOf 1 = 0) (h2 : x.degreeOf 2 = 0)
    (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, x ∈ liftIdeal (mark M F γ)) :
    Δ.card ≤ 20*k*(x.degreeOf 3+x.degreeOf 4*p7000) + x.degreeOf 0 := by
  have hc : Size ((pack BaseField).symm x) (cutBox (x.degreeOf 0) 0 (x.degreeOf 3)) (x.degreeOf 4) := by
    apply unbox
    intro t ht
    have ht1 := power_up ht 1
    have ht2 := power_up ht 2
    have ht0 := power_up ht 0
    exact ⟨by omega,by omega,power_up ht 3,power_up ht 4⟩
  let q := specFrob ((pack BaseField).symm x)
  have hq := Koala7000.FloorBeforeFrob.specFrob_hasCap4 hc.deg hc.cap
  have hs' : q.degreeOf 0 ≤ x.degreeOf 0 ∧ q.degreeOf 1 = 0 ∧ q.degreeOf 2 = 0 := by
    simp only [q,degreeOf_eq_sup] at *
    refine ⟨Finset.sup_le fun m ht => ?_,Nat.eq_zero_of_le_zero (Finset.sup_le fun m ht => ?_),
      Nat.eq_zero_of_le_zero (Finset.sup_le fun m ht => ?_)⟩
    · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hq m ht).2.2.2.2)
    · exact (Nat.le_add_right _ _).trans (hq m ht).2.2.1
    exact (hq m ht).2.1
  have hz : ∀ γ ∈ Δ, eval (jetPoint M F γ) q = 0 := by
    intro γ hγ
    have hf := hv γ hγ
    rw [←(pack BaseField).apply_symm_apply x,mem_pack,mark,point,mem_locus] at hf
    exact RingHom.mem_ker.mp hf
  have hh := just_plane hm hk hk' (spec_lives h hd) (hs'.1.trans h0) hs'.2.1 hs'.2.2 hs hz
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (slice_degree hq)) hs'.1)


end Ladder
end Rect

end
end Koala7054

end RectMetricViewSee7054

section RectMetricViewAggregate7054

set_option maxHeartbeats 845000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

def lineFee (k : ℕ) (x : Jets5) := 20*k*(x.degreeOf 3+x.degreeOf 4*p7000)+x.degreeOf 0

lemma lineFee.product (hx : x ≠ 0) (hy : y ≠ 0) (k d : ℕ) :
    lineFee k (x^d*y) = d*lineFee k x + lineFee k y := by
  simp only [lineFee,degreeOf_mul_eq (pow_ne_zero _ hx) hy,degreeOf_pow_eq _ _ _ hx]
  ring

def charged (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (k d : ℕ) (y : Jets5) (γ : K) :=
  ∃ x : Jets5, Prime x ∧ x.totalDegree < p7000 ∧
    x.degreeOf 0 ≤ k ∧ x.degreeOf 1 = 0 ∧ x.degreeOf 2 = 0 ∧
    x ∈ liftIdeal (mark M F γ) ∧ x^d ∣ y

lemma aggregate_fee (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140)
    (h : y ≠ 0) (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, charged M F k d y γ) :
    d*Δ.card ≤ lineFee k y := by
  induction Δ using Finset.strongInductionOn generalizing y
  rename_i Δ ih
  by_cases hn : Δ.Nonempty
  · obtain ⟨γ,hγ⟩ := hn
    obtain ⟨x,hp,hd,h0,h1,h2,hx,z,rfl⟩ := hv γ hγ
    let S := Δ.filter fun δ => x ∈ liftIdeal (mark M F δ)
    let T := Δ.filter fun δ => ¬x ∈ liftIdeal (mark M F δ)
    have hS : S ⊆ Δ := filter_subset _ _
    have hT : T ⊆ Δ := filter_subset _ _
    have ht : T ⊂ Δ :=
      ⟨hT,fun he => (mem_filter.mp (he hγ)).2 hx⟩
    have hc : S.card + T.card = Δ.card := card_filter_add_card_filter_not _
    have hq : S.card ≤ lineFee k x := count_generator (F:=F) hm hk hk' hp.ne_zero hd h0 h1 h2
      (Subset.trans hS hs) (fun _ h => (mem_filter.mp h).2)
    rw [←hc,mul_add,lineFee.product hp.ne_zero (right_ne_zero_of_mul h)]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ hq)
      (ih T ht (right_ne_zero_of_mul h) (Subset.trans hT hs) ?_)
    intro δ hδ
    obtain ⟨r,hr,hd',h0',h1',h2',hm',hh⟩ := hv δ (hT hδ)
    refine ⟨r,hr,hd',h0',h1',h2',hm',hr.pow_dvd_of_dvd_mul_left _ ?_ hh⟩
    intro hdiv
    obtain ⟨u,hu⟩ := hr.dvd_of_dvd_pow hdiv
    exact (mem_filter.mp hδ).2 (by rw [hu];exact Ideal.mul_mem_right _ _ hm')
  simp [Finset.not_nonempty_iff_eq_empty.mp hn]


end Ladder
end Rect

end
end Koala7054

end RectMetricViewAggregate7054

section RectMetricViewBright7054

set_option maxHeartbeats 845000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

def Lit (U : System) (P : Ideal Poly5) := ∃ r ∈ U, Visible r P

lemma Lit.wake {U : System} (h : Lit U V) (hl : W ≤ V)
    (hp : W.IsPrime) (hb : baseOf U W)
    (hs : ∀ f ∈ U, Size f (c,a) b) (hd : a < p7000) (he : b < p7000) :
    awake (liftIdeal W) := by
  by_cases hh : movingAt (liftIdeal W) 4
  · exact .inr hh
  obtain ⟨r,hr,i,hi⟩ := h
  obtain ⟨x,hx,hz,_⟩ := (hi.along hl).axes hp ((slice_degree ((hs r hr).cap i)).trans_lt hd)
    (frozen_coeff hp hh (hb r hr) ((hs r hr).deg.trans_lt he) i)
  exact .inl ⟨x,hx,hz⟩

lemma Deep.large (h : Deep R₀ e m) (hd : d ≤ m) (hl : d < p7000)
    (hp : V.IsPrime) (hb : baseOf (R₀.floor d) V)
    (hs : liftIdeal V = Ideal.span {x}) (ha : awake (liftIdeal V))
    (hf : f ∈ R₀.floor 0) : x^(d+1) ∣ pack BaseField f := by
  have hw : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  have ht (i : Fin 5) (hi : stepWt e i = 1) (hm : movingAt (liftIdeal V) i) :
      x^(d+1) ∣ pack BaseField f := by
    apply hyper_pow hw hs hm hl
    intro k hk
    rw [←iterateD_copies]
    exact h hd hb hf _ (by rw [wordWt_copies,hi];omega)
  exact ha.elim (ht 3 rfl) (ht 4 rfl)

lemma lineFee.cap (hf : Size f (cutBox d₀ w a) b₀) :
    lineFee k (pack BaseField f) ≤ 20*k*(a+b₀*p7000)+d₀ := by
  unfold lineFee
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ ?_))) ?_
  · rw [degreeOf_eq_sup];exact Finset.sup_le (fun _ hm => (box5 hf hm).2.2.2.1)
  · rw [degreeOf_eq_sup];exact Finset.sup_le (fun _ hm => (box5 hf hm).2.2.2.2)
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro r hr
  have := (box5 hf hr).1
  omega


end Ladder
end Rect

end
end Koala7054

end RectMetricViewBright7054

section RectMetricViewHorizon7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

lemma TwinTuned.expense (h : ¬baseOf (dense M F A (cutBox d₀ w a) b₀ e m) ⊥)
    (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140) (hy : d₀ ≤ (g+1)*k)
    (hd : d ≤ m) (hl : d < p7000) (hg : g < p7000) (he : 0 < e)
    (hw : w/2 ≤ g) (hn : 2*((m-d)+1) ≤ g+1) (hx : d₀+a+b₀ < p7000)
    (ht : TwinTuned (dense M F A (cutBox d₀ w a) b₀ e (m-d)) d₀ w a b₀ g)
    (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, Lit (dense M F A (cutBox d₀ w a) b₀ e (m-d)) (mark M F γ))
    (ho : ∀ γ ∈ Δ, ¬OpenAt (weightedRamp M F A (cutBox d₀ w a) b₀ e m h) 4 d (mark M F γ)) :
    (d+1)*Δ.card ≤ 20*k*(a+b₀*p7000)+d₀ := by
  let R := weightedRamp M F A (cutBox d₀ w a) b₀ e m h
  obtain ⟨f,hf,hf'⟩ : ∃ f ∈ dense M F A (cutBox d₀ w a) b₀ e m, f ≠ 0 := by
    by_contra! hu
    exact h (fun z hz => Ideal.mem_bot.mpr (hu z hz))
  have hf0 : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hf')
  refine le_trans (aggregate_fee (F:=F) hm hk hk' hf0 hs ?_) (lineFee.cap hf.1)
  intro γ hγ
  have hh := ho γ hγ
  unfold OpenAt at hh
  push Not at hh
  obtain ⟨V,hp,hv',hd',hb⟩ := hh
  have ha := (hv _ hγ).wake hv' hp hb ht.1.size (by omega) (by omega)
  have hh' := le_antisymm (Ramp.cap_bot hb hp) hd'
  obtain ⟨x,hx',hx0,hx1,hx2,hx3,hx4,_⟩ := ht.low hp hh' hb ha hg he hw hn hx
  have hx5 : x.degreeOf 0 ≤ k :=
    Nat.le_of_mul_le_mul_left (hx4.trans hy) (Nat.succ_pos _)
  have hP : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  have hx6 : Prime x := (Ideal.span_singleton_prime hx0).mp (hx' ▸ hP)
  have hx7 : x ∈ liftIdeal V := hx'.symm ▸ Ideal.mem_span_singleton_self x
  exact ⟨x,hx6,hx1,hx5,hx2,hx3,Ideal.map_mono hv' hx7,
    Deep.large (weightedRamp.deep h) hd hl hp hb hx' ha hf⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricViewHorizon7054

section RectMetricFieldValuation7054

set_option maxHeartbeats 880000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

lemma high.weaken (hx : high J e m x) (hn : n ≤ m) : high J e n x :=
  fun w hw => hx w (hw.trans_le hn)

lemma high.sum (hx : high J e m x) (hy : high J e m y) : high J e m (x+y) := by
  intro w hw
  rw [iterateD_add]
  exact J.add_mem (hx w hw) (hy w hw)

lemma high.negate (hx : high J e m x) (he : 0 < e) : high J e m (-x) := by
  convert hx.mul he (-1) using 1
  ring

lemma high.remove (hx : high J e m x) (he : 0 < e) (hy : high J e m y) : high J e m (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.sum (hy.negate he)

lemma high.addOrder (hx : high J e m x) (hy : high J e n y) : high J e (m+n) (x*y) := by
  intro w
  induction w using List.reverseRecOn generalizing m n x y with
  | nil =>
    intro h
    change 0 < m+n at h
    rcases Nat.eq_zero_or_pos m with h0|hm
    · exact J.mul_mem_left _ (hy.here (by omega))
    exact J.mul_mem_right _ (hx.here hm)
  | append_singleton w i ih =>
    intro hw
    rw [wordWt_append] at hw
    simp only [wordWt,List.map_singleton,List.sum_singleton] at hw
    rw [iterateD_append,iterateD,iterateD,pderiv_mul,iterateD_add]
    exact J.add_mem (ih (hx.step i) hy (by unfold wordWt;omega))
      (ih hx (hy.step i) (by unfold wordWt;omega))

lemma high.repeated (hx : high J e m x) (u : Fin 5) (i : ℕ) :
    high J e (m-i*stepWt e u) ((pderiv u)^[i] x) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,←Nat.sub_sub]
    exact ih.step u

def exactAt (J : Ideal Jets5) (e m : ℕ) (x : Jets5) := high J e m x ∧ ¬high J e (m+1) x

lemma exactAt.find (h : ¬high J e (m+1) x) : ∃ i ≤ m, exactAt J e i x := by
  induction m with
  | zero => exact ⟨0,le_rfl,(fun w hw => (Nat.not_lt_zero _ hw).elim),h⟩
  | succ m ih =>
    by_cases hm : high J e (m+1) x
    · exact ⟨m+1,le_rfl,hm,h⟩
    obtain ⟨j,hj,he⟩ := ih hm
    exact ⟨j,by omega,he⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldValuation7054
