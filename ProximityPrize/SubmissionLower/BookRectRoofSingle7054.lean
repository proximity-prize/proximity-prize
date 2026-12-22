import ProximityPrize.SubmissionLower.BookRectRoofShape7054
import ProximityPrize.SubmissionLower.BookRectSection7054
import ProximityPrize.SubmissionLower.BookRectMetricFieldAux7054
import ProximityPrize.SubmissionLower.BookFullRounded7054

set_option autoImplicit false
set_option Elab.async false

section RectRoofSingle7054

set_option maxHeartbeats 1300000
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


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Koala7000.Cascade26A (exactClass4_one exactClass4_pow exactClass4_le_of_dvd
  leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {S p : Poly4} {A : Factors S} {r : ℕ} {T : ℚ}

open Rect
variable {u del} {M : P1.ModelAt 35523 u del} {Γ Δ : Finset K} {F : P1.FamilyAt 178846 M Γ}


lemma cp_small (hm : RangeOK M) : cpConst (b7000 + M.overhead.toNat) ≤ 600000 := by
  have hv := hm.hi
  unfold cpConst n7000 T7000 b7000
  rw [max_le_iff,max_le_iff]
  refine ⟨by decide,by omega,?_⟩
  apply le_trans (b:=12+599988) _ (by decide)
  apply Nat.add_le_add_left
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

def amount (P : Cap4) (T : ℚ) := (2710000+3*T)*(J4 P:ℚ)+extra P P T

def peak (M : P1.ModelAt 35523 u del) : ℚ :=
  let k := b7000+M.overhead.toNat
  ((k:ℚ)+1)*k

lemma surface (hm : RangeOK M) (ht : peak M ≤ T)
    (hk : Cstat (b7000+M.overhead.toNat) ≤ 542000)
    (hi : Irreducible p) (hd : (exactCap4 p).1 < p7000)
    (hz : IsZFree p) (hw : TrueWeightLT p (b7000+M.overhead.toNat) p7000)
    (hs : Δ ⊆ Γ) (ho : ∀ γ ∈ Δ, MvPolynomial.eval (staticJetPoint M F γ) p = 0) :
    (Δ.card:ℚ) ≤ amount (exactCap4 p) T := by
  let P := exactCap4 p
  have hch : Chamber4 P := chamber4_exactCap4 _
  have hj : (0:ℚ) ≤ J4 P := by exact_mod_cast J4_nonneg hch
  have hq : (0:ℚ) ≤ M4 P P ray3 := by exact_mod_cast M4_nonneg hch hch chamber4_ray3
  have h₁ : 0 ≤ peak M := by unfold peak;dsimp;positivity
  have h₂ := h₁.trans ht
  have h₃ : 0 ≤ 2*T*(M4 P P ray3:ℚ) := by positivity
  have h₄ : 0 ≤ 600000*(P.1:ℚ)*P.1 := by positivity
  by_cases hu : 1 ≤ P.2.2.1
  · have hE : 1 ≤ p.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact hu
    refine (Koala7044.Graph.graph_surface_bound M F hm.lo (hm.hi.trans (by decide)) hch hu hd hi
      (hasCap4_exactCap4 hz) hE hw hs ho).trans ?_
    change Koala7044.Graph.total P _ ≤ amount P T
    unfold amount extra Koala7044.Graph.total Koala7044.Graph.mix
    push_cast
    have h5 := mul_le_mul_of_nonneg_right (show (Cstat (b7000+M.overhead.toNat):ℚ) ≤ 542000
      by exact_mod_cast hk) hj
    have h6 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 3*(J4 P:ℚ)+2*(M4 P P ray3:ℚ))
    unfold peak at h6
    push_cast at h6
    linarith only [h5,h6,h₄]
  · have hc : HasCap4 p ((P.1,P.1,0,P.1),0) := by
      refine hasCap4_mono (c1 := (P,0)) ?_ (hasCap4_exactCap4 hz)
      unfold Chamber4 at hch
      simp only [leClass4,leCap4]
      omega
    refine (static_lower_count M F hm.lo (hm.hi.trans (by decide)) hd hi.ne_zero hc hs ho).trans ?_
    have h5 := mul_le_mul_of_nonneg_right (show (cpConst (b7000+M.overhead.toNat):ℚ) ≤ 600000
      by exact_mod_cast cp_small hm) (sq_nonneg (P.1:ℚ))
    have h6 : 0 ≤ (2710000+3*T)*(J4 P:ℚ) := by positivity
    change _ ≤ amount P T
    unfold amount extra
    change (cpConst _:ℚ) * (P.1:ℚ)^2 ≤ _
    linarith only [h5,h6,h₃]

end Roof

end
end Koala7054

end RectRoofSingle7054

section RectRoofGroup7054

set_option maxHeartbeats 1120000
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


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Koala7000.Cascade26A (exactClass4_one exactClass4_pow exactClass4_le_of_dvd
  leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {S p : Poly4} {A : Factors S} {r : ℕ} {T : ℚ}

open Rect
variable {u del} {M : P1.ModelAt 35523 u del} {Γ Δ : Finset K} {F : P1.FamilyAt 178846 M Γ}


def weighted (M : P1.ModelAt 35523 u del) (S : Poly4) :=
  ∀ p : Poly4, Irreducible p → p ∣ S → TrueWeightLT p (b7000 + M.overhead.toNat) p7000

lemma group (hm : RangeOK M) (h : Chamber4 L) (hl : 0 < L.2.2.2)
    (hd : L.1 < p7000) (ht : peak M ≤ T)
    (hk : Cstat (b7000+M.overhead.toNat) ≤ 542000)
    (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (hw : weighted M S)
    (A : Factors S) (r : ℕ) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ p ∈ above A.s A.m r, MvPolynomial.eval (staticJetPoint M F γ) p = 0) :
    (Δ.card:ℚ) ≤ bill (G L T) (fun p => stake L (exactCap4 p)) (above A.s A.m r)
        + extra L L T / (r+1:ℚ)^2 := by
  let U := above A.s A.m r
  let meet := fun p : Poly4 => Δ.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) p = 0
  have he : Δ ⊆ U.biUnion meet := by
    intro γ hγ
    obtain ⟨p,hp,h₁⟩ := ho _ hγ
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hγ,h₁⟩⟩
  have h0 : 0 ≤ T := le_trans (by unfold peak;dsimp;positivity) ht
  refine (le_trans ?_ (add_le_add le_rfl (total_extra h h0 hn hc A r)))
  have hcard : (Δ.card:ℚ) ≤ ∑ p ∈ U, ((meet p).card:ℚ) := by
    exact_mod_cast (card_le_card he).trans card_biUnion_le
  apply hcard.trans
  unfold bill
  rw [←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' : p ∈ A.s := (mem_filter.mp hp).1
  have hi := A.irr _ hp'
  have hdv := A.dvd hp'
  have hz := isZFree_of_hasCap4 (hasCap4_mono
    (leClass4_trans (exactClass4_le_of_dvd hn hdv) (leClass4_exactClass4_of_hasCap4 hc))
      (hasCap4_exactClass4 _))
  exact (surface (F:=F) hm ht hk hi ((exact_le hn hc hdv).1.trans_lt hd) hz
    (hw _ hi hdv) ((filter_subset _ _).trans hs) (fun _ hγ => (mem_filter.mp hγ).2)).trans
    (add_le_add (stake_bound h hl h0 (chamber4_exactCap4 _)) le_rfl)

end Roof

end
end Koala7054

end RectRoofGroup7054

section RectRoofWeight7054

set_option maxHeartbeats 980000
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


namespace Roof
variable {D W d w a b x y : ℚ} {P L : Cap4}


open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Koala7000.Cascade26A (exactClass4_one exactClass4_pow exactClass4_le_of_dvd
  leClass4_exactClass4_of_hasCap4 hasCap4_exactClass4)
variable {S p : Poly4} {A : Factors S} {r : ℕ} {T : ℚ}

open Rect
variable {u del} {M : P1.ModelAt 35523 u del} {Γ Δ : Finset K} {F : P1.FamilyAt 178846 M Γ}


lemma weighted_of_free (hn : S ≠ 0) (hz : IsZFree S) {v : ℕ} (hv : v ≤ p7000)
    (hw : TrueWeightLT S (b7000+M.overhead.toNat) v) : weighted M S := by
  intro p hp hd
  obtain ⟨q,hq⟩ := hd
  have hc := hasCap4_exactCap4 hz
  have h₁ : IsZFree p := isZFree_of_hasCap4 (hasCap4_mono
    (leClass4_trans (exactClass4_le_of_dvd hn (show p ∣ S from ⟨q,hq⟩))
      (leClass4_exactClass4_of_hasCap4 hc)) (hasCap4_exactClass4 _))
  have h₂ : IsZFree q := isZFree_of_hasCap4 (hasCap4_mono
    (leClass4_trans (exactClass4_le_of_dvd hn (show q ∣ S from ⟨p,hq.trans (mul_comm _ _)⟩))
      (leClass4_exactClass4_of_hasCap4 hc)) (hasCap4_exactClass4 _))
  rw [hq] at hn hw
  obtain ⟨x,c,hc,he,hw⟩ := (trueWeightLT_of_dvd h₁ h₂ hp.ne_zero (right_ne_zero_of_mul hn) hw).1
  exact ⟨x,c,hc,he,fun m hm => (hw m hm).trans_le hv⟩

end Roof

end
end Koala7054

end RectRoofWeight7054

section RectMetricFieldKernel7054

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

open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_caps stripStaticContent5
  cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7000.Plucker
variable {τ v₀ : ℕ}

structure Split (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (d₀ w₀ a₀ b₀ τ v : ℕ) where
  S : Poly4
  f : Poly5
  sn : S ≠ 0
  sz : IsZFree S
  fn : f ≠ 0
  fac : Factors S
  weight : Roof.weighted M S
  prim : pureForm f
  total : leCap4 (addCap4 (exactCap4 S) (cap4OfPoly5 f)) (Slim.box d₀ w₀)
  szf : Size f (cap4OfPoly5 f,a₀) b₀
  credit : ∀ γ ∈ Γ, reserve (liftIdeal (mark M F γ)) τ (3*M.overhead.toNat) v
    (base S * pack BaseField f)

lemma split_of_stored (s : Contact.Stored M F d₀ w₀ a₀ b₀ τ v) (hle : b₀ ≤ a₀) :
    Nonempty (Split M F d₀ w₀ a₀ b₀ τ v) := by
  have ha : s.code ∈ TriWeightedAmbient d₀ w₀ w₀ (w₀/2) a₀ a₀
      (b7000+M.overhead.toNat) s.width := by
    intro m i j h
    exact s.span m i j (fun hx => h ⟨hx.1,⟨hx.2.1.1,hx.2.1.2.trans hle⟩,hx.2.2⟩)
  obtain ⟨S,f,hs,hz,hf,he,hpure,hsum,_,hall,hw⟩ :=
    stripStaticContent5 (by unfold b7000;omega) s.alive ha
  obtain ⟨A⟩ := factors_exist hs
  have hb := (sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ s.span)).1
  rw [he,Polynomial.natDegree_C_mul (p:=f) hs] at hb
  rw [cap4OfRow,min_eq_left (Nat.le_add_right _ _)] at hsum
  refine ⟨S,f,hs,hz,hf,A,Roof.weighted_of_free hs hz s.narrow hw,hpure,hsum,⟨hb,hall⟩,?_⟩
  intro γ hγ
  have hx := s.credit _ hγ
  rwa [Contact.entry,he,map_mul] at hx


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldKernel7054

section RectMetricFieldLoss7054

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

open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_caps stripStaticContent5
  cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7000.Plucker
variable {τ v₀ : ℕ}

variable {s : Split M F d₀ w₀ a₀ b₀ τ v} {T₁ B₁ G₁ : ℚ} {R₁ : ℕ → ℚ → Prop}

def Loss (Γ : Finset K) (P : K → Prop) (a : ℚ) :=
  ∀ Δ ⊆ Γ, (∀ γ ∈ Δ, ¬P γ) → (Δ.card:ℚ) ≤ a

lemma Loss.mono {P Q : K → Prop} (h : Loss Γ P κ) (hp : ∀ γ ∈ Γ, P γ → Q γ)
    (hq : κ ≤ κ') : Loss Γ Q κ' :=
  fun Δ hs ho => (h Δ hs (fun _ hγ hh => ho _ hγ (hp _ (hs hγ) hh))).trans hq

lemma Loss.combine {P Q : K → Prop} (h : Loss Γ P κ)
    (hq : ∀ Δ ⊆ Γ, (∀ γ ∈ Δ, P γ ∧ ¬Q γ) → (Δ.card:ℚ) ≤ κ') :
    Loss Γ Q (κ+κ') := by
  intro Δ hs ho
  have hx := h (Δ.filter fun γ => ¬P γ) ((filter_subset _ _).trans hs)
    (fun _ hγ => (mem_filter.mp hγ).2)
  have hy := hq (Δ.filter P) ((filter_subset _ _).trans hs)
    (fun _ hγ => ⟨(mem_filter.mp hγ).2,ho _ (mem_filter.mp hγ).1⟩)
  have he := card_filter_add_card_filter_not (s:=Δ) P
  rw [←he,Nat.cast_add,add_comm]
  exact add_le_add hx hy

lemma Loss.both {P Q : K → Prop} (h : Loss Γ P κ) (hq : Loss Γ Q κ') :
    Loss Γ (fun γ => P γ ∧ Q γ) (κ+κ') :=
  h.combine fun Δ hs ho => hq Δ hs (fun _ hγ hh => (ho _ hγ).2 ⟨(ho _ hγ).1,hh⟩)

lemma Loss.take {P : K → Prop} (h : Loss Γ P κ) :
    ∃ Δ ⊆ Γ, (∀ γ ∈ Δ, P γ) ∧ (Γ.card:ℚ) ≤ κ+Δ.card := by
  refine ⟨Γ.filter P,filter_subset _ _,fun _ hγ => (mem_filter.mp hγ).2,?_⟩
  have he := card_filter_add_card_filter_not (s:=Γ) P
  have hh : (Γ.card:ℚ) = ((Γ.filter P).card:ℚ) + (Γ.filter fun γ => ¬P γ).card :=
    by exact_mod_cast he.symm
  rw [hh,add_comm]
  exact add_le_add (h _ (filter_subset _ _) (fun _ hγ => (mem_filter.mp hγ).2)) le_rfl

lemma Room.width (h : Room L) : 0 < L.2.2.2 :=
  lt_of_lt_of_le (by decide : 0 < J0Class4.1.2.2.2) h.big.2.2.2

lemma Split.cap (s : Split M F d₀ w₀ a₀ b₀ τ v) (hc : leCap4 (exactCap4 s.S) L) :
    HasCap4 s.S (L,0) := hasCap4_mono (show leClass4 (exactCap4 s.S,0) (L,0) from ⟨hc,le_rfl⟩) (hasCap4_exactCap4 s.sz)

def Split.good (s : Split M F d₀ w₀ a₀ b₀ τ v) (r : ℕ) (γ : K) :=
  load s.fac (origin M F γ) ≤ r ∧ Visible s.f (mark M F γ)


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldLoss7054

section RectMetricFieldTicket7054

set_option maxHeartbeats 1610000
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

open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_caps stripStaticContent5
  cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7000.Plucker
variable {τ v₀ : ℕ}

variable {s : Split M F d₀ w₀ a₀ b₀ τ v} {T₁ B₁ G₁ : ℚ} {R₁ : ℕ → ℚ → Prop}

def overhead (L c : Cap4) (T : ℚ) (r : ℕ) :=
  Roof.extra L L T / (r+1:ℚ)^2 + 1100000*(J4 L:ℚ)/(r+1:ℚ) + 542000*(J4 c:ℚ)

theorem Split.find (h : Room L) (h' : Room c) (hm : RangeOK M) (ht : Roof.peak M ≤ T₁)
    (hc : leCap4 (exactCap4 s.S) L) (hf : leCap4 (cap4OfPoly5 s.f) c)
    (hr : Roof.Ladder G₁ B₁ R₁) (hg : Roof.G L T₁ ≤ G₁) :
    ∃ r C, R₁ r C ∧ Loss Γ (s.good r) (C + overhead L c T₁ r) := by
  have hT : 0 ≤ T₁ := le_trans (by unfold Roof.peak;dsimp;positivity) ht
  have hx := s.cap hc
  obtain ⟨r,C,hR,hC⟩ := (hr.mono hg).find (fun p _ => Roof.stake_pos h.ok (exactCap4 p))
    (Roof.stake_total h.ok h.width s.sn hx s.fac) (Roof.G_pos h.ok h.width hT)
  refine ⟨r,C,hR,?_⟩
  have h₁ : Loss Γ (fun γ => mild s.fac r (origin M F γ))
      (C + Roof.extra L L T₁ / (r+1:ℚ)^2) := by
    intro Δ hs ho
    apply le_trans _ (add_le_add hC le_rfl)
    apply Roof.group (F:=F) hm h.ok h.width (h.low.trans_lt (by decide)) ht
      (constant_le hm) s.sn hx s.weight s.fac r hs
    intro γ hγ
    have he := ho γ hγ
    unfold mild at he
    push Not at he
    obtain ⟨p,hp,hi,hm⟩ := he
    exact ⟨p,mem_filter.mpr ⟨hp,hm⟩,hi⟩
  have h₂ : Loss Γ (fun γ => load s.fac (origin M F γ) ≤ r)
      (C + Roof.extra L L T₁ / (r+1:ℚ)^2 + 1100000*(J4 L:ℚ)/(r+1:ℚ)) := by
    refine h₁.combine fun Δ hs ho => (le_div_iff₀ (by positivity)).mpr ?_
    rw [mul_comm]
    exact overload_total (F:=F) h hm s.sn hx s.fac hs
      (fun γ hγ => ⟨(ho γ hγ).1,lt_of_not_ge (ho γ hγ).2⟩)
  have h₃ : Loss Γ (fun γ => Visible s.f (mark M F γ)) (542000*(J4 c:ℚ)) := by
    intro Δ hs ho
    exact s.prim.price h' hm s.fn (fun j => hasCap4_mono
      (show leClass4 (cap4OfPoly5 s.f,a₀) (c,a₀) from ⟨hf,le_rfl⟩) (s.szf.2 j)) hs ho
  unfold overhead
  rw [←add_assoc,←add_assoc]
  exact h₂.both h₃


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldTicket7054

section RectMetricFieldGrant7054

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

open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_caps stripStaticContent5
  cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7000.Plucker
variable {τ v₀ : ℕ}

variable {s : Split M F d₀ w₀ a₀ b₀ τ v} {T₁ B₁ G₁ : ℚ} {R₁ : ℕ → ℚ → Prop}

structure Grant (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (A : Finset K) (L : Cap4) (a b e q₀ t : ℕ) (f : Poly5) : Prop where
  deep : f ∈ dense M F A (L,a) b e q₀ t
  lit : ∀ γ ∈ A, Visible f (mark M F γ)

theorem Split.grant {q₀ : ℕ} (h : Room L) (hc : leCap4 (exactCap4 s.S) L)
    (hf : leCap4 (cap4OfPoly5 s.f) c) (hs : A ⊆ Γ) (hg : ∀ γ ∈ A, s.good r γ)
    (ht : 0 < τ) (hq : 0 < q₀) (he : 0 < e) (hl : v < p7000)
    (hb : τ*r + spend τ (3*M.overhead.toNat) e q₀ t ≤ v) :
    Grant M F A c a₀ b₀ e q₀ t s.f := by
  have hr : r < p7000 :=
    calc
      _ ≤ τ*r := Nat.le_mul_of_pos_left r ht
      _ ≤ v := (Nat.le_add_right _ _).trans hb
      _ < _ := hl
  refine ⟨⟨s.szf.mono ⟨hf,le_rfl⟩ le_rfl,?_⟩,fun γ hγ => (hg γ hγ).2⟩
  intro γ hγ l hd
  exact reduce_order h s.sn (s.cap hc) s.fac (hg γ hγ).1 hr ht hq he hl
    (s.credit γ (hs hγ)) hb l (Nat.lt_succ_of_le hd)

lemma Grant.share {q₀ : ℕ} (h : Grant M F A L a₀ b₀ e q₀ t f)
    (hc : leCap4 L (Slim.box d₀ w)) (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hm : m ≤ t) : f ∈ dense M F A (cutBox d₀ w a) b e q₀ m :=
  ⟨h.deep.1.mono ⟨hc,ha⟩ hb,fun γ hγ l hl => h.deep.2 γ hγ l (hl.trans hm)⟩

lemma Grant.light {q₀ : ℕ} (h : Grant M F A L a₀ b₀ e q₀ t f)
    (hc : leCap4 L (Slim.box d₀ w)) (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hm : m ≤ t) (hγ : γ ∈ A) :
    Lit (dense M F A (cutBox d₀ w a) b e q₀ m) (mark M F γ) :=
  ⟨f,h.share hc ha hb hm,h.lit _ hγ⟩

lemma Grant.single {q₀ : ℕ} (h : Grant M F A L a₀ 0 e q₀ t f) :
    ∃ q : Poly4, Polynomial.C q = f ∧ ∀ γ ∈ A, Signal q (mark M F γ) := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.deep.1.deg)
  refine ⟨f.coeff 0,he.symm,?_⟩
  intro γ hγ
  obtain ⟨i,hi⟩ := h.lit γ hγ
  by_cases hh : i = 0
  · exact hh ▸ hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.deep.1.deg.trans_lt (Nat.pos_of_ne_zero hh))] at hi
  obtain ⟨j,hj,hn⟩ := hi
  exfalso
  apply hn
  simp [zCoeff]


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldGrant7054
