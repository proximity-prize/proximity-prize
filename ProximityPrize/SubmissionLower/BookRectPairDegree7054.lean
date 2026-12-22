import ProximityPrize.SubmissionLower.BookRectBalance7054

set_option autoImplicit false
set_option Elab.async false

section RectPairDegree7054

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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


variable {P : Ideal Jets5} {N k : ℕ} {j : Fin 5}
lemma single_lead {R : Ideal MonoRing} (hd : (affineHilbertPolynomial R).natDegree = 1) (b : ℕ) :
    ∃ N, ∀ n : ℕ, N ≤ n →
      (shiftD^[2] (fun n => (((2*n*b+1) * affineHilbertFunction R (2*n) : ℕ) : ℚ))) n =
        2 * b * affineDegree R * 2^2 := by
  obtain ⟨N,hN⟩ := exists_eval_affineHilbertPolynomial R
  have hv (n) (hn : N ≤ n) :
      (affineHilbertFunction R (2*n) : ℚ) =
       (affineDegree R) * (2*n) + (affineHilbertPolynomial R).coeff 0 := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hd.le
    rw [← hN _ (by omega : N ≤ 2*n),affineDegree,Polynomial.leadingCoeff,hd]
    conv_lhs => rw [h1]
    simp
  refine ⟨N,fun n hn => ?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_one]
  simp only [shiftD,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [hv _ (by omega : N ≤ n+1+1),hv _ (by omega : N ≤ n+1),hv n hn]
  push_cast
  ring

attribute [local instance] Shape.finite

lemma pair_degree {b : ℕ} {B : Shape} (hw : Bound W 2)
    (hc : ∀ i ∈ ({3,4} : Finset (Fin 5)), B.B i = extraBox 4 b)
    (hj : j.val < 3)
    (h : ∀ k, Separate (⊥:Ideal MonoRing) (liftIdeal W) (rename (fun _ => j)) (lines 3 4 N k)) :
    N * (2 * b * affineDegree (⊥:Ideal MonoRing)) ≤ mass B W {3,4} := by
  let I : Finset (Fin 5) := {3,4}
  have hi : I.card = 2 := by decide
  obtain ⟨M,hM⟩ := top (I:=I) B.zero hw (by decide) hc
  obtain ⟨v,hv,ha⟩ := patch B (fun i : Fin N => MvPolynomial.X 3 ^ i.val) M
  have hstep := hM v hv
  rw [hi] at hstep
  obtain ⟨K,hL⟩ := single_lead (R:=(⊥:Ideal MonoRing)) (by rw [natDegree_affineHilbertPolynomial_bot,Nat.card_fin]) b
  let A (n : ℕ) : ℚ := (N * (2*n*b+1) * affineHilbertFunction (⊥:Ideal MonoRing) (2*n) : ℕ)
  have h' (n : ℕ) (hn : K ≤ n) :
      (shiftD^[2] A) n = N * (2 * b * affineDegree (⊥:Ideal MonoRing)) * 2^2 := by
    rw [mul_assoc (N:ℚ),←hL _ hn]
    rw [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_succ_apply',Function.iterate_one]
    simp only [shiftD,A,Nat.cast_mul,mul_sub,mul_assoc]
  suffices h1 : (N:ℚ) * (2 * b * affineDegree (⊥:Ideal MonoRing)) * 2^2 ≤ mass B W I * 2^2 from
    le_of_mul_le_mul_right h1 (by norm_num)
  refine limit 2 h' (fun n _ => hstep n) ?_
  intro n _
  rw [sequence,scaled]
  exact Nat.cast_le.mpr (pair_span hj (h _) ha)

end Ladder
end Rect

end
end Koala7054

end RectPairDegree7054

section RectLongGate7054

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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


variable {P : Ideal Jets5} {N k : ℕ} {j : Fin 5}

def PairCap (D : Bounds) (b : ℕ) :=
  ∀ i ∈ ({3,4} : Finset (Fin 5)), D.c i = J0Class4 ∧ D.b i = b

lemma long_gate {b : ℕ} (hp : W.IsPrime) (hw : Bound W 2) (hd : d5 W = 2)
    (hs : PairCap D b)
    (hlt : mass D.shape W {3,4} < (p7000:ℚ) * (2*b))
    (hm : ∀ γ ∈ Δ, W ≤ mark M F γ) (hg : graph parameter ∈ W) : Δ.card ≤ 1 := by
  by_contra! hc
  have ht := z_varies hp hm hc
  have ha : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨j,hj,h⟩ := pair_slot ha hd (graph_identity hg) (by decide) ht
  have hc' (i) (hi : i ∈ ({3,4} : Finset (Fin 5))) : D.shape.B i = extraBox 4 b := by
    rw [columnV]
    change slab (scaleClass4 2 (D.c i)) (2 * D.b i) = _
    rw [(hs i hi).1,(hs i hi).2]
  exact not_le_of_gt hlt (by simpa only [affineDegree_bot,mul_one] using pair_degree hw hc' hj h)

lemma clear.of_pair {b : ℕ} (hh : Scheme D f r s)
    (hc : PairCap D b) (ht : area D < (p7000:ℚ) * (2*b)) : clear M F A f r s := by
  intro W hW hd hg E _ hm
  exact long_gate hW.2.isPrime (hW.bounded hh) hd hc ((hW.cost hh).trans_lt ht) hm hg

end Ladder
end Rect

end
end Koala7054

end RectLongGate7054

section RectTrade7054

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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


variable {H : Ideal Jets5} {e : ℕ}

def TangentAt (H W : Ideal Jets5) (q : Jets5) : Prop :=
  pderiv 3 q ∉ W ∧ pderiv 4 q ∉ W ∧ ∀ f ∈ H, twist 3 4 q f ∈ H

lemma twist_lead (h : front W 1 1 (i+j+1) f) (q : Jets5) :
    mix i j (twist 3 4 q f) - twist 3 4 q (mix i j f) ∈ W := by
  have a : earlier W (pderiv 4 f) i j := by
    intro l _ k _ hlt
    rw [←dmix,v_mix]
    exact h _ _ (by omega)
  have b : earlier W (pderiv 3 f) i j := by
    intro l _ k _ hlt
    rw [←dmix,z_mix]
    exact h _ _ (by omega)
  have h₁ := leading a (pderiv 3 q)
  have h₂ := leading b (pderiv 4 q)
  rw [←dmix] at h₁ h₂
  unfold twist
  rw [mix_sub,sub_sub_sub_comm]
  exact W.sub_mem h₁ h₂

lemma TangentAt.hold (ht : TangentAt H W q) (hf : front H 1 1 e f) :
    front H 1 1 e (twist 3 4 q f) := by
  intro i j hij
  have h := twist_lead (i:=i) (j:=j) (fshrink hf (by omega)) q
  exact (H.sub_mem_iff_left (ht.2.2 _ (hf _ _ hij))).mp h

lemma TangentAt.trade (ht : TangentAt H W q) (hw : W.IsPrime)
    (hf : front W 1 1 (i+j+1) f)
    (ha : mix i j (twist 3 4 q f) ∈ W) :
    mix (i+1) j f ∈ W ↔ mix i (j+1) f ∈ W := by
  have he := (W.sub_mem_iff_right ha).mp (twist_lead hf q)
  rw [twist,z_mix,v_mix] at he
  constructor
  · intro h
    exact (hw.mem_or_mem ((W.sub_mem_iff_left (W.mul_mem_left _ h)).mp he)).resolve_left ht.1
  · intro h
    exact (hw.mem_or_mem ((W.sub_mem_iff_right (W.mul_mem_left _ h)).mp he)).resolve_left ht.2.1
end Rect

end
end Koala7054

end RectTrade7054

section RectRecover7054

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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


variable {H : Ideal Jets5} {e : ℕ}

lemma transfer_midpoint {T : ℕ → ℕ → Prop} {d : ℕ} (hd : d ≤ 2*m)
    (hh : ∀ i ≤ m, ∀ j ≤ m, T i j)
    (ht : ∀ i j : ℕ, i+j+1 = d → (T (i+1) j ↔ T i (j+1))) :
    ∀ i j, i+j = d → T i j := by
  have hx (r : ℕ) (i j) (h : i+j = d) (hr : (i-m)+(j-m) ≤ r) : T i j := by
    induction r generalizing i j with
    | zero => exact hh _ (by omega) _ (by omega)
    | succ r ih =>
      by_cases he : i ≤ m
      · by_cases hf : j ≤ m
        · exact hh i he j hf
        rw [show j = (j-1)+1 by omega]
        exact (ht _ _ (by omega)).mp (ih _ _ (by omega) (by omega))
      rw [show i = (i-1)+1 by omega]
      exact (ht _ _ (by omega)).mpr (ih _ _ (by omega) (by omega))
  exact fun i j h => hx _ i j h le_rfl

lemma TangentAt.recover (ht : TangentAt H W q) (hw : W.IsPrime)
    (hf : FullRect W f m m) (he : n ≤ 2*m+1)
    (ha : front W 1 1 (n-1) (twist 3 4 q f)) :
    front W 1 1 n f := by
  induction n with
  | zero => exact fun _ _ h => by omega
  | succ n ih =>
    have h1 : front W 1 1 n f := ih (by omega) (fshrink ha (by omega))
    intro i j hij
    by_cases hh : i+j < n
    · exact h1 _ _ (by omega)
    apply transfer_midpoint (T:=fun a b => mix a b f ∈ W) (d:=n) (by omega) hf _ i j (by omega)
    intro a b heq
    exact ht.trade hw (fshrink h1 (by omega)) (ha _ _ (by omega))

theorem TangentAt.gain (ht : TangentAt H W q) (hw : W.IsPrime)
    (hl : H ≤ W) (hf : FullRect W f m m) (hh : front H 1 1 e f) :
    front W 1 1 (m+1+e/2) f := by
  induction m generalizing f with
  | zero =>
    by_cases he : e = 0
    · exact fun i j hij => hf _ (by omega) _ (by omega)
    exact fun i j hij => hl (hh _ _ (by omega))
  | succ m ih =>
    by_cases he : m+1+1+e/2 ≤ e
    · exact fun i j hij => hl (hh _ _ (by omega))
    apply ht.recover hw hf (by omega)
    rw [show m+1+1+e/2-1 = m+1+e/2 by omega]
    apply ih _ (ht.hold hh)
    intro i hi j hj
    rw [twist,mix_sub]
    apply W.sub_mem
    · apply mix_mul
      intro l hl k hk
      rw [←dmix,v_mix]
      exact hf _ (by omega) _ (by omega)
    · apply mix_mul
      intro l hl k hk
      rw [←dmix,z_mix]
      exact hf _ (by omega) _ (by omega)
end Rect

end
end Koala7054

end RectRecover7054

section RectPairFront7054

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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


variable {H : Ideal Jets5} {e : ℕ}

variable {r s : Jets5} {w d : ℕ}

lemma two_lower (h : Axes W x y) (q : ℕ) (hq : 0 < q) (hn : n ≤ p7000) (hn0 : 0 < n) :
    ↑(n^2 : ℕ) ≤ ↑(2*q*q) * localLength (thick 0 W q q n n) W h.prime := by
  have ht := triangle_bound hq hq n
  have hl : thick 0 W q q n n ≤ filtered W (triangle q q n) := by
    intro f hf
    change f ∈ filtered W (stair (n-1) (n-1) q q (n-1))
    rw [filtered_iff lower_stair]
    intro v hv
    obtain ⟨_,_,hv⟩ := stair_iff.mp hv
    rw [←diff_zero (t:=0)]
    exact (mem_thick.mp hf) _ _ _ (by omega)
  have hh := h.lower_bound (S:=triangle q q n) (by
    intro u hu
    obtain ⟨h1,h2,-⟩ := stair_iff.mp hu
    exact ⟨by omega,by omega⟩)
  exact le_trans (by simpa using (Nat.cast_le (α:=ℕ∞)).mpr ht)
    (mul_le_mul_of_nonneg_left (hh.trans (length_mono h.prime hl)) zero_le)

lemma pair_arith (hl : l ≤ 500) (hm : m ≤ 500) (hp : 0 < l*m) :
    2*(p7000+m+l)^2*(l*m-1) < p7000^2*(2*l*m) := by
  have ht : (p7000+m+l)^2 ≤ (p7000+1000)^2 := Nat.pow_le_pow_left (by omega) _
  have h1 : (p7000+m+l)^2*(l*m-1) < p7000^2*(l*m) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
    have hu : l*m ≤ 500*500 := Nat.mul_le_mul hl hm
    unfold p7000
    omega
  calc
    _ = 2*((p7000+m+l)^2*(l*m-1)) := by ring
    _ < 2*(p7000^2*(l*m)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
    _ = _ := by ring

theorem pair_front (h : Axes W x y) (hf : front W 1 1 l f) (hr : front W 1 1 m r)
    (hl : l ≤ 500) (hm : m ≤ 500) :
    (↑(l*m):ℕ∞) ≤ localLength (Ideal.span {f} ⊔ Ideal.span {r}) W h.prime := by
  by_cases he : 0 < l*m
  · obtain ⟨h1,h2⟩ := Nat.pos_of_mul_pos_right he, Nat.pos_of_mul_pos_left he
    have ht := two_upper h.prime ⊥ (t:=0) (c:=p7000) (hf.short (by unfold p7000;omega)) h1
      (hr.short (by unfold p7000;omega)) h2 p7000
    rw [measure,sup_bot_eq,bot_sup_eq] at ht
    exact length_compare (by simpa using two_lower h 1 (by decide) (n:=p7000) le_rfl (by decide)) ht (pair_arith hl hm he)
  · simp [Nat.eq_zero_of_not_pos he]
end Rect

end
end Koala7054

end RectPairFront7054

section RectGain7054

set_option maxHeartbeats 640000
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


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


variable {H : Ideal Jets5} {e : ℕ}

variable {r s : Jets5} {w d : ℕ}

lemma ratio_three (hs : d+m+l ≤ 300) (hj : l*m*d ≤ 1000000)
    (hc : 0 < c) (hw : c*w ≤ l*m*d) (hw0 : 0 < w) :
    (6*1*1*c)*(p7000+d+m+l)^3*(w-1) < p7000^3*(6*l*m*d) := by
  have h2 : (p7000+d+m+l)^3 ≤ (p7000+300)^3 := Nat.pow_le_pow_left (by omega) _
  have h3 : c*(w-1)+1 ≤ l*m*d := by
    have ht : c*(w-1)+c = c*w := by rw [←Nat.mul_succ,show (w-1).succ = w by omega]
    omega
  have hv : (p7000+300)^3 * (c*(w-1)) < p7000^3 * (l*m*d) := by
    unfold p7000; omega
  calc
    _ ≤ 6*1*1*c*(p7000+300)^3*(w-1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 6*((p7000+300)^3 * (c*(w-1))) := by ring
    _ < 6*(p7000^3*(l*m*d)) := Nat.mul_lt_mul_of_pos_left hv (by decide)
    _ = _ := by ring

theorem gain_weight (hxy : Axes W x y) (h : Axis W t q)
    (hn : n ≤ 100) (ha : a ≤ b) (hb : b ≤ k) (hk : k < n)
    (hf : van t W 1 1 (n-k+1) (n+a) f)
    (hr : van t W 1 1 (n-k+1) (n-b) r)
    (hs : front W 1 1 (n-k) s)
    (hw : (n-k+1)*w ≤ (n+a)*(n-b)*(n-k)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime := by
  by_cases h0 : 0 < w
  · have hp : (n+a)*(n-b) ≤ n*n := by
      have h1 : n-b+a ≤ n := by omega
      nlinarith only [Nat.mul_le_mul_left n h1,Nat.mul_le_mul_left a (Nat.sub_le n b)]
    have hh := Nat.mul_le_mul (hp.trans (Nat.mul_le_mul hn hn)) ((Nat.sub_le n k).trans hn)
    exact weighted_length hxy h (by decide) (by decide) (Nat.succ_pos _)
      hf (by omega) hr (by omega) (hs.short (by omega)) (by omega)
        (ratio_three (by omega) hh (by omega) hw h0)
  simp [Nat.eq_zero_of_not_pos h0]

theorem gain_flag {V : Ideal Jets5} {u v : Jets5}
    (hxy : Axes W x y) (h : Axis W t q)
    (hn : n ≤ 100) (ha : a ≤ b) (hb : b ≤ k) (hk : k < n)
    (hf : front W 1 1 (n+a) f) (hr : front W 1 1 (n-b) r) (hs : front W 1 1 (n-k) s)
    (hv : k = 0 ∨ (V ≤ W ∧ Axes V u v ∧ dim V = 3 ∧
        front V 1 1 (k+a) f ∧ front V 1 1 (k-b) r))
    (hw : (n-k+1)*w ≤ (n+a)*(n-b)*(n-k)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime := by
  apply gain_weight hxy h hn ha hb hk _ _ hs hw
  · rcases hv with rfl|⟨hl,hv,hd,hb',_⟩
    · exact hf.short (by omega)
    exact hf.extend hl hv hd hb' (by omega) (by omega) (by omega) (by omega)
  · rcases hv with rfl|⟨hl,hv,hd,_,hb'⟩
    · exact hr.short (by omega)
    exact hr.extend hl hv hd hb' (by omega) (by omega) (by omega) (by omega)
end Rect

end
end Koala7054

end RectGain7054

section RectDelay7054

set_option maxHeartbeats 600000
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

namespace Rect.Orders
open Koala6979 Koala6979.Solve15
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step cycleLength_pos
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon principalCut_cycleLength_ge)
open Finset
open scoped Classical

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
variable {P J U M:Ideal R} [M.IsPrime] {x y:R} {r:ℕ}


theorem stabilize (A:Ideal R) (x:R) :
    ∃ d:ℕ,∀ n:ℕ,∀ t,x^(n+d)*t ∈ A → x^d*t ∈ A:=by
  let C:ℕ →o Submodule R R:=
    ⟨fun i => A.colon {x^i},by
      intro i j hij t ht
      simp only [Submodule.mem_colon_singleton,smul_eq_mul] at ht ⊢
      rw [show j = j-i+i by omega,pow_add]
      simpa only [mul_comm t,mul_assoc] using A.mul_mem_left (x^(j-i))
        (by simpa only [mul_comm t] using ht:x^i*t ∈ A)⟩
  obtain ⟨d,hd⟩:=monotone_stabilizes_iff_noetherian.mpr (inferInstance:IsNoetherian R R) C
  refine ⟨d,fun n t ht => ?_⟩
  have he:C (n+d) ≤ C d:= (hd (n+d) (Nat.le_add_left _ _)).ge
  have hh:t ∈ C (n+d):=Submodule.mem_colon_singleton.mpr (by
    rw [smul_eq_mul,mul_comm]; exact ht)
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (he hh)

theorem change_power (hp:P.IsPrime) (hy:y ∉ P) (x:R) :
    ∃ d:ℕ,∀ n l:ℕ,
    (cut (cut P (y^(l+1))) (x^(n+d))).colon {y} ≤ cut (cut P (y^l)) (x^n):=by
  obtain ⟨d,hd⟩:=stabilize (cut P y) x
  refine ⟨d,?_⟩
  intro n l t ht
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm t] at ht
  obtain ⟨u,hu,v,hv,e⟩:=Submodule.mem_sup.mp ht
  obtain ⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hv
  have drop:cut P (y^(l+1)) ≤ cut P y:=by
    rw [← pow_drop P y l]
    exact le_sup_left
  have hq:x^d*q ∈ cut P y:=by
    apply hd n
    rw [← add_sub_cancel_left u (x^(n+d)*q),e]
    exact (cut P y).sub_mem ((cut P y).mul_mem_right t (here _ _)) (drop hu)
  obtain ⟨a,ha,b,hb,eq⟩:=Submodule.mem_sup.mp hq
  obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp hb
  have hz:t-x^n*z ∈ cut P (y^l):=by
    rw [cut,← (Part23.RegularMod.of_prime hp hy).pow_colon l,
      Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
    rw [show y*(t-x^n*z) = u+x^n*a by
      rw [mul_sub,← e,pow_add,mul_assoc (x^n),← eq]; ring]
    exact Ideal.add_mem _ hu (Ideal.mem_sup_left (P.mul_mem_left _ ha))
  exact Submodule.mem_sup.mpr ⟨_,hz,_,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,sub_add_cancel _ _⟩


theorem pause_filtration (I : Ideal R) (y g : R) :
    ∃ d : ℕ, ∀ n, (cut I (y^(n+d))).colon {g} ≤ cut (I.colon {g}) (y^n) := by
  obtain ⟨d,hd⟩ := stabilize (cut I g) y
  refine ⟨d,fun n t ht => ?_⟩
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm] at ht
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hh : y^d*q ∈ cut I g := by
    apply hd n
    rw [← add_sub_cancel_left u (y^(n+d)*q),he]
    exact (cut I g).sub_mem ((cut I g).mul_mem_right t (here _ _)) (Ideal.mem_sup_left hu)
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp hh
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hz : t-y^n*z ∈ I.colon {g} := by
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
    rw [show g*(t-y^n*z) = u+y^n*a by
      rw [mul_sub,←he,pow_add,mul_assoc (y^n),←eq];ring]
    exact I.add_mem hu (I.mul_mem_left _ ha)
  exact Submodule.mem_sup.mpr ⟨_,hz,_,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,sub_add_cancel _ _⟩

theorem power_anti (M : Ideal R) [M.IsPrime] (A : Ideal R) (y : R) {i j : ℕ} (h : i ≤ j) :
    cycleLength (cut A (y^i)) M ≤ cycleLength (cut A (y^j)) M :=
  len_anti M (sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)))

end Rect.Orders


end
end Koala7054

end RectDelay7054

section RectFiltrate7054

set_option maxHeartbeats 850000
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

namespace Rect.Orders
open Koala6979 Koala6979.Solve15
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step cycleLength_pos
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon principalCut_cycleLength_ge)
open Finset
open scoped Classical

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
variable {P J U M:Ideal R} [M.IsPrime] {x y:R} {r:ℕ}

lemma bill_power (V : Part23.Slices k R) (hp : P.IsPrime) (hn : y ∉ P)
    (hs : (cut P y).IsMinimalPrime M) (n : ℕ) :
    (↑(n*cycleWeight (cut P y) M):ℕ∞) ≤ cycleLength (cut P (y^n)) M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cycleLength_step _ M y,(Part23.RegularMod.of_prime hp hn).pow_colon,
      show _ ⊔ Ideal.span {y} = _ from pow_drop P y n,Nat.succ_mul,Nat.cast_add]
    exact add_le_add ih (wt_eq V hs).le

theorem lower_filtration (V:Part23.Slices k R) (M:Ideal R) [M.IsPrime]
    (J:Ideal R) (y:R)
    (off : ∀ A ∈ branches J M, y ∉ A)
    (sect: ∀ A ∈ branches J M,(cut A y).IsMinimalPrime M) :
    ∃ c:ℕ,∀ n:ℕ,
      (↑(n*(∑ A ∈ branches J M,cycleWeight J A * cycleWeight (cut A y) M)):ℕ∞) ≤
        cycleLength (cut J (y^(n+c))) M := by
  let T:=branches J M
  let m («Z» :Ideal R):=cycleWeight (cut «Z» y) M
  let bill (D:Ideal R):= ∑ «Z» ∈ T,cycleWeight D «Z» * m «Z»
  have hT («Z» :Ideal R) (hz: «Z» ∈ T):J.IsMinimalPrime «Z» := (branch_mem.mp hz).1
  suffices aux: ∀ I:Ideal R,J ≤ I →
      ∃ c:ℕ,∀ n:ℕ,(↑(n*bill I):ℕ∞) ≤ cycleLength (cut I (y^(n+c))) M from
    aux J le_rfl
  intro I
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h I ih =>
    intro hji
    by_cases ht:I = ⊤
    · subst I
      refine ⟨0,fun n => ?_⟩
      have h1 : bill ⊤ = 0 := by
        apply sum_eq_zero
        intro A hA
        have h := hT A hA
        have := h.isPrime
        have he : cycleLength ⊤ A = 0 := cycleLength_eq_zero_of_not_le
          (fun e => h.isPrime.ne_top (top_unique e))
        simp [cycleWeight,dite_eq_left h.isPrime,he]
      simp [h1]
    obtain ⟨g,hg,hp⟩:=exists_prime_colon I ht
    let A:=I.colon {g}
    let B:=cut I g
    have hia:I ≤ A:=Ideal.le_colon
    have hib:I < B:=lt_of_le_not_ge le_sup_left (fun h => hg (h (here _ _)))
    obtain ⟨c,hc⟩:=ih B hib (hji.trans hib.le)
    have fin («Z») (h:J.IsMinimalPrime «Z») :
        @cycleLength R _ B «Z» h.isPrime ≠ ⊤ :=by
      letI:=h.isPrime
      have hfin:= (Part23.prime_filtration V J ∅ (by simp)).1 «Z» h
      exact ((len_anti «Z» (hji.trans hib.le)).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    have wt («Z») (hz: «Z» ∈ T):cycleWeight I «Z» =
        cycleWeight B «Z» + (if «Z» = A then 1 else 0):=by
      have h:=hT «Z» hz
      letI:=h.isPrime
      have term:cycleLength A «Z» = if «Z» = A then 1 else 0:=by
        split_ifs with e
        · subst «Z»; exact cycleLength_self A
        · exact cycleLength_eq_zero_of_not_le
            (fun h' => e (le_antisymm (h.2 ⟨hp,hji.trans hia⟩ h') h'))
      have hf:cycleLength A «Z» ≠ ⊤ :=by rw [term]; split <;> simp
      simp only [cycleWeight,dite_eq_left h.isPrime]
      rw [cycleLength_step I «Z» g,ENat.toNat_add hf (fin «Z» h)]
      change (cycleLength A «Z»).toNat + (cycleLength B «Z»).toNat = _
      rw [term]
      split_ifs <;> simp [add_comm]
    have cost:bill I = bill B + (if A ∈ T then m A else 0):=by
      unfold bill
      rw [← Finset.sum_ite_eq' T A m,← sum_add_distrib]
      refine sum_congr rfl (fun «Z» hz => ?_)
      rw [wt «Z» hz,add_mul,ite_mul,one_mul,zero_mul]
    obtain ⟨d,hd⟩ := pause_filtration I y g
    refine ⟨c+d,fun n => ?_⟩
    have htA : (↑(n*(if A ∈ T then m A else 0)):ℕ∞) ≤
        cycleLength (cut A (y^(n+c))) M := by
      by_cases ha : A ∈ T
      · rw [if_pos ha]
        exact (bill_power V hp (off _ ha) (sect _ ha) n).trans
          (power_anti M A y (Nat.le_add_right ..))
      simp [ha]
    have eq:cut (cut I (y^(n+(c+d)))) g = cut B (y^(n+(c+d))):=sup_right_comm _ _ _
    rw [cycleLength_step _ M g,show _ ⊔ Ideal.span {g} = _ from eq,cost,
      Nat.mul_add,Nat.cast_add,add_comm,←Nat.add_assoc]
    exact add_le_add (htA.trans (len_anti M (hd (n+c))))
      ((hc n).trans (power_anti M B y (by omega)))

end Rect.Orders


end
end Koala7054

end RectFiltrate7054

section RectScaleCross7054

set_option maxHeartbeats 700000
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

namespace Rect.Orders
open Koala6979 Koala6979.Solve15
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step cycleLength_pos
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon principalCut_cycleLength_ge)
open Finset
open scoped Classical

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
variable {P J U M:Ideal R} [M.IsPrime] {x y:R} {r:ℕ}

theorem scale_cross (hp:P.IsPrime) (hy:y ∉ P)
    (low : ∃ d:ℕ,∀ n:ℕ,(↑(n*r):ℕ∞) ≤ cycleLength (cut (cut P y) (x^(n+d))) M)
    (n:ℕ) :
    (↑(n*r):ℕ∞) ≤ cycleLength (cut (cut P x) (y^n)) M := by
  obtain ⟨b,hb⟩ := low
  have growth (l:ℕ): ∃ c:ℕ,∀ N:ℕ,
      (↑(N*(l*r)):ℕ∞) ≤ cycleLength (cut (cut P (y^l)) (x^(N+c))) M:=by
    induction l with
    | zero => exact ⟨0,fun _ => by simp⟩
    | succ l ih =>
      obtain ⟨d,hd⟩:=change_power hp hy x
      obtain ⟨c,hc⟩:=ih
      let B := c+b
      refine ⟨B+d,fun N => ?_⟩
      have inc:cut (cut (cut P (y^(l+1))) (x^(N+B+d))) y ≤ cut (cut P y) (x^(N+b)):=by
        rw [show cut (cut (cut P (y^(l+1))) (x^(N+B+d))) y =
              cut (cut (cut P (y^(l+1))) y) (x^(N+B+d)) from sup_right_comm _ _ _,
            pow_drop]
        exact sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow _ (by unfold B;omega)))
      rw [← Nat.add_assoc,cycleLength_step _ M y,Nat.succ_mul l,Nat.mul_add,Nat.cast_add]
      exact add_le_add (((hc N).trans (power_anti M _ x (show N+c ≤ N+B by unfold B;omega))).trans (len_anti M (hd (N+B) l)))
        ((hb N).trans (len_anti M inc))
  obtain ⟨c,hc⟩:=growth n
  let L:=cycleLength (cut (cut P x) (y^n)) M
  change (↑(n*r):ℕ∞) ≤ L
  by_cases ht:L = ⊤
  · rw [ht]; exact le_top
  have ee: (L.toNat:ℕ∞) = L:=ENat.natCast_toNat ht
  have bound (N:ℕ):N*(n*r) ≤ (N+c)*L.toNat:=by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_mul (N+c),ee]
    have eq:cut (cut P x) (y^n) = cut (cut P (y^n)) x:=sup_right_comm _ _ _
    unfold L
    rw [eq]
    exact (hc N).trans (len_power M _ x (N+c))
  rw [← ee]
  apply ENat.natCast_le_natCast.mpr
  by_contra! h
  let N:=c*L.toNat+1
  have e:= (Nat.mul_le_mul_left N (show L.toNat+1 ≤ n*r from h)).trans (bound N)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul N c] at e
  unfold N at e
  omega


end Rect.Orders


end
end Koala7054

end RectScaleCross7054

section RectInterchange7054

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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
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
local instance stemSwitches : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut local_upper)

structure Side (V P : Ideal Poly5) (f r : Poly5) : Prop where
  first : f ∉ V
  dim : CapAt (cut V f) P (d5 P + 1)
  pass : ∀ W ∈ branches (cut V f) P, r ∉ W ∧ (cut W r).IsMinimalPrime P

lemma Side.bound (hf : Side V P f r) (hr : Side V P r f)
    (hp : P.IsPrime) (hv : V.IsPrime) : localBill (cut V f) P r ≤ localBill (cut V r) P f := by
  obtain ⟨c,hc⟩ := local_upper zeroSpace P (cut V r) f (hr.dim.pure hp rfl)
    (fun W hW => (hr.pass W hW).2)
  have hl : (c+1)*localBill (cut V f) P r ≤ c+(c+1)*localBill (cut V r) P f := by
    apply ENat.natCast_le_natCast.mp
    exact (Orders.scale_cross hv hf.first (Orders.lower_filtration zeroSpace P (cut V f) r
      (fun W hW => (hf.pass W hW).1) (fun W hW => (hf.pass W hW).2)) (c+1)).trans (hc _)
  by_contra! he
  have he' := (Nat.mul_le_mul_left (c+1)
    (show localBill (cut V r) P f + 1 ≤ localBill (cut V f) P r from he)).trans hl
  rw [Nat.mul_add,mul_one] at he'
  omega

theorem interchange (hf : Side V P f r) (hr : Side V P r f) (hp : P.IsPrime) (hv : V.IsPrime) :
    localBill (cut V f) P r = localBill (cut V r) P f :=
  le_antisymm (hf.bound hr hp hv) (hr.bound hf hp hv)

end Ladder
end Rect

end
end Koala7054

end RectInterchange7054
