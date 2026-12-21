import ProximityPrize.SubmissionLower.LiftTower7049
import ProximityPrize.SubmissionLower.FiveGrowth7044
import ProximityPrize.SubmissionLower.FiveCaps7044

set_option autoImplicit false
set_option Elab.async false

section RectTest7054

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

lemma small_cast5 (W : Ideal Jets5) [W.IsPrime] {n : ℕ}
    (hn : 0 < n) (hlt : n < p7000) : (n : Jets5) ∉ W := by
  let ρ := (Ideal.Quotient.mk W).comp (C : BaseField →+* Jets5)
  intro h
  have he : ρ (n : BaseField) = ρ 0 := by
    rw [map_zero,map_natCast]
    simpa only [map_natCast] using
      (show Ideal.Quotient.mk W (n : Jets5) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn
    ((CharP.cast_eq_zero_iff BaseField p7000 n).mp (ρ.injective he)))

lemma mix_add (i j : ℕ) (u v : Jets5) : mix i j (u+v) = mix i j u + mix i j v := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [←v_mix,ih,map_add,v_mix,v_mix]
  | succ i ih => rw [←z_mix,ih,map_add,z_mix,z_mix]

def Test (W : Ideal Jets5) (x y : Jets5) (i j : ℕ) (E : Jets5 → Jets5) : Prop :=
  ∀ (s : Jets5) (a b : ℕ), i+j ≤ a+b →
    (E (s*x^a*y^b) ∈ W ↔ i ≠ a ∨ j ≠ b ∨ s ∈ W)

lemma Test.flip {E : Jets5 → Jets5} (h : Test W x y i j E) : Test W y x j i E := by
  intro s a b hab
  rw [mul_right_comm s, h s b a (by omega)]
  tauto

lemma Test.step {E : Jets5 → Jets5} (h : Test W x y i j E) (hw : W.IsPrime)
    (ha : ∀ u v, E (u+v) = E u + E v) (D : Derivation BaseField Jets5 Jets5)
    (hx : x ∈ W) (dx : D x ∉ W) (dy : D y ∈ W) (hi : i+1 < p7000) :
    Test W x y (i+1) j (fun f => E (D f)) := by
  intro s a b hab
  change E (D _) ∈ W ↔ _
  have hm : E ((s * x ^ a) * D (y ^ b)) ∈ W := by
    cases b with
    | zero =>
      have hz : D (y^0) = 0 := by rw [pow_zero,D.map_one_eq_zero]
      rw [hz,mul_zero]
      have hz' := (h 0 a 0 (by omega)).mpr (Or.inr (Or.inr W.zero_mem))
      simpa only [zero_mul] using hz'
    | succ b =>
      have he : s*x^a * D (y^(b+1)) = (s*((b+1:ℕ) : Jets5)*D y) * x^a * y^b := by
        rw [D.leibniz_pow]
        simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel]
        ring
      rw [he,h _ _ _ (by omega)]
      exact Or.inr (Or.inr (W.mul_mem_left _ dy))
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,ha,W.add_mem_iff_right hm,mul_comm (y^b)]
  cases a with
  | zero =>
    simpa only [pow_zero,mul_one,Nat.succ_ne_zero,ne_eq,not_false_eq_true,true_or] using
      (show E (D s * x^0 * y^b) ∈ W ↔ i+1 ≠ 0 ∨ j ≠ b ∨ s ∈ W from
        (h (D s) 0 b (by omega)).trans (by
          have hn : j ≠ b := by omega
          simp [hn]))
  | succ a =>
    let u := s * ((a+1:ℕ) : Jets5) * D x + x * D s
    have eq : D (s*x^(a+1)) = u * x^a := by
      rw [D.leibniz,D.leibniz_pow]
      simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ x a,u]
      ring
    rw [eq,h _ _ _ (by omega)]
    by_cases he : i = a
    · subst a
      have hu : u ∈ W ↔ s ∈ W := by
        dsimp only [u]
        rw [W.add_mem_iff_left (W.mul_mem_right _ hx)]
        constructor
        · intro hm
          exact (hw.mem_or_mem ((hw.mem_or_mem hm).resolve_right dx)).resolve_right
            (small_cast5 W (Nat.succ_pos i) hi)
        · exact fun hm => W.mul_mem_right _ (W.mul_mem_right _ hm)
      rw [hu]
      simp
    · simp [he]


structure Axes (W : Ideal Jets5) (x y : Jets5) : Prop where
  prime : W.IsPrime
  xmem : x ∈ W
  ymem : y ∈ W
  zx : pderiv 3 x ∉ W
  vy : pderiv 4 y ∉ W
  vx : pderiv 4 x ∈ W
  zy : pderiv 3 y ∈ W

theorem Axes.test (h : Axes W x y) (hi : i < p7000) (hj : j < p7000) :
    Test W x y i j (mix i j) := by
  induction i with
  | zero =>
    induction j with
    | zero =>
      intro s a b _
      change s * x^a * y^b ∈ W ↔ _
      cases a with
      | succ a =>
        have hm := W.mul_mem_right (y^b) (W.mul_mem_left s (W.pow_mem_of_mem h.xmem _ (Nat.succ_pos a)))
        exact iff_of_true hm (Or.inl (by omega))
      | zero =>
        cases b with
        | succ b =>
          exact iff_of_true (W.mul_mem_left _ (W.pow_mem_of_mem h.ymem _ (Nat.succ_pos b)))
            (Or.inr (Or.inl (by omega)))
        | zero => simp
    | succ j ih =>
      have he := ((ih (by omega)).flip.step h.prime (mix_add _ _) (pderiv 4)
        h.ymem h.vy h.vx hj).flip
      have eq : mix 0 (j+1) = fun f => mix 0 j (pderiv 4 f) := by
        funext f; rw [←v_mix,dmix]
      rw [eq]
      exact he
  | succ i ih =>
    have eq : mix (i+1) j = fun f => mix i j (pderiv 3 f) := by
      funext f; rw [←z_mix,dmix]
    rw [eq]
    exact (ih (by omega)).step h.prime (mix_add _ _) (pderiv 3) h.xmem h.zx h.zy hi

end Rect

end
end Koala7054

end RectTest7054

section RectLength7054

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

lemma mix_mul (i j : ℕ) {v : Jets5} (hv : FullRect W v i j) (u : Jets5) :
    mix i j (u*v) ∈ W := by
  induction i generalizing u v with
  | zero =>
    induction j generalizing u v with
    | zero => exact W.mul_mem_left _ (hv 0 le_rfl 0 le_rfl)
    | succ j ih =>
      rw [←v_mix,dmix,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm v (pderiv 4 u),mix_add]
      refine W.add_mem (ih ?_ u) (ih ?_ (pderiv 4 u))
      · intro a ha b hb
        rw [←dmix,v_mix]
        exact hv a ha _ (by omega)
      · exact fun a ha b hb => hv a ha b (by omega)
  | succ i ih =>
    rw [←z_mix,dmix,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm v (pderiv 3 u),mix_add]
    refine W.add_mem (ih ?_ u) (ih ?_ (pderiv 3 u))
    · intro a ha b hb
      rw [←dmix,z_mix]
      exact hv _ (by omega) b hb
    · exact fun a ha b hb => hv a (by omega) b hb

/-- Testing after arbitrary multiplication makes this an ideal even for sets of
derivatives that are not closed downward. -/
def filtered (W : Ideal Jets5) (S : Finset (ℕ × ℕ)) : Ideal Jets5 where
  carrier := {f | ∀ u ∈ S, ∀ s, mix u.1 u.2 (s*f) ∈ W}
  add_mem' := by
    intro f g hf hg u hu s
    rw [mul_add,mix_add]
    exact W.add_mem (hf u hu s) (hg u hu s)
  zero_mem' := by
    intro u _ s
    rw [mul_zero,mix,Function.iterate_fixed (map_zero (pderiv 4 : Derivation BaseField Jets5 Jets5)),
      Function.iterate_fixed (map_zero (pderiv 3 : Derivation BaseField Jets5 Jets5))]
    exact W.zero_mem
  smul_mem' := by
    intro c f hf u hu s
    rw [smul_eq_mul,←mul_assoc]
    exact hf u hu _

lemma Axes.chain (h : Axes W x y) (S : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ S, u.1 < p7000 ∧ u.2 < p7000) :
    letI := h.prime
    (S.card : ℕ∞) ≤ Order.coheight ((filtered W S).map (algebraMap Jets5 (Localization.AtPrime W))) := by
  have := h.prime
  let L := Localization.AtPrime W
  let ι := algebraMap Jets5 L
  change (S.card : ℕ∞) ≤ Order.coheight ((filtered W S).map ι)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨u,hu,hmax⟩ := S.exists_max_image (fun u => u.1 + u.2) hne
    have hlt : (filtered W S).map ι < (filtered W (S.erase u)).map ι := by
      refine lt_iff_le_not_ge.mpr ⟨Ideal.map_mono ?_,?_⟩
      · intro f hf v hv
        exact hf v (mem_of_mem_erase hv)
      intro hle
      let q := x^u.1 * y^u.2
      have hq : q ∈ filtered W (S.erase u) := by
        intro v hv s
        obtain ⟨hvu,hvs⟩ := mem_erase.mp hv
        rw [show q = x^u.1 * y^u.2 from rfl,←mul_assoc,
          h.test (hs v hvs).1 (hs v hvs).2 _ _ _ (hmax v hvs)]
        exact or_iff_not_imp_left.mpr fun e => Or.inl fun e' => hvu (Prod.ext (not_not.mp e) e')
      obtain ⟨s,hsw,hprod⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        W.primeCompl L (filtered W S) q).mp (hle (Ideal.mem_map_of_mem ι hq))
      have hm := hprod u hu 1
      rw [one_mul,show q = x^u.1 * y^u.2 from rfl,←mul_assoc,
        h.test (hs u hu).1 (hs u hu).2 _ _ _ le_rfl] at hm
      exact hsw ((hm.resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl))
    have hl := ih _ (erase_ssubset hu) (fun v hv => hs v (mem_of_mem_erase hv))
    have eq : S.card = (S.erase u).card + 1 := by
      rw [card_erase_of_mem hu]
      have := card_pos.mpr hne
      omega
    rw [eq,Nat.cast_succ]
    exact (add_le_add_left hl 1).trans (Order.coheight_add_one_le hlt)

theorem Axes.length (h : Axes W x y) (s : Set Jets5) (hi : i < p7000) (hj : j < p7000)
    (hv : ∀ f ∈ s, FullRect W f i j) :
    (((i+1)*(j+1) : ℕ) : ℕ∞) ≤ localLength (Ideal.span s) W h.prime := by
  have := h.prime
  let S := (range (i+1)) ×ˢ (range (j+1))
  have hs (u : ℕ × ℕ) (hu : u ∈ S) : u.1 ≤ i ∧ u.2 ≤ j := by
    simpa only [S,mem_product,mem_range,Nat.lt_succ_iff] using hu
  have hle : Ideal.span s ≤ filtered W S := by
    apply Ideal.span_le.mpr
    intro f hf u hu t
    exact mix_mul _ _ (fun a ha b hb => hv f hf a (ha.trans (hs u hu).1)
      b (hb.trans (hs u hu).2)) t
  let L := Localization.AtPrime W
  let J := (Ideal.span s).map (algebraMap Jets5 L)
  have hc : (S.card : ℕ∞) ≤ Order.coheight J :=
    (h.chain S (fun u hu => ⟨(hs u hu).1.trans_lt hi,(hs u hu).2.trans_lt hj⟩)).trans
      (Order.coheight_anti (Ideal.map_mono hle))
  rw [show S.card = (i+1)*(j+1) by simp [S]] at hc
  exact hc.trans_eq (Module.length_quotient (R := L) (M := L) (N := J)).symm

end Rect

end
end Koala7054

end RectLength7054

section RectJac7054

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

def jac (u v : Jets5) (a b : Fin 5) : Jets5 := pderiv a u * pderiv b v - pderiv b u * pderiv a v

def trans (u v : Jets5) (b : Fin 5) : Jets5 := u * pderiv b v - v * pderiv b u

lemma trans_mem (hx : x ∈ W) (hy : y ∈ W) (a : Fin 5) : trans x y a ∈ W :=
  W.sub_mem (W.mul_mem_right _ hx) (W.mul_mem_right _ hy)

lemma trans_partial (hx : x ∈ W) (hy : y ∈ W) (a b : Fin 5) :
    pderiv a (trans x y b) ∈ W ↔ jac x y a b ∈ W := by
  have he : pderiv a (trans x y b) = jac x y a b +
      (x * pderiv a (pderiv b y) - y * pderiv a (pderiv b x)) := by
    unfold trans jac
    rw [map_sub,Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [he,W.add_mem_iff_left (W.sub_mem (W.mul_mem_right _ hx) (W.mul_mem_right _ hy))]

theorem transverse (hw : W.IsPrime) (hx : x ∈ W) (hy : y ∈ W) (h : jac x y 3 4 ∉ W) :
    Axes W (trans x y 4) (trans y x 3) := by
  refine ⟨hw,trans_mem hx hy 4,trans_mem hy hx 3,?_,?_,?_,?_⟩
  · rwa [trans_partial hx hy]
  · rw [trans_partial hy hx,show jac y x 4 3 = jac x y 3 4 by unfold jac; ring]
    exact h
  · rw [trans_partial hx hy,jac,sub_self]
    exact W.zero_mem
  · rw [trans_partial hy hx,jac,sub_self]
    exact W.zero_mem

theorem length_jac (hw : W.IsPrime) (hx : x ∈ W) (hy : y ∈ W) (h : jac x y 3 4 ∉ W)
    (s : Set Jets5) (hi : i < p7000) (hj : j < p7000) (hv : ∀ f ∈ s, FullRect W f i j) :
    (((i+1)*(j+1) : ℕ) : ℕ∞) ≤ localLength (Ideal.span s) W hw :=
  (transverse hw hx hy h).length s hi hj hv

end Rect

end
end Koala7054

end RectJac7054

section RectPrism7054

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
abbrev Caps := Fin 5 → Class4
def ok (c : Caps) := ∀ i, Chamber4 (c i).1

def baseSet (c : Caps) : Family := fun i => Support4Cap5 (scaleClass4 2 (c i))
def prism (c : Caps) (b : Fin 5 → ℕ) : Family :=
  fun i => baseSet c i + (2 * b i) • lastSlotSet

instance baseFinite (c : Caps) (i : Fin 5) : Finite (baseSet c i) := by
  unfold baseSet
  infer_instance
instance prismFinite (c : Caps) (b : Fin 5 → ℕ) (i : Fin 5) : Finite (prism c b i) := by
  unfold prism baseSet
  infer_instance

lemma prism_zero (c : Caps) (b : Fin 5 → ℕ) (i : Fin 5) : 0 ∈ prism c b i :=
  ⟨_,zero_mem_support4Cap5 _,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩

def agg (c : Caps) (t : Grade) (I : Finset (Fin 5)) : Class4 :=
  ((∑ i ∈ I, 2 * t i * (c i).1.1,
    ∑ i ∈ I, 2 * t i * (c i).1.2.1,
    ∑ i ∈ I, 2 * t i * (c i).1.2.2.1,
    ∑ i ∈ I, 2 * t i * (c i).1.2.2.2),
    ∑ i ∈ I, 2 * t i * (c i).2)

lemma sum_base {c : Caps} (hc : ok c) (t : Grade) (I : Finset (Fin 5)) :
    Chamber4 (agg c t I).1 ∧
    ∑ i ∈ I, t i • baseSet c i = Support4Cap5 (agg c t I) := by
  induction I using Finset.induction_on with
  | empty => simpa [agg,zeroClass4,zeroCap4] using
      And.intro chamber4_zero support4Cap5_zero.symm
  | insert i I hi ih =>
    have eq : agg c t (insert i I) =
        addClass4 (scaleClass4 (t i) (scaleClass4 2 (c i))) (agg c t I) := by
      simp only [agg,sum_insert hi,addClass4,addCap4,scaleClass4,scaleCap4]
      simp only [←mul_assoc,mul_comm (t i) 2]
    have h2 := chamber4_scale (chamber4_scale (hc i) 2) (t i)
    rw [eq,sum_insert hi,ih.2,baseSet,support4Cap5_nsmul (chamber4_scale (hc i) 2)]
    exact ⟨chamber4_add h2 ih.1,support4Cap5_add h2 ih.1⟩

lemma diag_prism {c : Caps} (hc : ok c) (b : Fin 5 → ℕ) (t : Grade) :
    diagonalExponents (prism c b) t =
      Support4Cap5 (agg c t univ) + (∑ i, t i * (2 * b i)) • lastSlotSet := by
  rw [diagonal_sum,←(sum_base hc t univ).2,Finset.sum_smul,←Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold prism
  rw [nsmul_add,mul_comm (t i),mul_nsmul _ (2 * b i) (t i)]

lemma rank_ground (A : Set Exponent) [Finite A] (ha : ∀ m ∈ A, m 4 = 0) :
    rankQ A (ext5 ⊥) = A.ncard := by
  have he := expand_rank ha ⊥ 0
  rw [zero_smul,add_zero,Ideal.map_bot,geo,Ideal.map_bot,zero_add,one_mul] at he
  rw [←he]
  have hj : Function.Injective (Ideal.Quotient.mkₐ GeoField (⊥ : Ideal GeoJets5)).toLinearMap := by
    intro f g h
    apply sub_eq_zero.mp
    change f - g ∈ (⊥ : Ideal GeoJets5)
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact h
  exact ((Submodule.equivMapOfInjective _ hj (space A)).finrank_eq).symm.trans
    ((Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport GeoField A)).trans
    (Nat.card_coe_set_eq _))

theorem prism_rank {c : Caps} (hc : ok c) (b : Fin 5 → ℕ) (t : Grade) :
    gradedHilbert (slot (prism c b)) (gradedIdeal (prism c b) (geo ⊥)) t =
      ((∑ i, t i * (2*b i)) + 1) * (Support4Cap5 (agg c t univ)).ncard := by
  have hm (m) (h : m ∈ Support4Cap5 (agg c t univ)) : m 4 = 0 := by
    rw [support4Cap5_eq_image] at h
    obtain ⟨x,_,rfl⟩ := h
    exact emb45Exp_apply_last x
  rw [graded_rank _ (prism_zero c b),diag_prism hc,←rank_ground _ hm,←expand_rank hm,
    Ideal.map_bot]

end Rect

end
end Koala7054

end RectPrism7054

section RectCount7054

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

open MvPolynomial
def lin (c : Caps) (r : Class4 → ℕ) : Form :=
  ∑ i, MvPolynomial.X i * C (2 * (r (c i) : ℚ))

def countForm (c : Caps) : Form :=
  let d := lin c fun a => a.1.1
  let t := lin c fun a => a.1.2.1
  let u := lin c fun a => a.1.2.2.1
  let w := lin c fun a => a.1.2.2.2
  let z := lin c fun a => a.2
  C (1/6 : ℚ) * ((z+1) *
    ((u+1) * (6*d*t - 3*d*u - 3*t*t + u*u + 6*d + 3*t - 4*u + 6) -
      (t+u-w) * (t+u-w+1) * (3*(d-t)+(t+u-w)+2)))

lemma eval_lin (c : Caps) (r : Class4 → ℕ) (t : Grade) :
    eval (fun i => (t i : ℚ)) (lin c r) =
      ((∑ i, 2 * t i * r (c i) : ℕ) : ℚ) := by
  rw [lin,map_sum,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,eval_C,eval_X]
  push_cast
  ring

lemma eval_count {c : Caps} (hc : ok c) (t : Grade) :
    eval (fun i => (t i : ℚ)) (countForm c) = ((Support4Cap5 (agg c t univ)).ncard : ℚ) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (card_support4Cap5_eq _ (sum_base hc t univ).1)
  push_cast only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Int.cast_one] at h
  simp only [countForm,map_mul,map_sub,map_add,map_one,map_ofNat,eval_C,eval_lin]
  unfold agg at h ⊢
  linear_combination -(1/6 : ℚ) * h

lemma flat_rep {c : Caps} (hc : ok c) :
    Represents (countForm c) (fun t => gradedHilbert (slot (baseSet c))
      (gradedIdeal (baseSet c) (ext5 ⊥)) t) := by
  refine ⟨0,fun t _ => ?_⟩
  dsimp only
  have h0 : ∀ i, (0 : Exponent) ∈ baseSet c i := fun i => zero_mem_support4Cap5 _
  rw [eval_count hc,graded_rank _ h0,diagonal_sum,(sum_base hc t univ).2,rank_ground]
  intro m hm
  rw [support4Cap5_eq_image] at hm
  obtain ⟨x,_,rfl⟩ := hm
  exact emb45Exp_apply_last x

lemma count_degree {c : Caps} (hc : ok c) : (countForm c).totalDegree ≤ 4 := by
  exact Low48BentCycle.gradedIdeal_degree_le _ _ dimLE4_bot (flat_rep hc)
    (fun t _ n => diagonal_hilbert _ (fun _ => zero_mem_support4Cap5 _) (ext5 ⊥) t n)

theorem prism_rep {c : Caps} (hc : ok c) (b : Fin 5 → ℕ) :
    Represents (factor (fun i => 2 * b i) * countForm c)
      (fun t => gradedHilbert (slot (prism c b)) (gradedIdeal (prism c b) (geo ⊥)) t) := by
  refine ⟨0,fun t _ => ?_⟩
  dsimp only
  rw [map_mul,eval_count hc,factor_eval,prism_rank hc,Nat.cast_mul]

end Rect

end
end Koala7054

end RectCount7054

section RectPermute7054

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

set_option maxHeartbeats 220000
open MvPolynomial
abbrev perm (i : Fin 5) := Equiv.swap 4 i

lemma rename_lin (c : Caps) (r : Class4 → ℕ) (e : Equiv.Perm (Fin 5)) :
    rename e (lin (c ∘ e) r) = lin c r := by
  rw [lin,lin,map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => MvPolynomial.X i * C (2 * (r (c i) : ℚ))))
  apply sum_congr rfl
  intro i _
  rw [map_mul,rename_X,rename_C]
  rfl

lemma rename_count (c : Caps) (e : Equiv.Perm (Fin 5)) :
    rename e (countForm (c ∘ e)) = countForm c := by
  simp only [countForm,map_mul,map_add,map_sub,map_one,map_ofNat,rename_C,rename_lin]

lemma coeff_permute (c : Caps) (i : Fin 5) :
    (countForm c).coeff (squarefree (univ.erase i)) =
      (countForm (c ∘ perm i)).coeff (squarefree (univ.erase 4)) := by
  have hset : ((univ.erase (4 : Fin 5)).image (perm i)) = univ.erase i := by
    ext v
    rw [mem_image,mem_erase]
    have hi : perm i 4 = i := Equiv.swap_apply_left _ _
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨fun h => (mem_erase.mp hj).1 ((perm i).injective (h.trans hi.symm)),mem_univ _⟩
    · rintro ⟨hv,_⟩
      obtain ⟨a,rfl⟩ := (perm i).surjective v
      exact ⟨a,mem_erase.mpr ⟨fun h => hv (h ▸ hi),mem_univ _⟩,rfl⟩
  have hmap : Finsupp.mapDomain (perm i) (squarefree (univ.erase 4)) =
      squarefree (univ.erase i) := by
    rw [←hset,squarefree,squarefree,sum_image (perm i).injective.injOn,Finsupp.mapDomain_finsetSum]
    simp only [unitGrade,Finsupp.mapDomain_single]
  rw [←hmap,←rename_count c (perm i),coeff_rename_mapDomain _ (perm i).injective]

lemma coeff_only {c c' : Caps} {i : Fin 5} (h : ∀ j ≠ i, c j = c' j) :
    (countForm c).coeff (squarefree (univ.erase i)) =
      (countForm c').coeff (squarefree (univ.erase i)) := by
  let A : Ideal Form := Ideal.span {MvPolynomial.X i}
  let π := Ideal.Quotient.mk A
  have hπ : π (MvPolynomial.X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hlin (r : Class4 → ℕ) : π (lin c r) = π (lin c' r) := by
    rw [lin,lin,map_sum,map_sum]
    apply sum_congr rfl
    intro j _
    by_cases hij : j = i
    · simp only [hij,map_mul,hπ,zero_mul]
    · rw [h j hij]
  have hd : countForm c - countForm c' ∈ A := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,sub_eq_zero]
    change π _ = π _
    simp only [countForm,map_mul,map_add,map_sub,hlin]
  obtain ⟨p,hp⟩ := Ideal.mem_span_singleton.mp hd
  have hm : i ∉ (squarefree (univ.erase i)).support := by
    rw [Finsupp.notMem_support_iff,squarefree,Finsupp.finsetSum_apply]
    refine sum_eq_zero fun j hj => ?_
    exact Finsupp.single_eq_of_ne (mem_erase.mp hj).1.symm
  rw [←sub_eq_zero,←coeff_sub,hp,coeff_X_mul',ite_eq_right hm]

def first4 (c : Caps) : Fin 4 → Class4 := fun j => c j.castSucc

def erase4 (c : Caps) : Caps := Fin.lastCases zeroClass4 (first4 c)

lemma ok_erase {c : Caps} (hc : ok c) : ok (erase4 c) := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · rw [erase4,Fin.lastCases_last]; exact chamber4_zero
  · intro j
    simpa only [erase4,Fin.lastCases_castSucc,first4] using hc j.castSucc

lemma erase_eq (c : Caps) (j : Fin 5) (hj : j ≠ 4) : c j = erase4 c j := by
  revert hj
  refine Fin.lastCases ?_ ?_ j
  · intro h; exact (h rfl).elim
  · intro k _
    simp only [erase4,Fin.lastCases_castSucc,first4]

lemma first_flat (c : Caps) : baseSet (erase4 c) = Koala7044.Five.flat (first4 c) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [flat_last,baseSet,erase4,Fin.lastCases_last]
    simpa [scaleClass4,scaleCap4,zeroClass4,zeroCap4] using support4Cap5_zero
  · intro j
    rw [baseSet,erase4,Fin.lastCases_castSucc,flat_first,family4_castSucc]

end Rect

end
end Koala7054

end RectPermute7054

section RectVolume7054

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

set_option maxHeartbeats 340000
open MvPolynomial

lemma base4_rep {c : Caps} (hc : ok c) :
    Represents (countForm (erase4 c))
      (fun t => gradedHilbert (slot (family4 (first4 c)))
        (gradedIdeal (family4 (first4 c)) (ext5 ⊥)) t) := by
  obtain ⟨N,hN⟩ := flat_rep (ok_erase hc)
  refine ⟨N,fun t ht => ?_⟩
  rw [hN t ht]
  dsimp only
  rw [graded_rank (baseSet (erase4 c)) (fun _ => zero_mem_support4Cap5 _),graded_rank _ (zero_mem_family4 _)]
  congr 1
  rw [first_flat,←layers_simple,layers_eq]
  unfold rankQ
  rw [expand_base]

lemma coeff4 {c : Caps} (hc : ok c) :
    (countForm c).coeff (squarefree (univ.erase 4)) / (2 : ℚ)^4 =
      (I4 (c 0) (c 1) (c 2) (c 3) : ℚ) := by
  rw [coeff_only (erase_eq c)]
  have h := mixedDeg4_bot_eq_I4 (first4 c) (fun i => hc i.castSucc)
  unfold mixedDeg4 at h
  rw [show (univ.image Fin.castSucc : Finset (Fin 5)) = univ.erase 4 by decide,
    mixedDegree_eq _ _ _ (base4_rep hc)
     (fun t _ n => diagonal_hilbert _ (zero_mem_family4 _) (ext5 ⊥) t n),
    show (univ.erase (4 : Fin 5)).card = 4 by decide] at h
  exact h

def complementary (c : Caps) (i : Fin 5) : ℤ :=
  I4 (c (perm i 0)) (c (perm i 1)) (c (perm i 2)) (c (perm i 3))

lemma coeff_at {c : Caps} (hc : ok c) (i : Fin 5) :
    (countForm c).coeff (squarefree (univ.erase i)) / (2 : ℚ)^4 =
      (complementary c i : ℚ) := by
  rw [coeff_permute c i]
  exact coeff4 (c := c ∘ perm i) (fun j => hc _)

lemma linear_coeff {p : Form} (hp : p.totalDegree ≤ 4) (b : Fin 5 → ℕ) :
    (factor b * p).coeff (squarefree univ) =
      ∑ i, (b i : ℚ) * p.coeff (squarefree (univ.erase i)) := by
  have h0 : p.coeff (squarefree univ) = 0 := by
    by_contra hn
    have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
    change (squarefree univ).degree ≤ p.totalDegree at hd
    rw [squarefree_degree,card_univ,Fintype.card_fin] at hd
    omega
  rw [Koala7044.Five.factor,add_mul,one_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h0,zero_add,
    sum_mul,MvPolynomial.coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  have hsm : squarefree univ = squarefree (univ.erase i) + Finsupp.single i 1 :=
    (sum_erase_add univ unitGrade (mem_univ i)).symm
  rw [mul_assoc,MvPolynomial.coeff_C_mul,hsm,add_comm (squarefree _),MvPolynomial.coeff_X_mul]

def volume (c : Caps) (b : Fin 5 → ℕ) : ℤ :=
  ∑ i, (b i : ℤ) * complementary c i

theorem mass_full {c : Caps} (hc : ok c) (b : Fin 5 → ℕ) :
    mixedDegree (prism c b) (geo ⊥) univ = (volume c b : ℚ) := by
  rw [mixedDegree_eq _ _ _ (prism_rep hc b)
    (fun t _ n => diagonal_hilbert _ (prism_zero c b) (geo ⊥) t n),
    linear_coeff (count_degree hc),card_univ,Fintype.card_fin,
    Finset.sum_div,volume,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,Int.cast_natCast,←coeff_at hc i]
  push_cast
  ring

end Rect

end
end Koala7054

end RectVolume7054

section RectCuts7054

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

structure Bounds where
  c : Caps
  b : Fin 5 → ℕ
  valid : ok c
  covers : CoversCoords4 (first4 c)
  extra : ∃ i, 0 < b i

def Bounds.shape (D : Bounds) : Shape where
  B := prism D.c D.b
  finite := prismFinite _ _
  zero := prism_zero _ _
  coords := by
    intro v
    obtain ⟨i,hi⟩ := coords_family4 D.covers v
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · rw [family4_last]
      intro hv
      obtain ⟨j,hj⟩ := D.extra
      refine ⟨j,0,zero_mem_support4Cap5 _,_,?_,zero_add _⟩
      obtain ⟨n,hn,he⟩ := (last_interval 1 _).mp (by simpa using hv)
      exact (last_interval _ _).mpr ⟨n,by omega,he⟩
    · intro k
      rw [family4_castSucc]
      intro hk
      exact ⟨k.castSucc,_,hk,0,zero_mem_nsmul_lastSlotSet _,add_zero _⟩

lemma Bounds.full (D : Bounds) : mass D.shape ⊥ univ = (volume D.c D.b : ℚ) :=
  mass_full D.valid D.b

lemma Bounds.fits (D : Bounds) (i : Fin 5) {f : Poly5} (h : Size f (D.c i) (D.b i)) :
    Fits D.shape i f := by
  have hle : leClass4 (D.c i) (scaleClass4 2 (D.c i)) := by
    rcases D.c i with ⟨⟨d,t,u,w⟩,a⟩
    unfold leClass4 leCap4 scaleClass4 scaleCap4
    dsimp
    omega
  refine ⟨(h.mono hle (show D.b i ≤ 2 * D.b i by omega)).support,?_⟩
  rw [←map_pow]
  exact (h.pow 2).support

lemma ambient : Bound ⊥ 5 := by
  rw [Bound,geo,Ideal.map_bot]
  exact K1_13_6_2_4.ambient_dim

def pair (f g : Poly5) : Ideal Poly5 := Ideal.span {f} ⊔ Ideal.span {g}
def triple (f g r : Poly5) : Ideal Poly5 := pair f g ⊔ Ideal.span {r}

lemma trio_span (f g r : Poly5) : triple f g r = Ideal.span {f,g,r} := by
  rw [triple,pair,←Ideal.span_union,←Ideal.span_union]
  congr 1
  ext x
  simp
  tauto

structure Regular (f g r : Poly5) : Prop where
  one : f ≠ 0
  two : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) g)
  three : IsLeftRegular (Ideal.Quotient.mk (pair f g) r)

variable {f g r : Poly5}

lemma Regular.start (h : Regular f g r) : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly5) f) :=
  IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    (mt Ideal.Quotient.eq_zero_iff_mem.mp (show f ∉ (⊥ : Ideal Poly5) from h.one))

lemma Regular.bound1 (h : Regular f g r) : Bound (Ideal.span {f}) 4 := by
  simpa only [bot_sup_eq] using after_section h.start (d := 4) ambient

lemma Regular.bound2 (h : Regular f g r) : Bound (pair f g) 3 :=
  after_section h.two h.bound1

lemma Regular.bound3 (h : Regular f g r) : Bound (triple f g r) 2 :=
  after_section h.three h.bound2

lemma Regular.mass3 (h : Regular f g r) (D : Bounds)
    (hf : Size f (D.c 0) (D.b 0)) (hg : Size g (D.c 1) (D.b 1))
    (hr : Size r (D.c 2) (D.b 2)) :
    mass D.shape (triple f g r) {3,4} ≤ (volume D.c D.b : ℚ) := by
  have h1 := cut_mass D.shape ⊥ {1,2,3,4} 0 (by decide) ambient f (D.fits _ hf) h.start
  rw [bot_sup_eq,show ({0,1,2,3,4} : Finset (Fin 5)) = univ by decide,D.full] at h1
  have h2 := cut_mass D.shape (Ideal.span {f}) {2,3,4} 1 (by decide) h.bound1 g (D.fits _ hg) h.two
  have h3 := cut_mass D.shape (pair f g) {3,4} 2 (by decide) h.bound2 r (D.fits _ hr) h.three
  exact h3.trans (h2.trans h1)

theorem Regular.charge (h : Regular f g r) (D : Bounds)
    (hf : Size f (D.c 0) (D.b 0)) (hg : Size g (D.c 1) (D.b 1))
    (hr : Size r (D.c 2) (D.b 2)) (T : Finset (Ideal Poly5)) (w : Ideal Poly5 → ℕ)
    (hm : ∀ W ∈ T, ∃ hw : (triple f g r).IsMinimalPrime W,
      (w W : ℕ∞) ≤ localLength (triple f g r) W hw.isPrime) :
    (∑ W ∈ T, (w W : ℚ) * mass D.shape W {3,4}) ≤ (volume D.c D.b : ℚ) :=
  (cycleComparison D.shape _ {3,4} h.bound3 T id w (Set.injOn_id _) hm).trans (h.mass3 D hf hg hr)

end Rect

end
end Koala7054

end RectCuts7054

section RectTransfer7054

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

open Koala7049.Lift (FullRect)

lemma transfer {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I P : Ideal R) (Q : Ideal S) (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hq : ∀ x, e x ∈ Q ↔ x ∈ P) :
    localLength I P hP = localLength (I.map e) Q hQ := by
  let A := Localization.AtPrime P
  let B := Localization.AtPrime Q
  have hm : P.primeCompl.map e.toMonoidHom = Q.primeCompl := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [Submonoid.mem_map,Ideal.mem_primeCompl_iff,hq]
    exact ⟨fun ⟨u,hu,he⟩ => (e.injective he : u = x) ▸ hu,fun hx => ⟨x,hx,rfl⟩⟩
  let E : A ≃+* B := IsLocalization.ringEquivOfRingEquiv A B e hm
  let J := I.map (algebraMap R A)
  let K := (I.map e).map (algebraMap S B)
  have eq : E.idealComapOrderIso.symm J = K := by
    change J.map E.toRingHom = (I.map e.toRingHom).map _
    have he : E.toRingHom.comp (algebraMap R A) = (algebraMap S B).comp e.toRingHom := by
      ext x
      exact IsLocalization.ringEquivOfRingEquiv_eq hm x
    rw [show J = I.map (algebraMap R A) from rfl,Ideal.map_map,Ideal.map_map,he]
  change Module.length A (A ⧸ J) = Module.length B (B ⧸ K)
  rw [Module.length_quotient,Module.length_quotient]
  exact (Order.coheight_orderIso E.idealComapOrderIso.symm J).symm.trans (congrArg _ eq)

variable {W : Ideal Poly5} {x y : Jets5} {m g : ℕ}

abbrev liftIdeal (W : Ideal Poly5) := W.map (pack BaseField)

lemma pack_length (I : Ideal Poly5) (hw : W.IsPrime) :
    localLength I W hw = localLength (liftIdeal I) (liftIdeal W)
      (Ideal.map_isPrime_of_equiv (pack BaseField)) :=
  transfer (pack BaseField).toRingEquiv I W (liftIdeal W) hw _ (fun _ => mem_pack)

def orderAt (W : Ideal Poly5) (m g : ℕ) (f : Poly5) :=
  FullRect (liftIdeal W) (pack BaseField f) m g

lemma length_span (hw : W.IsPrime) (h : Axes (liftIdeal W) x y)
    (S : Set Poly5) (hm : m < p7000) (hg : g < p7000)
    (hs : ∀ f ∈ S, orderAt W m g f) :
    (((m+1)*(g+1) : ℕ) : ℕ∞) ≤ localLength (Ideal.span S) W hw := by
  rw [pack_length _ hw,liftIdeal,Ideal.map_span]
  apply h.length _ hm hg
  rintro _ ⟨f,hf,rfl⟩
  exact hs f hf

theorem length3 (hw : W.IsPrime) (h : Axes (liftIdeal W) x y) (hm : m < p7000)
    (hg : g < p7000) {f r s : Poly5} (hf : orderAt W m g f) (hr : orderAt W m g r) (hs : orderAt W m g s) :
    (((m+1)*(g+1) : ℕ) : ℕ∞) ≤ localLength (triple f r s) W hw := by
  rw [trio_span]
  apply length_span hw h _ hm hg
  intro t ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl
  · exact hf
  · exact hr
  · exact hs

end Rect

end
end Koala7054

end RectTransfer7054
