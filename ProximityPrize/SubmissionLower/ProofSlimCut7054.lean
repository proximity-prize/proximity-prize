import ProximityPrize.SubmissionLower.ProofSlimRelation7054
import ProximityPrize.SubmissionLower.ProofSlimThicker7054
import ProximityPrize.SubmissionLower.Bezoutian3Cap7000

set_option autoImplicit false
set_option Elab.async false

section SlimCut7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

def bound (I P : Ideal Poly3Z) (n : ℕ) :=
  ∀ Q : Ideal Poly3Z, Q.IsPrime → I ≤ Q → Q < P → (affineHilbertPolynomial Q).natDegree ≤ n

lemma bound.start {a : Poly3Z} (ha : a ≠ 0) :
    bound (Ideal.span {a}) P 2 := by
  intro Q hQ hle _
  have h := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    (show (⊥ : Ideal Poly3Z).IsPrime by infer_instance) (f := a)
    (by simpa using ha) le_rfl).1
  rw [bot_sup_eq,natDegree_affineHilbertPolynomial_bot,Nat.card_fin] at h
  exact (natDegree_affineHilbertPolynomial_le_of_le hle).trans h

lemma bound.step (h : bound I P (n+1))
    (he : ∀ Q : Ideal Poly3Z, Q.IsPrime → Q < P → ∃ a ∈ rows c P, a ∉ Q) :
    ∃ a ∈ rows c P, bound (I ⊔ Ideal.span {a}) P n := by
  let T := I.minimalPrimesFinset.filter (· < P)
  let W := fun Q : Ideal Poly3Z => (Q.restrictScalars RatZ).comap (rows c P).subtype
  have hw : ∀ Q ∈ T, W Q ≠ ⊤ := by
    intro Q hQ htop
    obtain ⟨hq,hlt⟩ := mem_filter.mp hQ
    obtain ⟨a,ha,hn⟩ := he Q (Ideal.mem_minimalPrimesFinset.mp hq).isPrime hlt
    exact hn (show (⟨a,ha⟩ : rows c P) ∈ W Q by rw [htop]; trivial)
  obtain ⟨a,ha⟩ := Koala7000.FloorBeforeFrob.exists_not_mem_finset_proper_subspace
    (F := RatZ) (V := ↥(rows c P)) T W hw
  refine ⟨a.val,a.property,?_⟩
  intro V hv hle hlt
  have := hv
  obtain ⟨Q,hQ,hqv⟩ := Ideal.exists_minimalPrimes_le (show I ≤ V from le_sup_left.trans hle)
  have hqp : Q < P := lt_of_le_of_lt hqv hlt
  have hn : a.val ∉ Q := ha Q (mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hQ,hqp⟩)
  have h1 := h Q hQ.isPrime hQ.le hqp
  have h2 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hQ.isPrime hn le_rfl).1
  have h3 := natDegree_affineHilbertPolynomial_le_of_le
    (show Q ⊔ Ideal.span {a.val} ≤ V from sup_le hqv (le_sup_right.trans hle))
  omega

lemma bound.close (h : bound I P 0) (hp : P.IsPrime) (hi : I ≤ P) :
    I.IsMinimalPrime P := by
  refine ⟨⟨hp,hi⟩,fun Q hQ hqp => ?_⟩
  by_contra hn
  have := hQ.1
  have h0 := Nat.eq_zero_of_le_zero (h Q hQ.1 hQ.2 (lt_of_le_not_ge hqp hn))
  have hF := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h0
  have hfield : IsField (Poly3Z ⧸ Q) :=
    (Algebra.IsIntegral.isField_iff_isField (R := RatZ) (S := Poly3Z ⧸ Q)
      (RingHom.injective (algebraMap RatZ (Poly3Z ⧸ Q)))).mp (Field.toIsField RatZ)
  have hmax := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
  exact hn (hmax.eq_of_le hp.ne_top hqp).ge

end Slim

end
end Koala7054

end SlimCut7054

section SlimReplace7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

def Cover (c : Cap4) (P : Ideal Poly3Z) :=
  ∀ Q : Ideal Poly3Z, Q.IsPrime → Q < P → ∃ a ∈ rows c P, a ∉ Q

lemma cover_three (h : (Ideal.span {f,g,r}).IsMinimalPrime P)
    (hf : f ∈ room c) (hg : g ∈ room c) (hr : r ∈ room c) : Cover c P := by
  intro Q hq hlt
  by_contra! he
  have hs : ∀ a ∈ ({f,g,r} : Set Poly3Z), a ∈ room c := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro a (rfl|rfl|rfl)
    · exact hf
    · exact hg
    · exact hr
  have hh : Ideal.span {f,g,r} ≤ Q :=
    Ideal.span_le.mpr (fun a ha => he a ⟨hs a ha,h.le (Ideal.subset_span ha)⟩)
  exact hlt.not_ge (h.2 ⟨hq,hh⟩ hlt.le)

lemma room_le (hc : leCap4 c e) : room c ≤ room e := by
  intro a ha
  apply room_iff.mpr
  intro m hm
  have hh := room_iff.mp ha m hm
  unfold exps Support4Cap3 at hh ⊢
  exact ⟨hh.1.trans hc.2.2.1,hh.2.1.trans hc.2.1,hh.2.2.1.trans hc.2.2.2,
    hh.2.2.2.trans hc.1⟩

lemma finish {a b q : Poly3Z} (ha : a ∈ P) (hb : b ∈ P) (hq : q ∈ P)
    (hp : P.IsPrime) (h : bound (Ideal.span {a} ⊔ Ideal.span {b} ⊔ Ideal.span {q}) P 0) :
    (Ideal.span {a,b,q}).IsMinimalPrime P := by
  have he : Ideal.span {a,b,q} = Ideal.span {a} ⊔ Ideal.span {b} ⊔ Ideal.span {q} := by
    rw [←Ideal.span_union,←Ideal.span_union]
    congr 1
    ext x
    simp
    tauto
  rw [he]
  exact h.close hp (sup_le (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    ((Ideal.span_singleton_le_iff_mem _).mpr hb)) ((Ideal.span_singleton_le_iff_mem _).mpr hq))

theorem Cover.replace_one [Module.Finite RatZ (Poly3Z ⧸ P)] (h : Cover c P)
    (hp : P.IsPrime) (he : Chamber4 e) (hn : Module.finrank RatZ (Poly3Z ⧸ P) < count e) :
    ∃ a ∈ room e, ∃ b ∈ room c, ∃ q ∈ room c, (Ideal.span {a,b,q}).IsMinimalPrime P := by
  obtain ⟨a,ha,ha0⟩ := first_row he hn
  obtain ⟨b,hb,h₂⟩ := (bound.start ha0).step h
  obtain ⟨q,hq,h₃⟩ := h₂.step h
  exact ⟨a,ha.1,b,hb.1,q,hq.1,finish ha.2 hb.2 hq.2 hp h₃⟩

end Slim

end
end Koala7054

end SlimReplace7054

section SlimBox7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

def box (a b : ℕ) : Cap4 := (a,b,b/2,b)

lemma chamber_box {a b : ℕ} (h : b ≤ a) : Chamber4 (box a b) := by
  unfold box Chamber4
  simp only
  omega

def idx (f : Poly3Z) := f.weightedTotalDegree (fun i => i.val)

lemma idx_le {b : ℕ} : idx f ≤ b ↔ ∀ m ∈ f.support, m 1 + 2 * m 2 ≤ b := by
  unfold idx weightedTotalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun m _ => ?_
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_three]
  simp only [smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
  omega

lemma td_le {a : ℕ} : f.totalDegree ≤ a ↔ ∀ m ∈ f.support, m 0 + m 1 + m 2 ≤ a := by
  unfold totalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun m _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_three]

lemma mem_box {a b : ℕ} : f ∈ room (box a b) ↔ f.totalDegree ≤ a ∧ idx f ≤ b := by
  rw [room_iff,td_le,idx_le]
  unfold box exps Support4Cap3
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨fun m hm => (h m hm).2.2.2,fun m hm => (h m hm).2.2.1⟩,
    fun h m hm => by have := h.1 m hm; have := h.2 m hm; omega⟩

theorem prime_part (hp : P.IsPrime) (hf : f ∈ P) (hn : f ≠ 0) :
    ∃ a : Poly3Z, Prime a ∧ a ∈ P ∧ a ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem P hf hu)).elim
  | h₃ a p ha hq ih =>
    rcases hp.mem_or_mem hf with h|h
    · exact ⟨_,hq,h,dvd_mul_right _ _⟩
    obtain ⟨x,hx,hp,hxa⟩ := ih h ha
    exact ⟨x,hx,hp,hxa.trans (dvd_mul_left _ _)⟩

lemma box_dvd {a b : ℕ} (hg : g ∈ room (box a b)) (hn : g ≠ 0) (hd : f ∣ g) :
    f ∈ room (box a b) := by
  obtain ⟨h1,h2⟩ := mem_box.mp hg
  exact mem_box.mpr ⟨(totalDegree_le_of_dvd_of_isDomain hd hn).trans h1,
    (weightedTotalDegree_le_of_dvd _ hd hn).trans h2⟩

end Slim

end
end Koala7054

end SlimBox7054

section SlimSecond7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

instance room_finite (c : Cap4) : Module.Finite RatZ (room c) := by
  have hf : (exps c).Finite := Support4Cap3_finite _ _ _ _
  exact restrictSupport_finite hf

theorem second [Module.Finite RatZ (Poly3Z ⧸ P)] (hc : Chamber4 c)
    (he : Chamber4 e) (h : Module.finrank RatZ (Poly3Z ⧸ P) + count e < count c)
    (hsmall : ∀ y, f * y ∈ room c → y ∈ room e) :
    ∃ g ∈ rows c P, ¬ f ∣ g := by
  let ρ := ((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room c).subtype
  let μ := (LinearMap.mulLeft RatZ f).comp (room e).subtype
  have hr := LinearMap.finrank_range_add_finrank_ker (K := RatZ) (V := ↥(room c)) (V₂ := Poly3Z ⧸ P) ρ
  have hr' := Submodule.finrank_le (LinearMap.range ρ)
  have hm := LinearMap.finrank_range_le (R := RatZ) μ
  rw [room_rank he] at hm
  rw [room_rank hc] at hr
  by_contra! hdiv
  let σ := (room c).subtype.comp (LinearMap.ker ρ).subtype
  have hi : Function.Injective σ :=
    (room c).subtype_injective.comp (LinearMap.ker ρ).subtype_injective
  have hsub : LinearMap.range σ ≤ LinearMap.range μ := by
    rintro _ ⟨x,rfl⟩
    have hmem : σ x ∈ rows c P :=
      ⟨x.val.property,Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp x.property)⟩
    obtain ⟨y,hy⟩ := hdiv _ hmem
    have hye : y ∈ room e := hsmall _ (hy ▸ hmem.1)
    exact ⟨⟨y,hye⟩,hy.symm⟩
  have ht := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi] at ht
  omega

end Slim

end
end Koala7054

end SlimSecond7054

section SlimPair7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

lemma pair_bound (hf : Prime f) (h : ¬ f ∣ g) :
    bound (Ideal.span {f} ⊔ Ideal.span {g}) P 1 := by
  intro Q hQ hle _
  have h0 := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have h1 : g ∉ Ideal.span {f} := fun ht => h (Ideal.mem_span_singleton.mp ht)
  have h2 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    h0 h1 le_rfl).1
  have h3 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    (show (⊥ : Ideal Poly3Z).IsPrime by infer_instance) (f := f) (by simpa using hf.ne_zero) le_rfl).1
  rw [bot_sup_eq,natDegree_affineHilbertPolynomial_bot,Nat.card_fin] at h3
  have h4 := natDegree_affineHilbertPolynomial_le_of_le hle
  omega

variable {a b d w : ℕ}

lemma product_box {y : Poly3Z} (hf : f ≠ 0) (hy : y ≠ (0 : Poly3Z)) (h : f * y ∈ room (box d w)) :
    f.totalDegree + y.totalDegree ≤ d ∧ idx f + idx y ≤ w := by
  have hh := mem_box.mp h
  unfold idx at hh ⊢
  rw [totalDegree_mul_of_isDomain hf hy,weightedTotalDegree_mul _ _ _ hf hy] at hh
  exact hh


theorem another [Module.Finite RatZ (Poly3Z ⧸ P)] (hf : Prime f) (hs : f ∉ room (box a b))
    (hw : w + a + 1 ≤ d)
    (h : Module.finrank RatZ (Poly3Z ⧸ P) +
      max (count (box (d-a-1) w)) (count (box d (w-b-1))) < count (box d w)) :
    ∃ g ∈ rows (box d w) P, ¬ f ∣ g := by
  rw [mem_box] at hs
  have hc : Chamber4 (box d w) := chamber_box (by omega)
  by_cases hx : a < f.totalDegree
  · refine second hc (chamber_box (show w ≤ d-a-1 by omega)) ?_ ?_
    · omega
    intro y hy
    by_cases hz : y = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hh := product_box hf.ne_zero hz hy
    rw [mem_box]; omega
  · refine second hc (chamber_box (show w-b-1 ≤ d by omega)) ?_ ?_
    · omega
    intro y hy
    by_cases hz : y = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hh := product_box hf.ne_zero hz hy
    rw [mem_box]; omega

end Slim

end
end Koala7054

end SlimPair7054

section SlimCombine7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

theorem Cover.replace_two [Module.Finite RatZ (Poly3Z ⧸ P)]
    {i j d w : ℕ} (h : Cover c P) (hp : P.IsPrime)
    (hij : j ≤ i) (hd : w + 1 ≤ d)
    (h₁ : Module.finrank RatZ (Poly3Z ⧸ P) < count (box i j))
    (h₂ : Module.finrank RatZ (Poly3Z ⧸ P) +
      max (count (box (d-1) w)) (count (box d (w-1))) < count (box d w)) :
    ∃ a ∈ room (box i j), ∃ b ∈ room (box d w), ∃ q ∈ room c,
      (Ideal.span {a,b,q}).IsMinimalPrime P := by
  obtain ⟨v,hv,hv0⟩ := first_row (chamber_box hij) h₁
  obtain ⟨a,ha,hap,hav⟩ := prime_part hp hv.2 hv0
  have hs : a ∉ room (box 0 0) := by
    intro ht
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (mem_box.mp ht).1)
    have hne : a.coeff 0 ≠ 0 := fun hz => ha.ne_zero (by rw [he,hz,map_zero])
    exact ha.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
  obtain ⟨b,hb,hn⟩ := another (P := P) ha hs hd h₂
  obtain ⟨q,hq,hend⟩ := (pair_bound ha hn).step h
  exact ⟨a,box_dvd hv.1 hv0 hav,b,hb.1,q,hq.1,finish hap hb.2 hq.2 hp hend⟩

def isolatedWith (P : Ideal Poly3Z) (L : Cap4) := ∃ (s : Fin 3 → Cap4) (x : Fin 3 → Poly3Z),
  (∀ i, Chamber4 (s i)) ∧
  leCap4 (addCap4 (addCap4 (s 0) (s 1)) (s 2)) (addCap4 L (3,2,1,3)) ∧
  (∀ i, x i ∈ room (s i)) ∧ (Ideal.span {x 0,x 1,x 2}).IsMinimalPrime P

theorem combine {a b L : Cap4} (ha : Chamber4 a) (hb : Chamber4 b) (hc : Chamber4 c)
    (hle : leCap4 (addCap4 (addCap4 a b) c) (addCap4 L (3,2,1,3)))
    (hh : ∃ x ∈ room a, ∃ y ∈ room b, ∃ z ∈ room c, (Ideal.span {x,y,z}).IsMinimalPrime P) :
    isolatedWith P L := by
  obtain ⟨x,hx,y,hy,z,hz,hi⟩ := hh
  exact ⟨![a,b,c],![x,y,z],by intro i; fin_cases i <;> assumption,hle,
    by intro i; fin_cases i <;> assumption,hi⟩

end Slim

end
end Koala7054

end SlimCombine7054

section SlimTransfer7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

variable {T k : ℕ} {L₀ L : Cap4} {J : Ideal Poly4}

theorem transfer (h : IsolatedCurve22J_7014 T k L₀ J) (hc : Chamber4 L) (hl : 1 ≤ L.1)
    (he : 1000 * Koala7014.IsolatedJet22J.lamMode1 T k L < 129 * p7000)
    (hi : isolatedWith (J.map toPoly3Z) L) : IsolatedCurve22J_7014 T k L J := by
  refine ⟨h.isPrime,hc,hl,he,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p,?_⟩
  obtain ⟨s,x,hs,h1,h2,hh⟩ := hi
  exact ⟨s,x,hs,h1.1,h1.2.1,h1.2.2.1,h1.2.2.2,fun i => room_iff.mp (h2 i),hh⟩

structure Reduce (c L : Cap4) (n : ℕ) where
  i : ℕ
  j : ℕ
  d : ℕ
  w : ℕ
  hc : Chamber4 c
  hij : j ≤ i
  hd : w + 1 ≤ d
  h₁ : n < count (box i j)
  h₂ : n + max (count (box (d-1) w)) (count (box d (w-1))) < count (box d w)
  hsum : leCap4 (addCap4 (addCap4 (box i j) (box d w)) c) (addCap4 L (3,2,1,3))

theorem Reduce.use [Module.Finite RatZ (Poly3Z ⧸ P)] (ρ : Reduce c L n) (hp : P.IsPrime)
    (h : Cover c P) (hn : Module.finrank RatZ (Poly3Z ⧸ P) ≤ n) : isolatedWith P L :=
  combine (chamber_box ρ.hij) (chamber_box (by have := ρ.hd; omega)) ρ.hc ρ.hsum
    (h.replace_two hp ρ.hij ρ.hd (lt_of_le_of_lt hn ρ.h₁)
      (lt_of_le_of_lt (Nat.add_le_add_right hn _) ρ.h₂))

theorem reduce (h : IsolatedCurve22J_7014 T k L₀ J) (hc : Chamber4 L) (hl : 1 ≤ L.1)
    (he : 1000 * Koala7014.IsolatedJet22J.lamMode1 T k L < 129 * p7000)
    (ρ : Reduce c L n) (hf : Cover c (J.map toPoly3Z))
    (hn : Module.finrank RatZ (Poly3Z ⧸ J.map toPoly3Z) ≤ n) :
    IsolatedCurve22J_7014 T k L J := by
  have := h.fin_over_z
  obtain ⟨_,_,_,_,_,_,_,_,hg⟩ := h.isolated
  exact transfer h hc hl he (ρ.use hg.isPrime hf hn)

end Slim

end
end Koala7054

end SlimTransfer7054

section SlimSmaller7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

variable {b d m : ℕ} {q : Poly3Z}

lemma room_of_small (hc : leCap4 (d,d,d,d+d) c) (hf : f.totalDegree ≤ d) :
    f ∈ room c := by
  refine room_le hc (room_iff.mpr (fun a ha => ?_))
  have ht := td_le.mp hf a ha
  change a 2 ≤ d ∧ a 1+a 2 ≤ d ∧ a 1+2*a 2 ≤ d+d ∧ a 0+a 1+a 2 ≤ d
  exact ⟨by omega,by omega,by omega,ht⟩

lemma rank_drop [Module.Finite RatZ (Poly3Z ⧸ P)] (h : I ≤ P)
    (hr : ∀ f ∈ rows c P, f ∈ I) (hc : leCap4 (d,d,d,d+d) c) :
    affineHilbertFunction I d ≤ Module.finrank RatZ (Poly3Z ⧸ P) := by
  let l := (Ideal.Quotient.factorₐ RatZ h).toLinearMap.domRestrict (quotientDegreeLE I d)
  have hi : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    rintro ⟨a,ha⟩ h0
    obtain ⟨x,hx,rfl⟩ := mem_quotientDegreeLE.mp ha
    have he : Ideal.Quotient.mk P x = 0 := h0
    have hm : x ∈ I := hr x ⟨room_of_small hc hx,Ideal.Quotient.eq_zero_iff_mem.mp he⟩
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  exact LinearMap.finrank_le_finrank_of_injective hi

/-- Shrink a large last cut whenever it has high tangential order
relative to one equation of the smaller system. -/
lemma Grow.cover [Module.Finite RatZ (Poly3Z ⧸ P)]
    (h : Grow b m n d) (hm : 0 < m) (hp : P.IsMaximal)
    (hmax : Module.finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hc : leCap4 (d,d,d,d+d) c)
    (hf : f ∈ rows c P) (hq : q.totalDegree ≤ b)
    (ho : q ∈ Ideal.span {f} ⊔ P^m)
    (hcut : ∀ I : Ideal Poly3Z, I.IsPrime → I < P →
      (∀ a ∈ rows c P, a ∈ I) → q ∉ I) : Cover c P := by
  intro I hi hl
  by_contra! he
  have hfI : Ideal.span {f} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr (he f hf)
  have hqI : q ∈ I ⊔ P^m := (sup_le_sup hfI le_rfl) ho
  exact (not_le.mpr (h.rank hm hp hmax hi hl (hcut I hi hl he) hqI hq)) (rank_drop hl.le he hc)

end Slim

end
end Koala7054

end SlimSmaller7054

section SlimProject7054

set_option maxHeartbeats 700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial Koala7044.Five Koala7049.Lift
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7054.Rect

variable {f g x y : Jets5} {t i : Fin 3} {W : Ideal Jets5} {P : Ideal Poly3Z} {n : ℕ}


def reduce5 : Jets5 →+* Poly3Z := toPoly3Z.comp
  ((Polynomial.evalRingHom (powZ p7000)).comp (pack BaseField).symm.toAlgHom.toRingHom)

lemma reduce5_pack (h : Poly5) :
    reduce5 (pack BaseField h) = toPoly3Z (Polynomial.eval (powZ p7000) h) := by
  simp [reduce5]

lemma reduce5_send {S : Ideal Poly4} (h : f ∈ sheet S) : reduce5 f ∈ S.map toPoly3Z := by
  obtain ⟨v,rfl⟩ := (pack BaseField).surjective f
  rw [reduce5_pack]
  exact Ideal.mem_map_of_mem _ (sheet_mem.mp h)

lemma reduce5_C (r : BaseField) :
    reduce5 (C r) = C (algebraMap BaseField RatZ r) := by
  have he : pack BaseField (Polynomial.C (C r)) = C r := by simp [pack_C]
  rw [←he,reduce5_pack,Polynomial.eval_C,toPoly3Z,MvPolynomial.eval₂Hom_C]; rfl

lemma reduce5_old (i : Fin 4) :
    reduce5 (MvPolynomial.X i.castSucc) = toPoly3Z (MvPolynomial.X i) := by
  have he : pack BaseField (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i.castSucc := by simp [pack_C]
  rw [←he,reduce5_pack,Polynomial.eval_C]

lemma reduce5_xyz (i : Fin 3) :
    reduce5 (MvPolynomial.X i.castSucc.castSucc) = MvPolynomial.X i := by
  rw [reduce5_old,toPoly3Z,MvPolynomial.eval₂Hom_X']
  fin_cases i <;> rfl

lemma reduce5_zz : reduce5 (MvPolynomial.X 3) = C (algebraMap (Polynomial BaseField) RatZ Polynomial.X) := by
  rw [show (3:Fin 5) = (3:Fin 4).castSucc from rfl,reduce5_old,toPoly3Z,
    MvPolynomial.eval₂Hom_X']; rfl

lemma reduce5_vv :
    reduce5 (MvPolynomial.X 4) = C ((algebraMap (Polynomial BaseField) RatZ Polynomial.X)^p7000) := by
  rw [←pack_X (K:=BaseField),reduce5_pack,Polynomial.eval_X,powZ,map_pow,map_pow]
  rw [toPoly3Z,MvPolynomial.eval₂Hom_X'];rfl

lemma red_D_X (t : Fin 3) (j : Fin 5) :
    reduce5 (pderiv t.castSucc.castSucc (MvPolynomial.X j)) = grad3 (L:=RatZ) t (reduce5 (MvPolynomial.X j)) := by
  have hi (i : Fin 3) :
      reduce5 (pderiv t.castSucc.castSucc (MvPolynomial.X i.castSucc.castSucc)) =
        grad3 (L:=RatZ) t (reduce5 (MvPolynomial.X i.castSucc.castSucc)) := by
    rw [reduce5_xyz]
    by_cases ht : i = t
    · subst i;rw [grad3,pderiv_X_self,pderiv_X_self,map_one]
    · rw [grad3,pderiv_X_of_ne (show i.castSucc.castSucc ≠ t.castSucc.castSucc by simp [ht]),
        pderiv_X_of_ne ht,map_zero]
  fin_cases j
  · exact hi 0
  · exact hi 1
  · exact hi 2
  · change reduce5 (pderiv t.castSucc.castSucc (MvPolynomial.X 3)) = grad3 (L:=RatZ) t (reduce5 (MvPolynomial.X 3))
    rw [reduce5_zz,grad3,pderiv_C,pderiv_X_of_ne (by fin_cases t <;> decide),map_zero]
  · change reduce5 (pderiv t.castSucc.castSucc (MvPolynomial.X 4)) = grad3 (L:=RatZ) t (reduce5 (MvPolynomial.X 4))
    rw [reduce5_vv,grad3,pderiv_C,pderiv_X_of_ne (by fin_cases t <;> decide),map_zero]

lemma red_D (t : Fin 3) (f : Jets5) :
    reduce5 (pderiv t.castSucc.castSucc f) = grad3 (L:=RatZ) t (reduce5 f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [reduce5_C,grad3,pderiv_C,pderiv_C,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,red_D_X,hf]

end Slim

end
end Koala7054

end SlimProject7054

section SlimJet7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial Koala7044.Five Koala7049.Lift
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7054.Rect

variable {f g x y : Jets5} {t i : Fin 3} {W : Ideal Jets5} {P : Ideal Poly3Z} {n : ℕ}


lemma reduce_twist (t i : Fin 3) (f g : Jets5) :
    reduce5 (twist t.castSucc.castSucc i.castSucc.castSucc f g) =
      along t (reduce5 f) i (reduce5 g) := by
  rw [Rect.twist,map_sub,map_mul,map_mul,red_D,red_D,red_D,red_D,along_apply]

lemma pass_project (h : Axes W x y) (hd : dim W = 2) (t : Fin 3)
    (he : ∀ a ∈ W, reduce5 a ∈ P)
    (hf : front W 1 1 (n+1) f) (hg : front W 1 1 (n+1) g) :
    pass (along t (reduce5 f)) P n (reduce5 g) := by
  induction n generalizing g with
  | zero => exact he g (fstart hg)
  | succ n ih =>
    rw [pass]
    have hf' := fshrink hf (show n+1 ≤ n+1+1 by omega)
    refine ⟨ih hf' (fshrink hg (by omega)),fun i => ?_⟩
    rw [←reduce_twist]
    exact ih hf' (h.front_twist hd _ hf hg)

lemma order_project (h : Axes W x y) (hd : dim W = 2) (t : Fin 3)
    (he : ∀ a ∈ W, reduce5 a ∈ P) (hm : P.IsMaximal)
    [Module.Finite RatZ (Poly3Z ⧸ P)] (hdp : Module.finrank RatZ (Poly3Z ⧸ P) < p7000)
    (hf : front W 1 1 (n+1) f) (hg : front W 1 1 (n+1) g)
    (hu : reduce5 (pderiv t.castSucc.castSucc f) ∉ P) (hn : n < p7000) :
    reduce5 g ∈ Ideal.span {reduce5 f} ⊔ P^(n+1) := by
  let : Field (Poly3Z ⧸ P) := Ideal.Quotient.field P
  have : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ
  have : Algebra.IsSeparable RatZ (Poly3Z ⧸ P) :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char Bezoutian3Cap7000.prime_p7000 hdp
  have : Algebra.FormallyEtale RatZ (Poly3Z ⧸ P) := Algebra.FormallyEtale.of_isSeparable _ _
  rw [red_D] at hu
  exact pass.at_hypersurface hm (he _ (fstart hf)) hu hn (pass_project h hd t he hf hg)

end Slim

end
end Koala7054

end SlimJet7054
