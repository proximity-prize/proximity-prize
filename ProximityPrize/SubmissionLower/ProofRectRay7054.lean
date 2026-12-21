import ProximityPrize.SubmissionLower.ProofRectSelection7054
import ProximityPrize.SubmissionLower.Solve15Order
import ProximityPrize.SubmissionLower.Port79_24
import ProximityPrize.SubmissionLower.ProofRectBright7054

set_option autoImplicit false
set_option Elab.async false

section RectRay7054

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

open Koala7044.Seed
open scoped ENat
namespace Rect

variable {R : Type} [CommRing R] {J D P : Ideal R} {a b : R}

variable {L : Type} [Field L] [Algebra L R] {i j k : L}

def ray (a b : R) (i : L) : R := a + i • b

lemma ray_step {z : R} (h : z ∈ J.colon {ray a b k}) (hj : j ≠ k)
    (hz : z ∈ D) :
    ray a b i * z ∈ J ⊔ Ideal.span {ray a b j} * D := by
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at h
  let Q := J ⊔ Ideal.span {ray a b j} * D
  have h1 : ray a b j * z ∈ Q :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩)
  have h2 : ray a b k * z ∈ Q := Ideal.mem_sup_left h
  have h3 : (j-k) • (ray a b i * z) ∈ Q := by
    have he : (j-k) • (ray a b i * z) =
        (i-k) • (ray a b j*z) - (i-j) • (ray a b k*z) := by
      simp only [ray, Algebra.smul_def, map_sub]
      ring
    rw [he]
    exact Q.sub_mem ((Q.restrictScalars L).smul_mem _ h1) ((Q.restrictScalars L).smul_mem _ h2)
  change ray a b i * z ∈ Q.restrictScalars L
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hj)] using
    (Q.restrictScalars L).smul_mem (j-k)⁻¹ h3

theorem ray_stable [IsNoetherianRing R] (J : Ideal R) (a b : R) (L : Type)
    [Field L] [Algebra L R] :
    ∃ (D : Ideal R) (s : Finset L), ∀ i ∉ s,
      J.colon {ray a b i} ≤ D ∧
      J ⊔ Ideal.span {ray a b i} * D = J ⊔ Ideal.span {a} * D := by
  let K := fun k : {x : L // x ≠ 0} => J.colon {ray a b k.val}
  let D := ⨆ k, K k
  have hd : IsCompactElement D := (Submodule.fg_iff_compact D).mp (IsNoetherian.noetherian _)
  obtain ⟨s,hs⟩ := hd.exists_finset_of_le_iSup K le_rfl
  refine ⟨D,insert 0 (s.image Subtype.val),?_⟩
  intro i hi
  rw [mem_insert,not_or] at hi
  obtain ⟨hn,hx⟩ := hi
  have hb (u v : L) (hv : ∀ k ∈ s, v ≠ k.val) :
      J ⊔ Ideal.span {ray a b u} * D ≤ J ⊔ Ideal.span {ray a b v} * D := by
    refine sup_le le_sup_left ?_
    refine le_trans (Ideal.mul_mono le_rfl hs) ?_
    simp only [Ideal.mul_iSup]
    apply iSup_le
    intro k
    refine iSup_le fun hk => Ideal.span_singleton_mul_le_iff.mpr ?_
    intro z hz
    exact ray_step hz (hv k hk) ((le_iSup K k) hz)
  have hn' (k) (hk : k ∈ s) : i ≠ k.val := fun h => hx (mem_image.mpr ⟨k,hk,h.symm⟩)
  refine ⟨le_iSup K ⟨i,hn⟩,?_⟩
  simpa only [ray, zero_smul, add_zero] using le_antisymm (hb i 0 (fun k _ => k.property.symm))
    (hb 0 i hn')

end Rect

end
end Koala7054

end RectRay7054

section RectRayBound7054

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

open Koala7044.Seed
open scoped ENat
namespace Rect

variable {R : Type} [CommRing R] {J D P : Ideal R} {a b : R}

variable {L : Type} [Field L] [Algebra L R] {i j k : L}

lemma ray_colon (J D : Ideal R) (a : R) :
    (J ⊔ Ideal.span {a} * D).colon {a} = J.colon {a} ⊔ D := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm x a] at hx
    obtain ⟨w,hw,v,hv,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    have hm : x-z ∈ J.colon {a} := by
      rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,mul_sub,←he,add_sub_cancel_right]
      exact hw
    simpa using (J.colon {a} ⊔ D).add_mem (Ideal.mem_sup_left hm) (Ideal.mem_sup_right hz)
  · refine sup_le ?_ ?_
    · intro z hz
      rw [Submodule.mem_colon_singleton] at hz ⊢
      exact Ideal.mem_sup_left hz
    · intro z hz
      rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm z a]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩)

theorem ray_split (hp : P.IsPrime) (J D : Ideal R) (a : R) :
    localLength (J ⊔ Ideal.span {a} * D) P hp =
    localLength (J.colon {a} ⊔ D) P hp + localLength (J ⊔ Ideal.span {a}) P hp := by
  rw [length_cyclic _ _ hp a,ray_colon,sup_assoc,sup_eq_right.mpr (show Ideal.span {a} * D ≤ _ from Ideal.mul_le_left)]

theorem ray_bound [IsNoetherianRing R] (hp : P.IsPrime) (hJ : localLength J P hp ≠ ⊤)
    (a b : R) (L : Type) [Field L] [Algebra L R] :
    ∃ s : Finset L, ∀ i ∉ s,
      localLength (J ⊔ Ideal.span {ray a b i}) P hp ≤ localLength (J ⊔ Ideal.span {a}) P hp := by
  obtain ⟨D,s,hs⟩ := ray_stable J a b L
  refine ⟨s,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := hs i hi
  have h3 : localLength D P hp ≠ ⊤ :=
    ne_top_of_le_ne_top hJ (length_mono hp (Ideal.le_colon.trans h1))
  have h4 := congrArg (fun I => localLength I P hp) h2
  rw [ray_split, ray_split, sup_eq_right.mpr h1] at h4
  apply (ENat.add_le_add_iff_left h3).mp
  rw [h4]
  exact add_le_add_left (length_mono hp le_sup_right) _

end Rect

end
end Koala7054

end RectRayBound7054

section RectRayPower7054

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

open Koala7044.Seed
open scoped ENat
namespace Rect

variable {R : Type} [CommRing R] {J D P : Ideal R} {a b : R}

lemma off_support (hp : P.IsPrime) (hJ : ¬ J ≤ P) : localLength J P hp = 0 := by
  have := hp
  let A := Localization.AtPrime P
  let f := algebraMap R A
  obtain ⟨s,hs,hsp⟩ := Set.not_subset.mp hJ
  have he : J.map f = ⊤ :=
    (J.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
      (IsLocalization.map_units A (⟨s,hsp⟩ : P.primeCompl))
  change Module.length A (A ⧸ J.map f) = 0
  rw [he]
  exact Module.length_eq_zero

lemma ray_power (hp : P.IsPrime) (J : Ideal R) (a : R) (n : ℕ) :
    localLength (J ⊔ Ideal.span {a^(n+1)}) P hp =
      localLength (J.colon {a} ⊔ Ideal.span {a^n}) P hp +
        localLength (J ⊔ Ideal.span {a}) P hp := by
  rw [pow_succ',←Ideal.span_singleton_mul_span_singleton]
  exact ray_split hp _ _ _

lemma power_finite (hp : P.IsPrime)
    (hl : localLength (J ⊔ Ideal.span {a}) P hp ≠ ⊤) (n : ℕ) :
    localLength (J ⊔ Ideal.span {a^n}) P hp ≠ ⊤ := by
  induction n with
  | zero =>
    rw [pow_zero, off_support]
    · simp
    · exact fun he => hp.ne_top (P.eq_top_iff_one.mpr (he
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self 1))))
  | succ n ih =>
    rw [ray_power]
    rw [Ne, ENat.add_eq_top,not_or]
    exact ⟨ne_top_of_le_ne_top ih
      (length_mono hp (sup_le_sup_right Ideal.le_colon _)),hl⟩

theorem power_short (hp : P.IsPrime) (ha : a ∈ P) {n : ℕ}
    (hl : localLength (J ⊔ Ideal.span {a^n}) P hp < (n : ℕ∞)) :
    localLength J P hp ≤ localLength (J ⊔ Ideal.span {a^n}) P hp := by
  induction n generalizing J with
  | zero => simp at hl
  | succ n ih =>
    by_cases he : J ≤ P
    · have h1 : 1 ≤ localLength (J ⊔ Ideal.span {a}) P hp :=
        (length_vertex hp).symm.le.trans (length_mono hp
          (sup_le he ((Ideal.span_singleton_le_iff_mem _).mpr ha)))
      rw [ray_power,Nat.cast_succ] at hl
      have h2 := lt_of_le_of_lt (add_le_add le_rfl h1) hl
      have h3 := (ENat.add_lt_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h2
      rw [ray_power, length_cyclic J P hp a]
      exact add_le_add (ih h3) le_rfl
    · rw [off_support hp he]
      exact zero_le

end Rect

end
end Koala7054

end RectRayPower7054

section RectRayGeneric7054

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

open Koala7044.Seed
open scoped ENat
namespace Rect

variable {R : Type} [CommRing R] {J D P : Ideal R} {a b : R}

variable {L : Type} [Field L] [Algebra L R] {i j k : L}

lemma ray_out (_hp : P.IsPrime) (ha : a ∉ P) (b : R) (L : Type) [Field L] [Algebra L R] :
    ∃ s : Finset L, ∀ i ∉ s, ray a b i ∉ P := by
  by_cases he : ∃ j : L, ray a b j ∈ P
  · obtain ⟨j,hj⟩ := he
    refine ⟨{j},fun i hi hx => ha ?_⟩
    have h1 : (i-j) • a = i • ray a b j - j • ray a b i := by
      simp only [ray, Algebra.smul_def, map_sub]
      ring
    have h2 : (i-j) • a ∈ P.restrictScalars L := by
      rw [h1]
      exact P.sub_mem ((P.restrictScalars L).smul_mem i hj) ((P.restrictScalars L).smul_mem j hx)
    change a ∈ P.restrictScalars L
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (show i ≠ j by simpa using hi))]
      using (P.restrictScalars L).smul_mem (i-j)⁻¹ h2
  · exact ⟨∅,fun i _ hi => he ⟨i,hi⟩⟩

theorem ray_generic [IsNoetherianRing R] (hp : P.IsPrime) (J : Ideal R)
    (a b : R) (L : Type) [Field L] [Algebra L R] :
    ∃ s : Finset L, ∀ i ∉ s,
      localLength (J ⊔ Ideal.span {ray a b i}) P hp ≤ localLength (J ⊔ Ideal.span {a}) P hp := by
  by_cases ha : a ∈ P
  · by_cases he : localLength (J ⊔ Ideal.span {a}) P hp = ⊤
    · exact ⟨∅,fun _ _ => le_top.trans he.ge⟩
    have h := ENat.natCast_toNat he
    let n := (localLength (J ⊔ Ideal.span {a}) P hp).toNat + 1
    have hn : localLength (J ⊔ Ideal.span {a}) P hp < (n : ℕ∞) := by
      exact lt_of_eq_of_lt h.symm (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    obtain ⟨s,hs⟩ := ray_bound hp (power_finite hp he n) a b L
    refine ⟨s,?_⟩
    intro i hi
    have h1 := hs i hi
    have hpow : Ideal.span {a^n} ≤ Ideal.span {a} :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        ((Ideal.span {a}).pow_mem_of_mem (Ideal.mem_span_singleton_self a) _ (Nat.succ_pos _))
    rw [sup_assoc J _ (Ideal.span {a}), sup_eq_right.mpr hpow, sup_right_comm] at h1
    exact (power_short hp ha (h1.trans_lt hn)).trans h1
  · obtain ⟨s,hs⟩ := ray_out hp ha b L
    refine ⟨s,fun i hi => ?_⟩
    rw [off_support hp (fun he => hs i hi
      (he (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))]
    exact zero_le

end Rect

end
end Koala7054

end RectRayGeneric7054

section RectMinimum7054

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

open Koala7044.Seed
open scoped ENat
namespace Rect

variable {R : Type} [CommRing R] {J D P : Ideal R} {a b : R}

variable {L : Type} [Field L] [Algebra L R] {i j k : L}

structure TestSite (R : Type) [CommRing R] where
  J : Ideal R
  P : Ideal R
  hp : P.IsPrime

namespace TestSite
def cost (e : TestSite R) (x : R) :=
  localLength (e.J ⊔ Ideal.span {x}) e.P e.hp

variable [IsNoetherianRing R] [Infinite L]

omit [IsNoetherianRing R] [Infinite L] in
lemma attain (e : TestSite R) (U : Submodule L R) :
    ∃ a ∈ U, ∀ b ∈ U, e.cost a ≤ e.cost b := by
  have hh : (e.cost '' (U : Set R)).Nonempty := ⟨_,0,U.zero_mem,rfl⟩
  obtain ⟨v,⟨b,hb,rfl⟩,hv⟩ := wellFounded_lt.has_min _ hh
  exact ⟨b,hb,fun a ha => le_of_not_gt (hv _ ⟨a,ha,rfl⟩)⟩

theorem simultaneous (U : Submodule L R) (T : Finset (TestSite R)) :
    ∃ a ∈ U, ∀ e ∈ T, ∀ b ∈ U, e.cost a ≤ e.cost b := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert e T _ ih =>
    obtain ⟨a,ha,h1⟩ := ih
    obtain ⟨b,hb,h2⟩ := e.attain U
    have hh (u : TestSite R) : ∃ s : Finset L, ∀ i ∉ s, u.cost (ray a (b-a) i) ≤ u.cost a :=
      ray_generic u.hp _ _ _ L
    choose s hs using hh
    obtain ⟨t,ht⟩ := ray_generic e.hp e.J b (a-b) L
    obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset
      ((T.biUnion s) ∪ (t.image (fun j => 1-j)))
    rw [mem_union,not_or] at hi
    refine ⟨ray a (b-a) i,U.add_mem ha (U.smul_mem _ (U.sub_mem hb ha)),?_⟩
    intro u hu c hc
    rcases mem_insert.mp hu with rfl|hu
    · have h3 : 1-i ∉ t :=
        fun h => hi.2 (mem_image.mpr ⟨_,h,sub_sub_cancel 1 i⟩)
      have h4 : ray a (b-a) i = ray b (a-b) (1-i) := by
        rw [ray,ray,sub_smul,one_smul,smul_sub,smul_sub]; abel
      rw [h4]
      exact (ht _ h3).trans (h2 c hc)
    · exact (hs u i (fun h => hi.1 (mem_biUnion.mpr ⟨u,hu,h⟩))).trans (h1 u hu c hc)

end TestSite
end Rect

end
end Koala7054

end RectMinimum7054

section RectTight7054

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

variable {U : System} {I P : Ideal Poly5} {T : Finset (Ideal Poly5)}

def Tight (T : Finset (Ideal Poly5)) (U : System) (a : Poly5) :=
  ∀ I ∈ T, ∀ P ∈ T, ∀ hp : P.IsPrime, ∀ b ∈ U,
    localLength (I ⊔ Ideal.span {a}) P hp ≤ localLength (I ⊔ Ideal.span {b}) P hp

theorem Tight.exists (T : Finset (Ideal Poly5)) (U : System) :
    ∃ a ∈ U, Tight T U a := by
  have : Infinite BaseField := Infinite.of_injective _
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
  let j := fun p : {p : Ideal Poly5 × Ideal Poly5 // p.2.IsPrime} =>
    (⟨p.val.1,p.val.2,p.property⟩ : TestSite Poly5)
  let E := ((T ×ˢ T).subtype (fun p => p.2.IsPrime)).image j
  obtain ⟨a,ha,he⟩ := TestSite.simultaneous U E
  refine ⟨a,ha,?_⟩
  intro I hi P hp hh b hb
  exact he _ (mem_image.mpr ⟨⟨(I,P),hh⟩,by simpa using And.intro hi hp,rfl⟩) b hb

lemma Tight.off (h : Tight T U a) (hp : P.IsPrime) (ht : P ∈ T)
    (ha : a ∈ P) : baseOf U P := by
  intro b hb
  by_contra he
  have hk := h P ht P ht hp b hb
  have h1 : P ⊔ Ideal.span {a} = P := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have h2 : ¬ P ⊔ Ideal.span {b} ≤ P :=
    fun hle => he (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b)))
  rw [h1,length_vertex,off_support hp h2] at hk
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) hk

lemma Tight.avoids (h : Tight T U a) (he : I.minimalPrimesFinset ⊆ T) :
    Rect.avoids U I a := fun _ hP => h.off hP.isPrime (he (Ideal.mem_minimalPrimesFinset.mpr hP))

end Rect

end
end Koala7054

end RectTight7054

section RectSerial7054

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

def zeroSpace : Part23.Slices BaseField Poly5 where
  space _ := ⊥
  finite _ := by infer_instance
  mono := monotone_const
  shift g := ⟨0,fun _ x hx => by simp_all⟩

lemma cycles (hp : I.IsMinimalPrime P) :
    (cycleWeight I P : ℕ∞) = localLength I P hp.isPrime := by
  have := hp.isPrime
  exact wt_eq zeroSpace hp

lemma cycles_le {I' : Ideal Poly5} (hp : I.IsMinimalPrime P) (hp' : I'.IsMinimalPrime P)
    (h : localLength I P hp.isPrime ≤ localLength I' P hp'.isPrime) :
    cycleWeight I P ≤ cycleWeight I' P := by
  apply ENat.natCast_le_natCast.mp
  rwa [cycles hp,cycles hp']

lemma reg_sat (I : Ideal Poly5) (a : Poly5) :
    Part24.Regular (saturate I a) a := by
  intro x
  refine ⟨?_,(saturate I a).mul_mem_right _⟩
  rw [mul_comm,← Ideal.Quotient.eq_zero_iff_mem,map_mul,← Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => regular_saturate I a (h.trans (mul_zero _).symm)

lemma complete.powers {z : Poly4} {x : Fin 4 → BaseField}
    (hc : complete (point z x) (l++[a]))
    (hp : P.IsPrime) (hx : P ≤ point z x) (n : ℕ) :
    (n : ℕ∞) * localLength (Ideal.ofList l ⊔ Ideal.span {a}) P hp ≤
      localLength (Ideal.ofList l ⊔ Ideal.span {a^n}) P hp := by
  have h0 := same_length hc hp hx
  rw [Ideal.ofList_append,Ideal.ofList_singleton,
      show seq (l ++ [a]) = strict (seq l) a by simp [seq],strict] at h0
  let J := saturate (seq l) a
  have h1 : localLength (J ⊔ Ideal.span {a^n}) P hp =
      (n : ℕ∞) * localLength (J ⊔ Ideal.span {a}) P hp :=
    Part24.length_cut_pow (reg_sat (seq l) a) n ⟨P,hp⟩
  rw [←h0,←h1]
  exact length_mono hp (sup_le_sup_right (seq_le.trans (le_saturate _ _)) _)

end Rect

end
end Koala7054

end RectSerial7054

section RectBudget7054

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

variable {y : Poly5} {z : Poly4} {x : Fin 4 → BaseField}

def localBill (I P : Ideal Poly5) (y : Poly5) : ℕ :=
  ∑ V ∈ branches I P, cycleWeight I V * cycleWeight (V ⊔ Ideal.span {y}) P

theorem local_budget (hp : P.IsPrime) (hx : P ≤ point z x)
    (hc : complete (point z x) (l++[y])) (hi : Ideal.ofList l = I)
    (pure : ∀ A : Ideal Poly5, A.IsPrime → I ≤ A → A < P → I.IsMinimalPrime A)
    (sect : ∀ V ∈ branches I P, (V ⊔ Ideal.span {y}).IsMinimalPrime P)
    (hw : (w : ℕ∞) ≤ localLength (I ⊔ Ideal.span {y}) P hp) :
    w ≤ localBill I P y := by
  have := hp
  obtain ⟨c,up⟩ := local_upper zeroSpace P I y pure sect
  have hh := hc.powers hp hx (c+1)
  rw [hi] at hh
  have h1 : (c+1)*w ≤ c+(c+1)*localBill I P y := by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_mul]
    exact ((mul_le_mul_of_nonneg_left hw zero_le).trans hh).trans (up (c+1))
  by_contra! e
  have h' := (Nat.mul_le_mul_left (c+1) (show localBill I P y + 1 ≤ w from e)).trans h1
  rw [Nat.mul_add,mul_one] at h'
  omega

def CapAt (I P : Ideal Poly5) (n : ℕ) :=
  ∀ V, V.IsPrime → I ≤ V → V ≤ P → d5 V ≤ n

lemma CapAt.pure (h : CapAt I P (n+1)) (hp : P.IsPrime) (hd : d5 P = n)
    (V : Ideal Poly5) (hv : V.IsPrime) (hi : I ≤ V) (hlt : V < P) : I.IsMinimalPrime V := by
  refine ⟨⟨hv,hi⟩,?_⟩
  intro U hu hu'
  by_contra he
  have hu1 := strict_dim hu.1 hv (lt_of_le_not_ge hu' he)
  have hv1 := strict_dim hv hp hlt
  have := h U hu.1 hu.2 (hu'.trans hlt.le)
  omega

lemma CapAt.cut (h : CapAt (I ⊔ Ideal.span {y}) P n) (hp : P.IsPrime) (hd : d5 P = n)
    (hi : I ≤ P) (hy : y ∈ P) : (I ⊔ Ideal.span {y}).IsMinimalPrime P := by
  refine ⟨⟨hp,sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hy)⟩,?_⟩
  intro U hu hle
  by_contra he
  have ht := strict_dim hu.1 hp (lt_of_le_not_ge hle he)
  have := h U hu.1 hu.2 hle
  omega

theorem CapAt.budget (hp : P.IsPrime) (hx : P ≤ point z x)
    (hc : complete (point z x) (l++[y])) (hi : Ideal.ofList l = I)
    (h : CapAt I P (n+1)) (hd : d5 P = n)
    (hy : y ∈ P) (h' : CapAt (I ⊔ Ideal.span {y}) P n)
    (hw : (w : ℕ∞) ≤ localLength (I ⊔ Ideal.span {y}) P hp) :
    w ≤ localBill I P y := by
  apply local_budget hp hx hc hi (h.pure hp hd) _ hw
  intro V hv
  obtain ⟨hm,hl⟩ := branch_mem.mp hv
  exact CapAt.cut (fun _ hu h1 => h' _ hu ((sup_le_sup_right hm.le _).trans h1)) hp hd hl hy
end Rect

end
end Koala7054

end RectBudget7054

section RectTally7054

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

def tally (I P : Ideal Poly5) (g₀ : Ideal Poly5 → Poly5) : ℕ :=
  ∑ V ∈ branches I P, cycleWeight I V * cycleWeight (V ⊔ Ideal.span {g₀ V}) P

structure Routed (l : List Poly5) (g₀ : Ideal Poly5 → Poly5) (P : Ideal Poly5) : Prop where
  seen : seenAt l P
  below : Ideal.ofList l ≤ P
  prime : P.IsPrime
  route : ∀ V ∈ branches (Ideal.ofList l) P,
    g₀ V ∉ V ∧ (V ⊔ Ideal.span {g₀ V}).IsMinimalPrime P

lemma Routed.boundV (h : Routed l g₀ P) (hv : V ∈ branches (Ideal.ofList l) P)
    (hb : Bound (seq l) n) : Bound V n := by
  obtain ⟨z,x,hc,hx⟩ := h.seen
  have := h.prime
  obtain ⟨hm,hl⟩ := branch_mem.mp hv
  exact Bound.mono (seq_min hc hm (hl.trans hx)).le hb

lemma Routed.bound (h : Routed l g₀ P)
    (hb : Bound (seq l) (n+1)) : Bound P n := by
  have := h.prime
  obtain ⟨V,hv,hl⟩ := Ideal.exists_minimalPrimes_le h.below
  have he := branch_mem.mpr ⟨hv,hl⟩
  obtain ⟨h0,h1⟩ := h.route _ he
  have := hv.isPrime
  have hr : IsLeftRegular (Ideal.Quotient.mk V (g₀ V)) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact Bound.mono h1.le (after_section hr (h.boundV he hb))

theorem Routed.compare (h : Routed l g₀ P) {T : Finset (Ideal Poly5)} {U : System}
    (ht : Tight T U a) (hp : P ∈ T) (h1 : a ∈ P) (h2 : CapAt (Ideal.ofList l ⊔ Ideal.span {a}) P n)
    (h3 : d5 P = n) (hu : ∀ V ∈ branches (Ideal.ofList l) P, V ∈ T ∧ g₀ V ∈ U) :
    localBill (Ideal.ofList l) P a ≤ tally (Ideal.ofList l) P g₀ := by
  refine sum_le_sum fun V hv => Nat.mul_le_mul_left _ ?_
  obtain ⟨he,hv1⟩ := hu V hv
  have := h.prime
  obtain ⟨hm,hl⟩ := branch_mem.mp hv
  have hh : CapAt (V ⊔ Ideal.span {a}) P n :=
    fun _ h4 h5 => h2 _ h4 ((sup_le_sup_right hm.le _).trans h5)
  exact cycles_le (hh.cut h.prime h3 hl h1) (h.route _ hv).2 (ht _ he _ hp h.prime _ hv1)

theorem Routed.single (h : Routed l g₀ P)
    (hv : V ∈ branches (Ideal.ofList l) P) (hw : w ≤ cycleWeight (Ideal.ofList l) V) :
    w ≤ tally (Ideal.ofList l) P g₀ := by
  have hm := (h.route V hv).2
  have h1 : 1 ≤ cycleWeight (V ⊔ Ideal.span {g₀ V}) P := by
    apply ENat.natCast_le_natCast.mp
    rw [cycles hm,Nat.cast_one]
    exact one_le_localLength hm
  exact (hw.trans (Nat.le_mul_of_pos_right _ h1)).trans
    (single_le_sum (f := fun U => cycleWeight (Ideal.ofList l) U *
      cycleWeight (U ⊔ Ideal.span {g₀ U}) P) (fun _ _ => Nat.zero_le _) hv)
end Rect

end
end Koala7054

end RectTally7054

section RectTallySum7054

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

lemma fold_pairs {α β : Type} (T : Finset α) (v : α → Finset β)
    (m : β → ℚ) (c : β → α → ℚ) (u : α → ℚ) :
    ∑ p ∈ T, (∑ t ∈ v p, m t * c t p) * u p =
    ∑ t ∈ T.biUnion v, m t * ∑ p ∈ T.filter (fun p => t ∈ v p), c t p * u p := by
  let H := T.biUnion v
  have hh (p) (hp : p ∈ T) :
      (∑ t ∈ v p, m t * c t p) * u p =
      ∑ t ∈ H, if t ∈ v p then m t * (c t p * u p) else 0 := by
    rw [←sum_filter,show H.filter (fun t => t ∈ v p) = v p from ?_,sum_mul]
    · simp only [mul_assoc]
    ext t
    exact mem_filter.trans ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨p,hp,h⟩,h⟩⟩
  rw [sum_congr rfl hh, sum_comm]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero,H]

lemma tally_expand (T : Finset (Ideal Poly5)) (I : Ideal Poly5)
    (g₀ : Ideal Poly5 → Poly5) (u : Ideal Poly5 → ℚ) :
    ∑ P ∈ T, (tally I P g₀ : ℚ) * u P =
    ∑ V ∈ T.biUnion (branches I), (cycleWeight I V : ℚ) *
      ∑ P ∈ T.filter (fun P => V ∈ branches I P), (cycleWeight (V ⊔ Ideal.span {g₀ V}) P : ℚ) * u P := by
  simp only [tally,Nat.cast_sum,Nat.cast_mul]
  exact fold_pairs T (branches I) (fun V => cycleWeight I V)
    (fun V P => cycleWeight (V ⊔ Ideal.span {g₀ V}) P) u

lemma Routed.sum (hi : i ∉ S)
    (h : Bound (seq l) (insert i S).card ∧ mass D.shape (seq l) (insert i S) ≤ k)
    (hf : ∀ V, Fits D.shape i (g₀ V))
    (T : Finset (Ideal Poly5)) (ht : ∀ P ∈ T, Routed l g₀ P) :
    (∑ P ∈ T, (tally (Ideal.ofList l) P g₀ : ℚ) * mass D.shape P S) ≤ k := by
  let I := Ideal.ofList l
  let U := T.biUnion (branches I)
  have h1 : Bound (seq l) (S.card+1) := by simpa only [card_insert_of_notMem hi] using h.1
  rw [tally_expand T (Ideal.ofList l) g₀ (fun P => mass D.shape P S)]
  have hv (V) (hh : V ∈ U) : I.IsMinimalPrime V ∧ seenAt l V ∧
      Bound V (S.card+1) ∧ g₀ V ∉ V := by
    obtain ⟨P,hp,hm⟩ := mem_biUnion.mp hh
    have hr := ht P hp
    have := hr.prime
    obtain ⟨hw,hp'⟩ := branch_mem.mp hm
    obtain ⟨z,x,hc,hx⟩ := hr.seen
    exact ⟨hw,⟨z,x,hc,hp'.trans hx⟩,hr.boundV hm h1,(hr.route _ hm).1⟩
  refine le_trans ?_ (charge_seq (D:=D) (l:=l) h U (cycleWeight I) ?_)
  · refine sum_le_sum fun V hh => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨hm,_,hb,ho⟩ := hv _ hh
    refine divisor D.shape V S i hm.isPrime hi hb _ (hf V) ho _
      id (cycleWeight (V ⊔ Ideal.span {g₀ V})) (Set.injOn_id _) ?_
    intro P hp
    obtain ⟨hP,hv'⟩ := mem_filter.mp hp
    have hmin := ((ht P hP).route _ hv').2
    exact ⟨hmin,(cycles hmin).le⟩
  · intro V hh
    obtain ⟨hm,hs,_⟩ := hv _ hh
    exact ⟨hs,hm,(cycles hm).le⟩
end Rect

end
end Koala7054

end RectTallySum7054
