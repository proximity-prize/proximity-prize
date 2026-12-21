import ProximityPrize.SubmissionLower.LiftShare7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftRoute7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

variable {h : Class4} {m : ℕ} {e e' : Entry}

open Koala7000.Bezout3Cap (dimLE4_of_le dimLE4_after_section)
private lemma prime_eq_of_dim {S R : Ideal Poly4} {d : ℕ} (hS : S.IsPrime)
    (hSd : DimLE4 S (d+1)) (hRd : ¬ DimLE4 R d) (hle : S ≤ R) : S = R := by
  haveI := hS
  apply le_antisymm hle
  intro f hf
  by_contra hn
  have hr : IsLeftRegular (Ideal.Quotient.mk S f) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hn)
  exact hRd (dimLE4_of_le (sup_le hle ((Ideal.span_singleton_le_iff_mem R).mpr hf))
    (dimLE4_after_section hr hSd))

private lemma pair_min_of_dim {p q : Poly4} (hp : Irreducible p) (hnd : ¬p ∣ q)
    {S : Ideal Poly4} (hS : S.IsPrime) (hnd1 : ¬ DimLE4 S 1)
    (hps : p ∈ S) (hqs : q ∈ S) : (Ideal.span {p,q}).IsMinimalPrime S := by
  haveI := hS
  have hle : Ideal.span {p,q} ≤ S := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hps,hqs⟩
  obtain ⟨R,hR,hRS⟩ := Ideal.exists_minimalPrimes_le hle
  exact prime_eq_of_dim hR.isPrime (minimalPrime_pair_dim2 hp hnd hR).1 hnd1 hRS ▸ hR


variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt 178953 M Γ}
  {Δ : Finset K} {g : Poly4}

def Hits (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt 178953 M Γ)
    (Δ : Finset K) (g : Poly4) : Prop := ∀ γ ∈ Δ, g ∈ pointKer4 (jetPoint M F γ)

def Finishes (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt 178953 M Γ)
    (Δ : Finset K) (p q : Poly4) (e : Entry) : Prop :=
  ∀ S, (Ideal.span {p,q}).IsMinimalPrime S → Active p S →
    ∃ g : Poly4, HasCap4 g e.test ∧ Hits M F Δ g ∧ g ∉ S

lemma Finishes.avoid (f : Finishes M F Δ p q e) (hu : Under p q T)
    (ha : ∀ S ∈ T, Active p S) : ∃ g : Poly4, HasCap4 g e.test ∧ Hits M F Δ g ∧ ∀ S ∈ T, g ∉ S := by
  let V : Ideal Poly4 := ⨅ γ ∈ Δ, pointKer4 (jetPoint M F γ)
  have hv (g : Poly4) : g ∈ V ↔ Hits M F Δ g := by
    simp only [V,Submodule.mem_iInf,Hits]
  obtain ⟨g,hg,hgv,hn⟩ := combine (y:=e.test) (V:=V) T (by
    intro S hs
    obtain ⟨w,hw,hwv,hwn⟩ := f S (hu S hs) (ha S hs)
    exact ⟨w,hw,(hv _).mpr hwv,hwn⟩)
  exact ⟨g,hg,(hv _).mp hgv,hn⟩

open Koala7014.CascadePair (ceilDivInt)
variable {k : ℕ} {f₀ : Poly4}

/-- Every surface surviving all available cuts carries multiplicity for the original pair. -/
def Detect (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt 178953 M Γ)
    (Δ : Finset K) (p q : Poly4) (e : Entry) (f₀ : Poly4) (k : ℕ) : Prop :=
  ∀ S, (Ideal.span {p,q}).IsMinimalPrime S → Active p S → ¬Contact p f₀ k S →
    ∃ g : Poly4, HasCap4 g e.test ∧ Hits M F Δ g ∧ g ∉ S

lemma Detect.avoid (f : Detect M F Δ p q e f₀ k) (hu : Under p q T)
    (ha : ∀ S ∈ T, Active p S) :
    ∃ g : Poly4, HasCap4 g e.test ∧ Hits M F Δ g ∧ ∀ S ∈ remain T g, Contact p f₀ k S := by
  let V : Ideal Poly4 := ⨅ γ ∈ Δ, pointKer4 (jetPoint M F γ)
  have hv (g : Poly4) : g ∈ V ↔ Hits M F Δ g := by
    simp only [V,Submodule.mem_iInf,Hits]
  let R := T.filter fun S => ¬Contact p f₀ k S
  obtain ⟨g,hg,hgv,hn⟩ := combine (y:=e.test) (V:=V) R (by
    intro S hs
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp hs
    obtain ⟨w,hw,hwv,hwn⟩ := f S (hu S ht) (ha S ht) hc
    exact ⟨w,hw,(hv _).mpr hwv,hwn⟩)
  refine ⟨g,hg,(hv _).mp hgv,?_⟩
  intro S hs
  obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hs
  exact Classical.byContradiction fun h => hn S (Finset.mem_filter.mpr ⟨ht,h⟩) hm

/-- Each successive cut is needed only on surfaces contained in its predecessor. -/
inductive Route (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt 178953 M Γ)
    (A : Finset K) (p q : Poly4) (x y h : Class4) : Entry → ℤ → Prop
  | final {e : Entry} (r : Ready x y h e) (f : Finishes M F A p q e) : Route M F A p q x y h e 0
  | next {e e' : Entry} {f₀ : Poly4} {k : ℕ} {z : ℤ} (r : Ready x y h e) (b : PairBound p f₀ x e.test)
      (hk : 0 < k) (det : Detect M F A p q e f₀ k) (hu : Up e.stamp e'.stamp)
      (later : Route M F A p q x y h e' z) :
      Route M F A p q x y h e (ceilDivInt (jumpFee x e.test e.stamp e'.stamp) k + z)

variable {A₀ : Finset K} {z : ℤ}

lemma Route.ready (f : Route M F A₀ p q x y h e z) : Ready x y h e := by
  cases f with
  | final r _ => exact r
  | next r _ _ _ _ _ => exact r

lemma Route.bill (f : Route M F A₀ p q x y h e z) (a : Case M F Δ p q x y T e)
    (hs : Δ ⊆ A₀) :
    10 * (Δ.card : ℚ) ≤ (∑ S ∈ T, due e h S) + (z : ℚ) := by
  induction f generalizing T Δ with
  | final r w =>
    obtain ⟨g,hc,hv,hn⟩ := w.avoid a.under a.active
    simpa using a.last r hc (fun γ hγ => hv γ (hs hγ)) hn
  | @next e e' f₀ k z r b hk det hu later ih =>
    obtain ⟨g,hg,hv,hmul⟩ := det.avoid a.under a.active
    have hnext := a.next r hu hg
    have hsub : pts M F Δ (remain T g) ⊆ A₀ := (Finset.filter_subset _ _).trans hs
    have hc := a.split r hg (fun γ hγ => hv γ (hs hγ))
    have hrec := ih hnext hsub
    have hrem : Under p f₀ (remain T g) := by
      intro S hS
      have hs := (Finset.mem_filter.mp hS).1
      have hm := a.under S hs
      exact pair_min_of_dim b.irr b.nd hm.isPrime
        (minimalPrime_pair_dim2 a.pair.irr a.pair.nd hm).2 (hm.le (Ideal.subset_span (by simp))) (hmul S hS).1
    have hdelta := r.shareDelta hu b hrem hmul hk
    have hsum : (∑ S ∈ remain T g, due e h S) + (∑ S ∈ leave T g, due e h S) =
        (∑ S ∈ T, due e h S) := Finset.sum_filter_add_sum_filter_not T (fun S => g ∈ S) _
    rw [Int.cast_add]
    linarith only [hc,hrec,hdelta,hsum]

end
end Koala7049.Lift
