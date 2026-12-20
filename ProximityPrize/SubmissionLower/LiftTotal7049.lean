import ProximityPrize.SubmissionLower.LiftRoute7049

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

local instance ringLiftTotal7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

variable {h : Class4} {m : ℕ} {e e' : Entry}

variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt 178963 M Γ}
  {Δ A₀ : Finset K} {z : ℤ}

def entryFee (x y h : Class4) (e : Entry) : ℤ :=
  I4 x y e.c (money e.l) + (p7000 : ℤ) * I4 x y UClass4 h

lemma Ready.all (r : Ready x y h e) (b : PairBound p q x y) (hu : Under p q T) :
    ∑ S ∈ T, due e h S ≤ (entryFee x y h e : ℚ) := by
  unfold due entryFee
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  exact add_le_add (b.sum hu r.fits.lz (money_ch r.fits.ch))
    (mul_le_mul_of_nonneg_left (b.sum hu chamber4_U r.ch) (Nat.cast_nonneg _))

lemma due_nonneg (hd : DimLE4 S 2) : 0 ≤ due e h S :=
  add_nonneg (nn hd _ _) (mul_nonneg (Nat.cast_nonneg _) (nn hd _ _))

theorem Route.total (r : Route M F A₀ p q x y h e z) (b : PairBound p q x y)
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4143)
    (hD : I4 x y J0Class4 UClass4 ≤ (D : ℤ)) (hD' : D ≤ 140)
    (hc : Carries e.c (money e.l) D) (hs : Δ ⊆ A₀) (hs' : A₀ ⊆ Γ)
    (hp : Hits M F Δ p) (hq : Hits M F Δ q)
    (ha : ∀ γ ∈ Δ, ∀ S, (Ideal.span {p,q}).IsMinimalPrime S →
      S ≤ pointKer4 (jetPoint M F γ) → FreeYZ S → Active p S) :
    10 * (Δ.card : ℤ) ≤ entryFee x y h e + z := by
  let T := (Ideal.span {p,q}).minimalPrimesFinset
  let R := T.filter (Active p)
  let U := T.filter (fun S => ¬ Active p S)
  let B := Δ.filter fun γ => ¬ inSet U (jetPoint M F γ)
  let G (S : Ideal Poly4) := Δ.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  have hu : Under p q T := fun _ hmem => Ideal.mem_minimalPrimesFinset.mp hmem
  have hB : B ⊆ Δ := Finset.filter_subset _ _
  have hR (γ) (hγ : γ ∈ B) (S) (hm : (Ideal.span {p,q}).IsMinimalPrime S)
      (hon : S ≤ pointKer4 (jetPoint M F γ)) : S ∈ R := by
    have hS : S ∈ T := Ideal.mem_minimalPrimesFinset.mpr hm
    refine Finset.mem_filter.mpr ⟨hS,?_⟩
    by_contra hn
    exact (Finset.mem_filter.mp hγ).2 ⟨S,Finset.mem_filter.mpr ⟨hS,hn⟩,hon⟩
  have hr : Case M F B p q x y R e := by
    refine ⟨hlo,hhi,(hB.trans hs).trans hs',b,fun S hS => hu S (Finset.mem_filter.mp hS).1,
      ?_,fun γ hγ S hm hon => Or.inl (hR γ hγ S hm hon),fun S hS => (Finset.mem_filter.mp hS).2⟩
    intro γ hγ
    have hle : Ideal.span {p,q} ≤ pointKer4 (jetPoint M F γ) := by
      rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨hp γ (hB hγ),hq γ (hB hγ)⟩
    have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S,hm,hon⟩ := Ideal.exists_minimalPrimes_le hle
    exact ⟨S,hR γ hγ S hm hon,hon⟩
  have hper (S) (hS : S ∈ U) : 10 * ((G S).card : ℚ) ≤ due e h S := by
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hS
    have hm := hu S ht
    have hd := minimalPrime_pair_dim2 b.irr b.nd hm
    by_cases hg : (G S).Nonempty
    · obtain ⟨γ,hγ⟩ := hg
      obtain ⟨hγ',hon⟩ := Finset.mem_filter.mp hγ
      have hn' : ¬FreeYZ S := fun hfree => hn (ha γ hγ' S hm hon hfree)
      have hd' : md S J0Class4 UClass4 ≤ D :=
        (b.one hm chamber4_J0 chamber4_U).trans (by exact_mod_cast hD)
      have hG : G S ⊆ Γ := ((Finset.filter_subset _ _).trans hs).trans hs'
      refine (fixed_bound M F hlo hhi hm.isPrime hd hn' hd' hD' hG
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)).trans ?_
      exact (hc.covers hd.1 r.ready.fits.lz (money_ch r.ready.fits.ch)).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (nn hd.1 _ _)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hg,Finset.card_empty,Nat.cast_zero,mul_zero]
      exact due_nonneg hd.1
  have hcov : Δ ⊆ B ∪ U.biUnion G := by
    intro γ hγ
    by_cases hi : inSet U (jetPoint M F γ)
    · obtain ⟨S,hS,hon⟩ := hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,hS,Finset.mem_filter.mpr ⟨hγ,hon⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hi⟩)
  have hcount : (Δ.card : ℚ) ≤ B.card + ∑ S ∈ U, ((G S).card : ℚ) := by
    exact_mod_cast ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le) _)
  have hpart : (∑ S ∈ R, due e h S) + (∑ S ∈ U, due e h S) =
      (∑ S ∈ T, due e h S) := Finset.sum_filter_add_sum_filter_not T (Active p) _
  have hcost := Finset.sum_le_sum hper
  rw [←Finset.mul_sum] at hcost
  have hbill := r.bill hr (hB.trans hs)
  have hfull := r.ready.all b hu
  have hres : 10 * (Δ.card : ℚ) ≤ (entryFee x y h e : ℚ) + z := by
    linarith only [hcount,hcost,hpart,hbill,hfull]
  exact_mod_cast hres


end
end Koala7049.Lift
