import ProximityPrize.SubmissionLower.LiftLedger7049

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

local instance ringLiftCases7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

variable {h : Class4} {m : ℕ} {e e' : Entry}

variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt 178953 M Γ}
  {Δ : Finset K} {g : Poly4}

def pts (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt 178953 M Γ)
    (Δ : Finset K) (T : Finset (Ideal Poly4)) : Finset K :=
  Δ.filter fun γ => inSet T (jetPoint M F γ)

structure Case (M : P1.ModelAt 35309 u del) {Γ : Finset K} (F : P1.FamilyAt 178953 M Γ)
    (Δ : Finset K) (p q : Poly4) (x y : Class4) (T : Finset (Ideal Poly4)) (e : Entry) : Prop where
  lo : 391 ≤ M.overhead
  hi : M.overhead ≤ 4164
  sub : Δ ⊆ Γ
  pair : PairBound p q x y
  under : Under p q T
  on : ∀ γ ∈ Δ, inSet T (jetPoint M F γ)
  arc : ∀ γ ∈ Δ, Archive p q T e (jetPoint M F γ)
  active : ∀ S ∈ T, Active p S

lemma Case.next (a : Case M F Δ p q x y T e) (r : Ready x y h e) (hu : Up e.stamp e'.stamp)
    (hc : HasCap4 g e.test) :
    Case M F (pts M F Δ (remain T g)) p q x y (remain T g) e' := by
  exact ⟨a.lo,a.hi,(Finset.filter_subset _ _).trans a.sub,a.pair,
    fun S hS => a.under S (Finset.mem_filter.mp hS).1,
    fun γ hγ => (Finset.mem_filter.mp hγ).2,
    fun γ hγ => (a.arc γ (Finset.mem_filter.mp hγ).1).advance r hu hc,
    fun S hS => a.active S (Finset.mem_filter.mp hS).1⟩

lemma Case.piece (a : Case M F Δ p q x y T e) (r : Ready x y h e)
    (hc : HasCap4 g e.test) (hv : ∀ γ ∈ Δ, g ∈ pointKer4 (jetPoint M F γ))
    (hS : S ∈ leave T g) {G : Finset K} (hG : G ⊆ Δ)
    (hon : ∀ γ ∈ G, S ≤ pointKer4 (jetPoint M F γ))
    (hno : ∀ γ ∈ G, ¬ inSet (remain T g) (jetPoint M F γ)) :
    10 * (G.card : ℚ) ≤ due e h S := by
  have hm := a.under S (Finset.mem_filter.mp hS).1
  have hd := minimalPrime_pair_dim2 a.pair.irr a.pair.nd hm
  have hU : md S e.test UClass4 < (p7000 : ℚ) :=
    (a.pair.one hm (A:=e.test) (B:=UClass4) r.fits.lz chamber4_U).trans_lt
      (by exact_mod_cast r.bound)
  refine le_trans (cut_count M F a.lo a.hi a.pair.irr a.pair.nd hm (Finset.mem_filter.mp hS).2
    a.pair.hp a.pair.hq hc r.fits hU (hG.trans a.sub) hon (fun γ hγ => hv γ (hG hγ)) ?_)
    (r.under hd.1)
  intro γ hγ R hr hle
  rcases a.arc γ (hG hγ) R hr hle with hR|⟨f,hc',hm',hn⟩
  · exact ⟨g,hasCap4_mono (c1:=e.test) ⟨leCap4_refl _,r.safe⟩ hc,
      Ideal.mem_sup_right (Ideal.subset_span rfl),
      fun hg => hno γ hγ ⟨R,Finset.mem_filter.mpr ⟨hR,hg⟩,hle⟩⟩
  · exact ⟨f,hc',Ideal.mem_sup_left (hm' S (Finset.mem_filter.mp hS).1),hn⟩



lemma Case.split (a : Case M F Δ p q x y T e) (r : Ready x y h e)
    (hc : HasCap4 g e.test) (hv : ∀ γ ∈ Δ, g ∈ pointKer4 (jetPoint M F γ)) :
    10 * (Δ.card : ℚ) ≤ (∑ S ∈ leave T g, due e h S) +
      10 * ((pts M F Δ (remain T g)).card : ℚ) := by
  let W := pts M F Δ (remain T g)
  let G (S : Ideal Poly4) := (Δ \ W).filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  have hcov : Δ \ W ⊆ (leave T g).biUnion G := by
    intro γ hγ
    obtain ⟨hd,hw⟩ := Finset.mem_sdiff.mp hγ
    obtain ⟨S,hS,hon⟩ := a.on γ hd
    have hn : g ∉ S := fun hg => hw <| Finset.mem_filter.mpr
      ⟨hd,S,Finset.mem_filter.mpr ⟨hS,hg⟩,hon⟩
    exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,hn⟩,Finset.mem_filter.mpr ⟨hγ,hon⟩⟩
  have h1 : ((Δ \ W).card : ℚ) ≤ ∑ S ∈ leave T g, ((G S).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : 10 * ((Δ \ W).card : ℚ) ≤ ∑ S ∈ leave T g, due e h S := by
    apply le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℚ) ≤ 10))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => a.piece r hc hv hS ?_ ?_ ?_
    · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    · exact fun γ hγ => (Finset.mem_filter.mp hγ).2
    · intro γ hγ ht
      obtain ⟨hd,hw⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1
      exact hw (Finset.mem_filter.mpr ⟨hd,ht⟩)
  have hw : W ⊆ Δ := Finset.filter_subset _ _
  have h3 : ((Δ \ W).card : ℚ) + W.card = Δ.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hw
  change _ ≤ _ + 10 * (W.card : ℚ)
  linarith only [h2,h3]

lemma Case.last (a : Case M F Δ p q x y T e) (r : Ready x y h e)
    (hc : HasCap4 g e.test) (hv : ∀ γ ∈ Δ, g ∈ pointKer4 (jetPoint M F γ))
    (hn : ∀ S ∈ T, g ∉ S) : 10 * (Δ.card : ℚ) ≤ ∑ S ∈ T, due e h S := by
  have h := a.split r hc hv
  have hr : remain T g = ∅ := Finset.filter_eq_empty_iff.mpr hn
  have hl : leave T g = T := Finset.filter_true_of_mem hn
  simpa [hr,hl,pts,inSet] using h


end
end Koala7049.Lift
