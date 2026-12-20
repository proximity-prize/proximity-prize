import ProximityPrize.SubmissionLower.Spin7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

/-- Linear prices in total degree, slope degree and second seed degree,
all measured in tenths. The first seed degree is charged separately. -/
structure Tariff where
  D : ℕ
  R : ℕ
  V : ℕ
deriving Repr

def bill (c : Tariff) (x : Box) : ℤ :=
  (c.D : ℤ)*x.d + (c.R : ℤ)*x.r + (c.V : ℤ)*x.a + 10*x.b

def goodPrice (c : Tariff) : Prop :=
  500000000000000 ≤ c.D ∧ 10000000000000000 ≤ c.R ∧ 10000000000000 ≤ c.V

instance (c : Tariff) : Decidable (goodPrice c) := by unfold goodPrice;infer_instance

lemma bill_mono (c : Tariff) {x y : Box} (h : x ≤ y) : bill c x ≤ bill c y := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  unfold bill
  gcongr

lemma bill_min {c : Tariff} (h : goodPrice c) (x : Box) :
    500000000000000*(x.d : ℤ) + 10000000000000000*(x.r : ℤ) +
      10000000000000*(x.a : ℤ) + 10*x.b ≤ bill c x := by
  obtain ⟨h0,h1,h2⟩ := h
  unfold bill
  push_cast
  gcongr <;> exact_mod_cast (by assumption)

lemma seed_fee {c : Tariff} (h : goodPrice c) (x : Box) :
    10 * zht (rev x) ≤ bill c x := by
  apply le_trans _ (bill_min h x)
  simp only [zht,rev]
  omega

lemma slope_fee {c : Tariff} (h : goodPrice c) {x : Box} (hd : 1 ≤ x.d) (hr : x.r = 0)
    (hb : x.b ≤ 398) :
    flatFee (rev x) ⟨15,1,398,398⟩ 30 0 ≤ bill c x := by
  apply le_trans _ (bill_min h x)
  simp only [flatFee,mix,zht,rev,hr,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,zero_mul]
  omega

lemma shifted_fee {c : Tariff} (h : goodPrice c) {x : Box} (hd : x.d ≤ 15)
    (hr : 1 ≤ x.r) (hr' : x.r ≤ 2) (ha : x.a = 0) (hb : x.b ≤ 398) :
    flatFee (rev x) ⟨15,2,0,398⟩ 30 3 ≤ bill c x := by
  apply le_trans _ (bill_min h x)
  simp only [flatFee,mix,zht,rev,ha,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,zero_mul]
  omega

lemma add_bill (c : Tariff) (x y : Box) : bill c (x+y) = bill c x + bill c y := by
  simp only [bill,Box.add_eq,Nat.cast_add];ring

lemma bill_factors {Γ : Finset K} (V : K → Fin 4 → BaseField)
    (R : K → Prop) (c : Tariff)
    {P : Poly4} (hn : P ≠ 0)
    (hp : ∀ f : Poly4, Irreducible f → f ∣ P →
      ∀ S ⊆ Γ, (∀ γ ∈ S, eval (V γ) f = 0) → (∀ γ ∈ S, R γ) →
      10 * (S.card : ℤ) ≤ bill c (box f))
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (V γ) P = 0) (hr : ∀ γ ∈ Δ, R γ) :
    10 * (Δ.card : ℤ) ≤ bill c (box P) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime generalizing Δ with
  | h₁ => exact absurd rfl hn
  | h₂ u hu =>
    have h0 : Δ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ =>
      (hu.map (eval (V γ))).ne_zero (hv γ hγ)
    simp only [h0,card_empty,Nat.cast_zero,mul_zero,bill];positivity
  | h₃ a q ha0 hq ih =>
    let S := Δ.filter fun γ => eval (V γ) q = 0
    let T := Δ.filter fun γ => ¬ eval (V γ) q = 0
    have hS : S ⊆ Δ := filter_subset _ _
    have hT : T ⊆ Δ := filter_subset _ _
    have hpq := hp q hq.irreducible (dvd_mul_right _ _) S (Subset.trans hS hs)
      (fun _ h => (mem_filter.mp h).2) (fun γ h => hr γ (hS h))
    have hpa := ih ha0 (fun f hf hd => hp f hf (dvd_mul_of_dvd_right hd _))
      (Subset.trans hT hs) (by
        intro γ hγ
        have ht := hv γ (hT hγ)
        rw [map_mul] at ht
        exact (mul_eq_zero.mp ht).resolve_left (mem_filter.mp hγ).2)
      (fun γ h => hr γ (hT h))
    have hc : S.card + T.card = Δ.card := card_filter_add_card_filter_not _
    rw [box_mul hq.ne_zero ha0,add_bill]
    omega

theorem boundary {u del} (M : P1.ModelAt 35095 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179060 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3934)
    {c : Tariff} (hc : goodPrice c) {f : Poly4} (hf : Irreducible f)
    (hsize : box f ≤ ⟨15,2,398,398⟩)
    (he : (box f).r = 0 ∨ (box f).a = 0)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (spin (jetPoint M F γ)) f = 0) :
    10 * (Δ.card : ℤ) ≤ bill c (box f) := by
  obtain ⟨hd,hr,ha,hb⟩ := hsize
  change (box f).d ≤ 15 at hd
  change (box f).r ≤ 2 at hr
  change (box f).a ≤ 398 at ha
  change (box f).b ≤ 398 at hb
  let g := reflectSeed f
  have hi : Irreducible g := reflect_irr hf
  have hg : box g = rev (box f) := box_reflect f
  have hg' : box g ≤ rev (box f) := hg.le
  have huv (γ) (hγ : γ ∈ Δ) : eval (labelJet M F γ) g = 0 :=
    (reflect_eval M F γ f).trans (hv _ hγ)
  have hsep : (rev (box f)).a < p7000 := hb.trans_lt (by decide)
  have hrd : (rev (box f)).r ≤ (rev (box f)).d := Box.rd f
  by_cases hz : (box f).d = 0
  · have h0 := count_no_spatial M F hi.ne_zero (by rw [hg];exact hz)
      (by rw [hg];exact hsep) huv
    rw [hg] at h0
    exact (mul_le_mul_of_nonneg_left h0 (by decide : (0:ℤ) ≤ 10)).trans (seed_fee hc _)
  by_cases hr0 : (box f).r = 0
  · have hrg : (box g).r = 0 := by rw [hg];exact hr0
    have hnd := no_diff_div hi hrg (by rw [hg];exact Nat.one_le_iff_ne_zero.mpr hz)
      (by rw [hg];exact hd.trans_lt (by decide : 15 < p7000))
    have hy : box (differential g) ≤ ⟨15,1,398,398⟩ := (differential_cap hrg).trans
      ⟨hg'.1.trans hd,le_rfl,hg'.2.2.1.trans hb,hg'.2.2.2.trans ha⟩
    refine le_trans ?_ (slope_fee hc (Nat.one_le_iff_ne_zero.mpr hz) hr0 hb)
    refine pairEstimate M F hlo hhi hi hnd hg' hy hrd (by decide) (by decide)
      (by decide) (by decide) ?_ ?_ hsep ?_ hs huv
      (fun γ hγ => differential_vanish M F γ hrg (huv γ hγ))
    all_goals simp only [rev,p7000]; omega
  have ha0 := he.resolve_left hr0
  by_cases hb0 : (box f).b = 0
  · have h1 := staticEstimate M F hlo hhi hi.ne_zero (hg'.1.trans (hd.trans (by decide : 15 ≤ 118)))
      (by rw [hg];exact hb0) (by rw [hg];exact ha0) hs huv
    rw [hg] at h1
    apply le_trans _ (bill_min hc _)
    simp only [rev] at h1
    omega
  have hnd : ¬ g ∣ shifted f := by
    intro h
    have h1 := ((box_dvd (shifted_ne hf.ne_zero) h).trans (shifted_box f)).2.2.1
    rw [hg] at h1
    exact hb0 (Nat.eq_zero_of_le_zero (h1.trans ha0.le))
  have hy : box (shifted f) ≤ ⟨15,2,0,398⟩ := (shifted_box _).trans ⟨hd,hr,ha0.le,hb⟩
  refine le_trans ?_ (shifted_fee hc hd (Nat.one_le_iff_ne_zero.mpr hr0) hr ha0 hb)
  refine pairEstimate M F hlo hhi hi hnd hg' hy hrd (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ hsep ?_ hs huv
    (fun γ hγ => shifted_vanish M F (hs hγ) ha0 (hv γ hγ))
  all_goals simp only [rev,p7000]; omega

end
end Koala7039.Projection
