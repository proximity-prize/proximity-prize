import ProximityPrize.SubmissionLower.WidePlane7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

open Koala7000.Cascade26A (exactClass4 chamber4_exactClass4 hasCap4_exactClass4
  leClass4_exactClass4_of_hasCap4 exactClass4_mul exactClass4_le_of_dvd)

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4)

def flatFee (x y : Box) (s u : ℕ) : ℤ :=
  10 * (zht x * (y.d + 1 : ℤ) + zht y * (x.d : ℤ) + mix x y.d y.r) +
  93 * (zht x * mix y s u + zht y * mix x s u)

lemma flatFee_eq (x y : Box) (s u : ℕ) :
    wideCharge x.cls y.cls (planeCap s u) + 10*x.cls.2 = flatFee x y s u := by
  simp only [wideCharge,Box.cls,I4,M4,M4Z,cap4Z,J0Class4,UClass4,planeCap,
    flatFee,zht,mix,p7000,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
  ring

lemma flatFee_mono_left {x x1 y : Box} {s u : ℕ} (h : x ≤ x1) (hy : y.r ≤ y.d) (hs : u ≤ s) :
    flatFee x y s u ≤ flatFee x1 y s u := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hz : zht x ≤ zht x1 := by unfold zht;omega
  have hv : 0 ≤ zht y := by unfold zht;positivity
  have hw : 0 ≤ mix y s u := by unfold mix; have : 0 ≤ (s : ℤ) - u := (by omega); positivity
  have hm (a b : ℕ) (hab : b ≤ a) : mix x a b ≤ mix x1 a b := by
    unfold mix
    gcongr
    all_goals omega
  unfold flatFee
  have h5 := hm y.d y.r hy
  have h6 := hm s u hs
  gcongr <;> assumption

lemma flatFee_mono_right {x y y1 : Box} {s u : ℕ} (h : y ≤ y1) (hx : x.r ≤ x.d) (hs : u ≤ s) :
    flatFee x y s u ≤ flatFee x y1 s u := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hz : zht y ≤ zht y1 := by unfold zht;omega
  have hv : 0 ≤ zht x := by unfold zht;positivity
  have hw : 0 ≤ mix x s u := by unfold mix; have : 0 ≤ (s : ℤ) - u := (by omega); positivity
  have hm : mix y s u ≤ mix y1 s u := by unfold mix;gcongr <;> omega
  have hn : mix x y.d y.r ≤ mix x y1.d y1.r := by
    unfold mix
    nlinarith only [mul_nonneg (show 0 ≤ (x.d : ℤ) - x.r by omega) (show 0 ≤ (y1.r : ℤ) - y.r by omega),
      mul_nonneg (show 0 ≤ (x.r : ℤ) by omega) (show 0 ≤ (y1.d : ℤ) - y.d by omega)]
  unfold flatFee
  gcongr <;> assumption

theorem pairEstimate {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179002 M Γ) (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 4040)
    {f g : Poly4} (hf : Irreducible f) (hnd : ¬ f ∣ g)
    {x y : Box} (hx : box f ≤ x) (hy : box g ≤ y) (hxrd : x.r ≤ x.d)
    {s t : ℕ} (ht : t ≤ s) (hs : s ≤ 468) (ht' : t ≤ 80) (hpos : 1 ≤ s)
    (h1 : x.d + y.d ≤ s+2) (h2 : x.r + y.r ≤ t+1)
    (hp : x.a < p7000) (hsep : y.d * x.a + x.d * y.a < p7000)
    {Δ : Finset K} (hsub : Δ ⊆ Γ)
    (hvf : ∀ γ ∈ Δ, eval (labelJet M F γ) f = 0)
    (hvg : ∀ γ ∈ Δ, eval (labelJet M F γ) g = 0) :
    10 * (Δ.card : ℤ) ≤ flatFee x y s t := by
  have ha : f.degreeOf 3 < p7000 := hx.2.2.1.trans_lt hp
  have hc (P : Poly4) (hP : P ∣ post f) (hP' : P ∣ post g) :=
    post_common hf hnd ha (fun i => (box_deg f i).trans hx.1)
      (fun i => (box_deg g i).trans hy.1)
      ((Nat.add_le_add (Nat.mul_le_mul_left _ hx.2.2.1)
        (Nat.mul_le_mul_left _ hy.2.2.1)).trans_lt hsep) hP hP'
  have hm : I4 (box f).cls (box g).cls J0Class4 UClass4 < (p7000 : ℤ) := by
    rw [mix_eq]
    have h1d := hx.1
    have h1r := hx.2.1
    have h2d := hy.1
    have h2r := hy.2.1
    have h3 := Box.rd g
    change _ < (2130706433 : ℤ)
    unfold mix
    have h4 : ((box f).d : ℤ) * (box g).r ≤ 482 * 86 := by gcongr <;> omega
    have h5 : ((box f).r : ℤ) * ((box g).d - (box g).r : ℤ) ≤ 86 * 482 := by gcongr <;> omega
    omega
  refine le_trans ?_ ((flatFee_mono_left hx (Box.rd g) ht).trans (flatFee_mono_right hy hxrd ht))
  rw [← flatFee_eq]
  have hfd := hx.1
  have hfr := hx.2.1
  have hgd := hy.1
  have hgr := hy.2.1
  have hd : (box f).d + (box g).d ≤ s+2 := by omega
  have hr : (box f).r + (box g).r ≤ t+1 := by omega
  refine flatEstimate M F hlo hhi (post_ne hf.ne_zero ha) hc (plane_ch (Box.rd g))
    (post_cap le_rfl) (post_cap le_rfl) ht hs ht' hpos hd hr rfl hr hm hsub ?_ ?_
  · intro γ hγ;rw [post_eval]; exact hvf _ hγ
  · intro γ hγ;rw [post_eval]; exact hvg _ hγ
open Koala7000.StaticDiff (staticJetPoint eval_staticJetPoint_eq_jetPoint isZFree_of_hasCap4
  static_lower_count cpConst b7000 T7000 n7000)

lemma staticEstimate {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179002 M Γ) (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 4040)
    {f : Poly4} (hn : f ≠ 0) (hd : (box f).d ≤ 118) (ha : (box f).a = 0) (hb : (box f).b = 0)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) f = 0) :
    (Δ.card : ℤ) ≤ 2130706433 * ((box f).d : ℤ) := by
  let d := (box f).d
  have hd' : d < p7000 := hd.trans_lt (by decide)
  have hp := post_cap (f := f) le_rfl
  have hcap : HasCap4 (post f) ((d,d,0,d),0) := by
    have hr := Box.rd f
    intro m hm
    obtain ⟨h1,h2,h3,h4,h5⟩ := hp m hm
    exact ⟨h1.trans (by simp [Box.cls,ha,hb]),h2,h3.trans hr,h4.trans hr,h5⟩
  have hc := static_lower_count M F (by omega) (by omega) hd' (post_ne hn (ha.trans_lt (by decide))) hcap hs (by
    intro γ hγ
    rw [eval_staticJetPoint_eq_jetPoint M F γ (isZFree_of_hasCap4 hcap),post,along_eval]
    exact hv γ hγ)
  have hN : Δ.card ≤ cpConst (b7000 + M.overhead.toNat) * d^2 := by exact_mod_cast hc
  have hx := cp_bound (b7000 + M.overhead.toNat) (by unfold b7000;omega)
  have hf : Δ.card ≤ 2130706433 * d := by
    rw [sq,← mul_assoc] at hN
    exact hN.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul hx hd).trans (by decide)))
  exact_mod_cast hf

end
end Koala7039.Projection
