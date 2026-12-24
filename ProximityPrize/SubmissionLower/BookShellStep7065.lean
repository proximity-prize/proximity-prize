import ProximityPrize.SubmissionLower.BookShellLayers7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A W r R : ℕ} {U : Submodule L Source2}
  {T G B : ℚ} {b c f : Parcel} {I J H : ℕ → ℚ}

lemma ratio {m h y x : ℕ} (hm : 0 < m) (hd : 1000*h ≤ R*m)
    (hx : x*m + y*(h+m) ≤ r*(h+m)) (hy : y ≤ r) :
    1000*(24*(x:ℚ)) ≤ (1000+(R:ℚ))*(24*(r:ℚ)-24*(y:ℚ)) := by
  have h₁ : (0:ℚ) < m := by exact_mod_cast hm
  have h₂ : (1000:ℚ)*h ≤ R*(m:ℚ) := by exact_mod_cast hd
  have h₃ : (x:ℚ)*m + y*((h:ℚ)+m) ≤ r*((h:ℚ)+m) := by exact_mod_cast hx
  have h₄ : (y:ℚ) ≤ r := by exact_mod_cast hy
  apply le_of_mul_le_mul_right _ h₁
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₄)]

lemma sampling {E K₀ : Type} [Field K₀] [AddCommGroup E] [Module K₀ E]
    (S V : Submodule K₀ E) [Module.Finite K₀ S] :
    ∃ (n : ℕ) (g : Fin n → E), finrank K₀ S = finrank K₀ ↥(S ⊓ V) + n ∧
      (∀ i, g i ∈ S) ∧ (∀ c : Fin n → K₀, (∑ i, c i • g i) ∈ V → ∀ i, c i = 0) := by
  let S₀ := V.comap S.subtype
  obtain ⟨B₀,hZ⟩ := S₀.exists_isCompl
  have hz := (Submodule.equivMapOfInjective S.subtype S.subtype_injective S₀).finrank_eq
  dsimp only [S₀] at hz
  rw [Submodule.map_comap_subtype] at hz
  let B := finBasis K₀ B₀
  refine ⟨_,fun i => S.subtype (B₀.subtype (B i)),?_,fun _ => Subtype.property _,?_⟩
  · rw [←Submodule.finrank_add_eq_of_isCompl hZ]
    exact congrArg (· + finrank K₀ B₀) hz
  intro m hm
  apply Fintype.linearIndependent_iff.mp B.linearIndependent m
  apply B₀.subtype_injective
  rw [map_zero]
  apply Submodule.disjoint_def.mp hZ.disjoint _ _ (Subtype.property _)
  change S.subtype (B₀.subtype _) ∈ V
  simp only [map_sum,map_smul]
  exact hm

theorem step (h : Limit M F b.D b.w A W T G B U) (hr : r < W)
    (he : W < p7000) (hd : 1000*W ≤ R*(p7000-W))
    (hn : shelf M U b.D b.w A W r ≠ ⊥) :
    witness M F b.D b.w A r ∧
    ∃ x : ℚ, Layer.rank M U b.D b.w A W r =
        Layer.rank M U b.D b.w A W (r+1) + x ∧
      x ≤ dim M F A r b ∧
      ∀ c : Parcel, c.D ≤ b.D → c.w ≤ b.w → ¬witness M F c.D c.w A r →
        1000*x ≤ (1000+(R:ℚ))*(dim M F A r b - dim M F A r c) := by
  obtain ⟨P,hP,hp⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨j,hj⟩ := live_col hP.1 hp
  refine ⟨⟨_,chosen hP.1 (h.pay r P hP hp),j,hj,
    weighed (M:=M) hP.1 ((Nat.sub_le _ _).trans h.narrow) hj⟩,?_⟩
  let V := shelf M U b.D b.w A W r
  let k := b7000+M.overhead.toNat
  let t := W-(r+1)
  have hv : V ≤ Amb b.D b.w A k (t+1) := by
    rw [show t+1 = W-r by unfold t; omega]
    exact inf_le_left
  have hfinite : Module.Finite L V := Koala7000.Anchor25Q.finite_submodule_triWeighted _ hv
  obtain ⟨n,g,hz,hg,hfree⟩ := @sampling Source2 L _ _ _ V (Amb b.D b.w A k t) hfinite
  change finrank L V = finrank L ↥(shelf M U b.D b.w A W r ⊓
    Amb b.D b.w A (b7000+M.overhead.toNat) (W-(r+1))) + n at hz
  rw [shelf_next hr] at hz
  have hgf := chooseQ_free (fun i => hv (hg i)) hfree
  have hf (i) : chooseQ (g i) ∈ rows M F b.D b.w A r := by
    have hem : g i ≠ 0 := by
      intro hgi
      have hzero : (∑ j, (if j = i then (1:L) else 0) • g j) ∈ Amb b.D b.w A k t := by
        simp [hgi]
      have heq := hfree (fun j => if j = i then 1 else 0) hzero i
      simp at heq
    exact Or.inr (chosen (hg i).1 (h.pay _ _ (hg i) hem))
  haveI : Module.Finite BaseField (rows M F b.D b.w A r) := finite_rows
  refine ⟨24*(n:ℚ),?_,?_,?_⟩
  · unfold Layer.rank
    change 24*(finrank L V:ℚ) = _
    rw [hz,Nat.cast_add,mul_add]
  · let gg := fun i => (⟨chooseQ (g i),hf i⟩ : rows M F b.D b.w A r)
    have hgg : LinearIndependent BaseField gg := LinearIndependent.of_comp
      (rows M F b.D b.w A r).subtype hgf
    have hs := hgg.fintype_card_le_finrank
    rw [Fintype.card_fin] at hs
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num : (0:ℚ) ≤ 24)
  intro c hD hw hne
  let N := p7000-W
  have hb := bounded_projection (N:=N) (fun i => hv (hg i)) hf hgf hD hw
    (by unfold N t; omega) (by unfold N; omega) hne
  rw [Fintype.card_fin] at hb
  have hu : rows M F c.D c.w A r ≤ rows M F b.D b.w A r := by
    rw [←rows_interior hD hw]
    exact inf_le_left
  have hsmall : 1000*(t+1) ≤ R*N :=
    (Nat.mul_le_mul_left _ (by unfold t; omega : t+1 ≤ W)).trans hd
  exact ratio (by unfold N; omega) hsmall hb (Submodule.finrank_mono hu)

end
end Koala7054.Layer.Persistent.Shell
