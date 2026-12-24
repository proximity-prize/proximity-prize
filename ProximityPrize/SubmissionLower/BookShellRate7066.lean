import ProximityPrize.SubmissionLower.BookShellStep7065
import ProximityPrize.SubmissionLower.BookShellExterior7066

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


/-- pay lists the transfers along this window's active shells, starting at
    the outside. The first page with no remaining transfer is the core. -/
structure Frame where
  t : ℕ
  d : ℕ
  l : ℕ
  z : ℕ
  R : ℕ
  fee : ℕ
  pay : List ℕ

def Frame.money (s : Frame) := (s.fee:ℚ)/1000000^3

def Frame.valid (s : Frame) (w H : ℕ) : Bool :=
  decide (w = 2*(w/2)) && decide (s.l = 0 ∨ w ≤ s.l) &&
  decide (131069*s.l ≤ H) &&
  decide (1000*(H-131069*s.l) ≤ s.R*(p7000-H)) &&
  decide (2000*1000000^3*131069*tailCap (w/2) s.z s.l ≤ s.fee*(p7000-H))

lemma cut_rate {m h n y x A q R e : ℕ}
    (hm : 0 < m) (hd : 1000*h ≤ R*m)
    (he : 2000*1000000^3*131069*q ≤ e*m)
    (hx : 12*x*m + 12*y*(h+m) ≤ 12*n*(h+m) + 131069*((A+1)*q)) (hy : y ≤ n) :
    1000*(24*(x:ℚ)) ≤ (1000+(R:ℚ))*(24*(n:ℚ)-24*(y:ℚ)) +
      ((A:ℚ)+1)*((e:ℚ)/1000000^3) := by
  have h₁ : (0:ℚ) < m := by exact_mod_cast hm
  have h₂ : (1000:ℚ)*h ≤ R*(m:ℚ) := by exact_mod_cast hd
  have h₃ : (2000:ℚ)*1000000^3*131069*q ≤ e*(m:ℚ) := by exact_mod_cast he
  have h₄ : 12*(x:ℚ)*m + 12*(y:ℚ)*((h:ℚ)+m) ≤
      12*(n:ℚ)*((h:ℚ)+m)+131069*(((A:ℚ)+1)*q) := by exact_mod_cast hx
  have h₅ : (y:ℚ) ≤ n := by exact_mod_cast hy
  apply le_of_mul_le_mul_right _ h₁
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₅),
    mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℚ) ≤ A+1)]

theorem cut_step {s : Frame} {Q : ℕ} (h : Limit M F b.D b.w A W T G B U) (hr : r < W)
    (he : W ≤ Q) (hq : Q < p7000) (hd : s.valid b.w Q = true)
    (hn : shelf M U b.D b.w A W r ≠ ⊥) :
    witness M F b.D b.w A r ∧
    ∃ x : ℚ, Layer.rank M U b.D b.w A W r =
        Layer.rank M U b.D b.w A W (r+1) + x ∧
      x ≤ dim M F A r b ∧
      ∀ c : Parcel, c.D ≤ b.D → c.w ≤ b.w → s.l ≤ c.D → 2*s.z ≤ c.w →
        ¬witness M F c.D c.w A r →
        1000*x ≤ (1000+(s.R:ℚ))*(dim M F A r b - dim M F A r c) +
          ((A:ℚ)+1) * s.money := by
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
  intro c hD hw hl hz' hne
  simp only [Frame.valid,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨hev,hL⟩,hK⟩,hrate⟩,hfee⟩ := hd
  let N := p7000-Q
  have hb := sliced_projection (N:=N) (H:=Q) (fun i => hv (hg i)) hf hgf hD hw
    (by unfold N t; omega) (by unfold N; omega) (by unfold t; omega)
    hev hz' hl hL hK hne
  rw [Fintype.card_fin] at hb
  have hu : rows M F c.D c.w A r ≤ rows M F b.D b.w A r := by
    rw [←rows_interior hD hw]
    exact inf_le_left
  exact cut_rate (by omega : 0 < p7000-Q) hrate hfee hb (Submodule.finrank_mono hu)

end
end Koala7054.Layer.Persistent.Shell
