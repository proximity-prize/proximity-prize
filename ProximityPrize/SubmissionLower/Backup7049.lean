import ProximityPrize.SubmissionLower.Duo7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}
variable {D : Duo} {P Q p : Poly4} {f₀ k c t d w : ℕ}

variable {dh wh x₀ : ℕ}

def boxAt (D : Duo) (dh wh : ℕ) : Class4 := trim ((dh,wh,D.z.cap.1.2.2.1,wh),0)

def afterPeel (W : WindowCert) (b : Boundary) (D : Duo) (d w g : ℕ) : ℕ :=
  let z := D.z.peel d w
  layerPrice (tune W g) b z (D.a.peel d w :: D.aux) (shared (tune W g) z []) D.cz

def CheckPeel (W : WindowCert) (b : Boundary) (D : Duo) (d w g : ℕ) : Prop :=
  valid (tune W g) b (D.z.peel d w) (D.a.peel d w :: D.aux)

instance (W : WindowCert) (b : Boundary) (D : Duo) (d w g : ℕ) :
    Decidable (CheckPeel W b D d w g) := by unfold CheckPeel;infer_instance

lemma backing_cut (h : Backing C J prop k D P Q)
    (hj : ∀ γ, (J γ).IsPrime) (hp : p ∣ P) (hq : p ∣ Q)
    (hl : d ≤ (exactClass4 p).1.1) (hw : w ≤ (exactClass4 p).1.2.2.2)
    (hb : B ⊆ C) (hout : ∀ γ ∈ B, p ∉ J γ) :
    ∃ y, Covers B J (D.z.peel d w) y ∧ Origin B J k D.cz y ∧
      Lots B J (D.a.peel d w :: D.aux) (fun r => r ^ D.z.num ∣ y → prop r) := by
  obtain ⟨x,hdx,hx⟩ := h.first.peel hj hp hl hw hb hout
  obtain ⟨y,hdy,hy⟩ := h.second.peel hj hq hl hw hb hout
  refine ⟨y,hy,h.alt.reduce hb hdy,?_⟩
  rw [Lots]
  exact ⟨x,hx,h.rest.mono hb (fun r h' h1 h2 => h' (h1.trans hdx) (h2.trans hdy))⟩

lemma pay_after_peel (src : Supply M F A W) (hc : C ⊆ A) (sl : Slope C (kernels M F))
    (h : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b)
    (hsur : Surplus C (kernels M F) W D P Q f p)
    (hl : d ≤ (exactClass4 p).1.1) (hw : w ≤ (exactClass4 p).1.2.2.2)
    (cred : Credit W b D g t) (ok : CheckPeel W b D d w g) :
    C.card ≤ (locus C (kernels M F) p).card + (afterPeel W b D d w g + t) := by
  let L := locus C (kernels M F) p
  let B := C \ L
  have hL : L ⊆ C := Finset.filter_subset _ _
  have hb : B ⊆ C := Finset.sdiff_subset
  have hout (γ) (hγ : γ ∈ B) : p ∉ kernels M F γ := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hγ
    exact fun hp => h2 (Finset.mem_filter.mpr ⟨h1,hp⟩)
  obtain ⟨y,hy,ho,hlots⟩ := backing_cut h (fun γ => RingHom.ker_isPrime _)
    hsur.1 hsur.2.1 hl hw hb hout
  have hc' : C.card = L.card + B.card := by
    rw [show B = C \ L from rfl,Finset.card_sdiff_of_subset hL]
    exact (Nat.add_sub_of_le (Finset.card_le_card hL)).symm
  rw [hc']
  refine Nat.add_le_add_left (cred.use src hc hb sl h closed ?_) _
  intro σ e
  refine cross_layer (ys := []) e (sl.sub hb) hy ho ok hlots (closed.sub hb) ?_ ?_
  · exact fun _ h => by simp at h
  · rw [crossOK]
    exact ok.2.2.1.1

def Reserve (W : WindowCert) (b : Boundary) (D : Duo) (f c d w dh wh : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A C : Finset K} {prop : Poly4 → Prop} {P Q p : Poly4},
    Supply M F A W → C ⊆ A → Slope C (kernels M F) →
    Backing C (kernels M F) prop (b7000 + W.hi) D P Q → Closure C (kernels M F) prop b →
    Surplus C (kernels M F) W D P Q f p →
    d ≤ (exactClass4 p).1.1 → w ≤ (exactClass4 p).1.2.2.2 →
    (exactClass4 p).1.1 ≤ dh → (exactClass4 p).1.2.2.2 ≤ wh → C.card ≤ c

lemma boxAt_upper (h : Backing C J prop k D P Q)
    (hs : Surplus C J W D P Q f p)
    (hd : (exactClass4 p).1.1 ≤ dh) (hw : (exactClass4 p).1.2.2.2 ≤ wh) :
    leClass4 (exactClass4 p) (boxAt D dh wh) := by
  have ht := chamber4_exactClass4 p
  refine trim_upper ht ⟨⟨hd,(le_max_left _ _).trans (ht.2.2.1.trans hw),
    (piece_cap h.second hs.2.1).1.2.2.1,hw⟩,?_⟩
  exact le_of_eq hs.2.2.1

lemma Reserve.free (h : NoMore ((tune W f).static (boxAt D dh wh)) (face W D f)) :
    Reserve W b D f c d w dh wh := by
  intro u del M Γ F A C prop P Q p _ _ _ back _ hs _ _ hd hw
  exact False.elim ((not_le_of_gt hs.2.2.2.2.2)
    ((hs.2.2.2.2.1 _ (trim_ch _) (boxAt_upper back hs hd hw)).trans
      (h.le (chamber4_exactClass4 p) hs.2.2.1)))

lemma Reserve.pay (cred : Credit W b D g t) (ok : CheckPeel W b D d w g)
    (hx : fee ((tune W f).static (boxAt D dh wh)) (boxAt D dh wh) +
      (afterPeel W b D d w g + t) ≤ c) : Reserve W b D f c d w dh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hl hw hd hh
  have h := boxAt_upper back hs hd hh
  exact (pay_after_peel src hc sl back closed hs hl hw cred ok).trans
    ((Nat.add_le_add ((hs.2.2.2.2.1 _ (trim_ch _) h).trans (fee_mono (fun _ => le_rfl) h)) le_rfl).trans hx)

lemma Reserve.byD (a : Reserve W b D f c d w x₀ wh) (b' : Reserve W b D f c (x₀+1) w dh wh) :
    Reserve W b D f c d w dh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hl hw hd hh
  by_cases h : (exactClass4 p).1.1 ≤ x₀
  · exact a src hc sl back closed hs hl hw h hh
  · exact b' src hc sl back closed hs (lt_of_not_ge h) hw hd hh

lemma Reserve.byW (a : Reserve W b D f c d w dh x₀) (b' : Reserve W b D f c d (x₀+1) dh wh) :
    Reserve W b D f c d w dh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hl hw hd hh
  by_cases h : (exactClass4 p).1.2.2.2 ≤ x₀
  · exact a src hc sl back closed hs hl hw hd h
  · exact b' src hc sl back closed hs hl (lt_of_not_ge h) hd hh

structure PriceList (W : WindowCert) (b : Boundary) (D : Duo) (c : ℕ) : Prop where
  accept : ∃ f t, Credit W b D f t ∧ Standard W b D f t c ∧
    Reserve W b D f c 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2

theorem PriceList.use (hs : PriceList W b D c) (src : Supply M F A W) (hc : C ⊆ A)
    (sl : Slope C (kernels M F)) (h : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b) : C.card ≤ c := by
  obtain ⟨f,t,hf,ok,r⟩ := hs.accept
  rcases standard_or_surplus src hc sl h closed hf ok with he|⟨p,hp⟩
  · exact he
  · have hl := piece_cap h.second hp.2.1
    have hw := (le_max_right _ _).trans (chamber4_exactClass4 p).2.2.1
    exact r src hc sl h closed hp (Nat.zero_le _) (by have := hp.2.2.2.1;omega)
      hl.1.1 hl.1.2.2.2


end
end Koala7049
