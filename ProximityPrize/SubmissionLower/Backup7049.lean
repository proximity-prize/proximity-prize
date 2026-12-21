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
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}
variable {D : Duo} {P Q p : Poly4} {f₀ k c t d u₀ w : ℕ}

variable {dh uh wh x₀ : ℕ} {s : Option (Fin 3)} {p6 : Bool}

def shieldLot (D : Duo) (s : Option (Fin 3)) : Lot :=
  match s with
  | none => D.z
  | some i => (D.shields i).1

def shieldCost (D : Duo) (s : Option (Fin 3)) : ℕ :=
  match s with
  | none => D.cz
  | some i => (D.shields i).2

def maskFirst (p6 : Bool) (d u₀ w : ℕ) : List Lot → List Lot
  | [] => []
  | a :: xs => (if p6 then a.peel3 d u₀ w else a) :: xs

def peelAux (D : Duo) (s : Option (Fin 3)) (p6 : Bool) (d u₀ w : ℕ) : List Lot :=
  match s with
  | none => D.a.peel3 d u₀ w :: maskFirst p6 d u₀ w D.aux
  | some _ => D.a.peel3 d u₀ w :: D.z.peel3 d u₀ w :: maskFirst p6 d u₀ w D.aux

def boxAtAt (D : Duo) (s : Option (Fin 3)) (dh uh wh : ℕ) : Class4 :=
  trim ((dh,wh,min uh (shieldLot D s).cap.1.2.2.1,wh),0)

def boxAt (D : Duo) (dh wh : ℕ) : Class4 := boxAtAt D none dh D.z.cap.1.2.2.1 wh

def afterPeelAt (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (p6 : Bool) (d u₀ w g : ℕ) : ℕ :=
  let z := (shieldLot D s).peel3 d u₀ w
  layerPrice (tune W g) b z (peelAux D s p6 d u₀ w) (shared (tune W g) z []) (shieldCost D s)

def afterPeel (W : WindowCert) (b : Boundary) (D : Duo) (d w g : ℕ) : ℕ :=
  afterPeelAt W b D none false d 0 w g

def CheckPeelAt (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (p6 : Bool) (d u₀ w g : ℕ) : Prop :=
  valid (tune W g) b ((shieldLot D s).peel3 d u₀ w) (peelAux D s p6 d u₀ w)

instance (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (p6 : Bool) (d u₀ w g : ℕ) :
    Decidable (CheckPeelAt W b D s p6 d u₀ w g) := by unfold CheckPeelAt; infer_instance

def CheckPeel (W : WindowCert) (b : Boundary) (D : Duo) (d w g : ℕ) : Prop :=
  CheckPeelAt W b D none false d 0 w g

instance (W : WindowCert) (b : Boundary) (D : Duo) (d w g : ℕ) :
    Decidable (CheckPeel W b D d w g) := by unfold CheckPeel; infer_instance

def CheckShield (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (p6 useBase : Bool)
    (i : Fin 3) (d u₀ w dh uh wh g t c : ℕ) : Prop :=
  let bx := boxAtAt D s dh uh wh
  let sp := if useBase then none else s
  let sh := (D.shields i).1
  let Q := trim (maxClass4 bx sh.cap)
  CheckPeelAt W b D sp p6 d u₀ w g ∧ Chamber4 sh.cap.1 ∧ SelfOK (tune W g) Q ∧
    fee (moving2 (tune W g) Q sh.cap sh.num) bx + (afterPeelAt W b D sp p6 d u₀ w g + t) ≤ c

instance (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (p6 useBase : Bool)
    (i : Fin 3) (d u₀ w dh uh wh g t c : ℕ) :
    Decidable (CheckShield W b D s p6 useBase i d u₀ w dh uh wh g t c) := by
  unfold CheckShield Chamber4; infer_instance

def CheckPeel0 (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (useBase : Bool)
    (d u₀ w dh uh wh g t c : ℕ) : Prop :=
  match D.aux with
  | [] => False
  | a0 :: _ =>
    let bx := boxAtAt D s dh uh wh
    let sp := if useBase then none else s
    let Q := trim (maxClass4 bx a0.cap)
    CheckPeelAt W b D sp false d u₀ w g ∧ Chamber4 a0.cap.1 ∧ SelfOK (tune W g) Q ∧
      fee (moving2 (tune W g) Q a0.cap a0.num) bx + (afterPeelAt W b D sp false d u₀ w g + t) ≤ c

instance (W : WindowCert) (b : Boundary) (D : Duo) (s : Option (Fin 3)) (useBase : Bool)
    (d u₀ w dh uh wh g t c : ℕ) :
    Decidable (CheckPeel0 W b D s useBase d u₀ w dh uh wh g t c) := by
  unfold CheckPeel0 Chamber4
  cases D.aux <;> infer_instance

def ShieldDiv (C : Finset K) (J : Marks) (k : ℕ) (D : Duo) (s : Option (Fin 3)) (p : Poly4) : Prop :=
  match s with
  | none => True
  | some i => ∃ H, Covers C J (D.shields i).1 H ∧ Origin C J k (D.shields i).2 H ∧ p ∣ H

def AuxDiv0 (C : Finset K) (J : Marks) (p6 : Bool) (p : Poly4) (xs : List Lot) (f : Poly4 → Prop) : Prop :=
  match xs with
  | [] => Lots C J [] f
  | a0 :: rest => ∃ q0, Covers C J a0 q0 ∧ (p6 = true → p ∣ q0) ∧
      Lots C J rest (fun r => r ^ a0.num ∣ q0 → f r)

lemma auxDiv0_false {f : Poly4 → Prop} (h : Lots C J xs f) : AuxDiv0 C J false p xs f := by
  cases xs with
  | nil => exact h
  | cons a0 rest =>
    obtain ⟨q0, hq0, hrest⟩ := h
    exact ⟨q0, hq0, fun hf => Bool.noConfusion hf, hrest⟩

lemma auxDiv0_peel {f f' : Poly4 → Prop}
    (h : AuxDiv0 C J p6 p xs f) (hj : ∀ γ, (J γ).IsPrime)
    (hl : d ≤ (exactClass4 p).1.1) (hu : u₀ ≤ (exactClass4 p).1.2.2.1) (hw : w ≤ (exactClass4 p).1.2.2.2)
    (hb : B ⊆ C) (hout : ∀ γ ∈ B, p ∉ J γ) (himp : ∀ r, f r → f' r) :
    Lots B J (maskFirst p6 d u₀ w xs) f' := by
  cases xs with
  | nil =>
    change Lots C J [] f at h
    exact h.mono hb himp
  | cons a0 rest =>
    obtain ⟨q0, hq0, hdiv, hrest⟩ := h
    cases p6 with
    | false =>
      change Lots B J (a0 :: rest) f'
      rw [Lots]
      exact ⟨q0, ⟨hq0.ne, hq0.cap, fun γ hγ => hq0.van γ (hb hγ)⟩,
        hrest.mono hb (fun r hr hq => himp r (hr hq))⟩
    | true =>
      obtain ⟨q0', hdq, hq0'⟩ := hq0.peel3 hj (hdiv rfl) hl hu hw hb hout
      change Lots B J (a0.peel3 d u₀ w :: rest) f'
      rw [Lots]
      exact ⟨q0', hq0', hrest.mono hb (fun r hr hq => himp r (hr (hq.trans hdq)))⟩

lemma backing_cut_at (h : Backing C J prop k D P Q)
    (hj : ∀ γ, (J γ).IsPrime) (hp : p ∣ P) (hq : p ∣ Q)
    (hsdiv : ShieldDiv C J k D s p)
    (hadiv : AuxDiv0 C J p6 p D.aux (fun r => r ^ D.a.num ∣ P → r ^ D.z.num ∣ Q → prop r))
    (hl : d ≤ (exactClass4 p).1.1) (hu : u₀ ≤ (exactClass4 p).1.2.2.1) (hw : w ≤ (exactClass4 p).1.2.2.2)
    (hb : B ⊆ C) (hout : ∀ γ ∈ B, p ∉ J γ) :
    ∃ y, Covers B J ((shieldLot D s).peel3 d u₀ w) y ∧ Origin B J k (shieldCost D s) y ∧
      Lots B J (peelAux D s p6 d u₀ w) (fun r => r ^ (shieldLot D s).num ∣ y → prop r) := by
  cases s with
  | none =>
    obtain ⟨x,hdx,hx⟩ := h.first.peel3 hj hp hl hu hw hb hout
    obtain ⟨y,hdy,hy⟩ := h.second.peel3 hj hq hl hu hw hb hout
    refine ⟨y,hy,h.alt.reduce hb hdy,?_⟩
    change Lots B J (D.a.peel3 d u₀ w :: maskFirst p6 d u₀ w D.aux) _
    rw [Lots]
    exact ⟨x,hx,auxDiv0_peel hadiv hj hl hu hw hb hout (fun r h' h1 h2 => h' (h1.trans hdx) (h2.trans hdy))⟩
  | some i =>
    obtain ⟨H,hH,hoH,hpH⟩ := hsdiv
    obtain ⟨x,hdx,hx⟩ := h.first.peel3 hj hp hl hu hw hb hout
    obtain ⟨z,hdz,hz⟩ := h.second.peel3 hj hq hl hu hw hb hout
    obtain ⟨y,hdy,hy⟩ := hH.peel3 hj hpH hl hu hw hb hout
    refine ⟨y,hy,hoH.reduce hb hdy,?_⟩
    change Lots B J (D.a.peel3 d u₀ w :: D.z.peel3 d u₀ w :: maskFirst p6 d u₀ w D.aux) _
    rw [Lots]
    refine ⟨x,hx,?_⟩
    rw [Lots]
    refine ⟨z,hz,?_⟩
    exact auxDiv0_peel hadiv hj hl hu hw hb hout (fun r h' h2 h1 _ => h' (h1.trans hdx) (h2.trans hdz))

lemma pay_after_peel_at (src : Supply M F A W) (hc : C ⊆ A) (sl : Slope C (kernels M F))
    (h : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b)
    (hsur : Surplus C (kernels M F) W D P Q f p)
    (hsdiv : ShieldDiv C (kernels M F) (b7000 + W.hi) D s p)
    (hadiv : AuxDiv0 C (kernels M F) p6 p D.aux (fun r => r ^ D.a.num ∣ P → r ^ D.z.num ∣ Q → prop r))
    (hl : d ≤ (exactClass4 p).1.1) (hu : u₀ ≤ (exactClass4 p).1.2.2.1) (hw : w ≤ (exactClass4 p).1.2.2.2)
    (cred : Credit W b D g t) (ok : CheckPeelAt W b D s p6 d u₀ w g) :
    C.card ≤ (locus C (kernels M F) p).card + (afterPeelAt W b D s p6 d u₀ w g + t) := by
  let L := locus C (kernels M F) p
  let B := C \ L
  have hL : L ⊆ C := Finset.filter_subset _ _
  have hb : B ⊆ C := Finset.sdiff_subset
  have hout (γ) (hγ : γ ∈ B) : p ∉ kernels M F γ := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hγ
    exact fun hp => h2 (Finset.mem_filter.mpr ⟨h1,hp⟩)
  obtain ⟨y,hy,ho,hlots⟩ := backing_cut_at h (fun γ => RingHom.ker_isPrime _)
    hsur.2.1 hsur.2.2.1 hsdiv hadiv hl hu hw hb hout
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

def ReserveAt (s : Option (Fin 3)) (p6 : Bool) (W : WindowCert) (b : Boundary) (D : Duo)
    (f c d u₀ w dh uh wh : ℕ) : Prop :=
  ∀ {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
    {A C : Finset K} {prop : Poly4 → Prop} {P Q p : Poly4},
    Supply M F A W → C ⊆ A → Slope C (kernels M F) →
    Backing C (kernels M F) prop (b7000 + W.hi) D P Q → Closure C (kernels M F) prop b →
    Surplus C (kernels M F) W D P Q f p →
    ShieldDiv C (kernels M F) (b7000 + W.hi) D s p →
    AuxDiv0 C (kernels M F) p6 p D.aux (fun r => r ^ D.a.num ∣ P → r ^ D.z.num ∣ Q → prop r) →
    d ≤ (exactClass4 p).1.1 → u₀ ≤ (exactClass4 p).1.2.2.1 → w ≤ (exactClass4 p).1.2.2.2 →
    (exactClass4 p).1.1 ≤ dh → (exactClass4 p).1.2.2.1 ≤ uh → (exactClass4 p).1.2.2.2 ≤ wh → C.card ≤ c

abbrev Reserve (W : WindowCert) (b : Boundary) (D : Duo) (f c d w dh wh : ℕ) : Prop :=
  ReserveAt none false W b D f c d 0 w dh D.z.cap.1.2.2.1 wh

lemma boxAtAt_upper (h : Backing C J prop k D P Q)
    (hs : Surplus C J W D P Q f p)
    (hsdiv : ShieldDiv C J k D s p)
    (hd : (exactClass4 p).1.1 ≤ dh) (huh : (exactClass4 p).1.2.2.1 ≤ uh)
    (hw : (exactClass4 p).1.2.2.2 ≤ wh) :
    leClass4 (exactClass4 p) (boxAtAt D s dh uh wh) := by
  have ht := chamber4_exactClass4 p
  have hu : (exactClass4 p).1.2.2.1 ≤ min uh (shieldLot D s).cap.1.2.2.1 := by
    refine le_min huh ?_
    cases s with
    | none => exact (piece_cap h.second hs.2.2.1).1.2.2.1
    | some i =>
      obtain ⟨H,hH,_,hpH⟩ := hsdiv
      exact (piece_cap hH hpH).1.2.2.1
  refine trim_upper ht ⟨⟨hd,(le_max_left _ _).trans (ht.2.2.1.trans hw),hu,hw⟩,?_⟩
  exact le_of_eq hs.2.2.2.1

lemma ReserveAt.empty (h : dh < d ∨ uh < u₀ ∨ wh < w ∨ wh < 2 * u₀) :
    ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p _ _ _ _ _ _ _ _ hl hu hw hd huh hh
  have hch := chamber4_exactClass4 p
  unfold Chamber4 at hch
  omega

lemma ReserveAt.free (h : NoMore ((tune W f).static (boxAtAt D s dh uh wh)) (face W D f)) :
    ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p _ _ _ back _ hs hsdiv _ _ _ _ hd huh hw
  exact False.elim ((not_le_of_gt hs.2.2.2.2.2.2)
    ((hs.2.2.2.2.2.1 _ (trim_ch _) (boxAtAt_upper back hs hsdiv hd huh hw)).trans
      (h.le (chamber4_exactClass4 p) hs.2.2.2.1)))

lemma ReserveAt.pay (cred : Credit W b D g t) (ok : CheckPeelAt W b D s p6 d u₀ w g)
    (hx : fee ((tune W f).static (boxAtAt D s dh uh wh)) (boxAtAt D s dh uh wh) +
      (afterPeelAt W b D s p6 d u₀ w g + t) ≤ c) : ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  have h := boxAtAt_upper back hs hsdiv hd huh hh
  exact (pay_after_peel_at src hc sl back closed hs hsdiv hadiv hl hu hw cred ok).trans
    ((Nat.add_le_add ((hs.2.2.2.2.2.1 _ (trim_ch _) h).trans (fee_mono (fun _ => le_rfl) h)) le_rfl).trans hx)

lemma ReserveAt.payBase (cred : Credit W b D g t) (ok : CheckPeelAt W b D none p6 d u₀ w g)
    (hx : fee ((tune W f).static (boxAtAt D s dh uh wh)) (boxAtAt D s dh uh wh) +
      (afterPeelAt W b D none p6 d u₀ w g + t) ≤ c) : ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  have h := boxAtAt_upper back hs hsdiv hd huh hh
  exact (pay_after_peel_at (s := none) src hc sl back closed hs trivial hadiv hl hu hw cred ok).trans
    ((Nat.add_le_add ((hs.2.2.2.2.2.1 _ (trim_ch _) h).trans (fee_mono (fun _ => le_rfl) h)) le_rfl).trans hx)

lemma pay_nondiv (src : Supply M F A W) (hc : C ⊆ A) (sl : Slope C (kernels M F))
    (back : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b)
    (hs : Surplus C (kernels M F) W D P Q f p)
    (hsdiv : ShieldDiv C (kernels M F) (b7000 + W.hi) D s p)
    (hadiv : AuxDiv0 C (kernels M F) p6 p D.aux (fun r => r ^ D.a.num ∣ P → r ^ D.z.num ∣ Q → prop r))
    (hl : d ≤ (exactClass4 p).1.1) (hu : u₀ ≤ (exactClass4 p).1.2.2.1) (hw : w ≤ (exactClass4 p).1.2.2.2)
    (hd : (exactClass4 p).1.1 ≤ dh) (huh : (exactClass4 p).1.2.2.1 ≤ uh) (hh : (exactClass4 p).1.2.2.2 ≤ wh)
    {useBase : Bool} {a : Lot} {H : Poly4}
    (hH : Covers C (kernels M F) a H) (hdiv : ¬ p ∣ H)
    (cred : Credit W b D g t)
    (hpeel : CheckPeelAt W b D (if useBase then none else s) p6 d u₀ w g)
    (hch : Chamber4 a.cap.1)
    (hQ : SelfOK (tune W g) (trim (maxClass4 (boxAtAt D s dh uh wh) a.cap)))
    (hcost : fee (moving2 (tune W g) (trim (maxClass4 (boxAtAt D s dh uh wh) a.cap)) a.cap a.num)
      (boxAtAt D s dh uh wh) + (afterPeelAt W b D (if useBase then none else s) p6 d u₀ w g + t) ≤ c) :
    C.card ≤ c := by
  let L := locus C (kernels M F) p
  let B := C \ L
  have hb : B ⊆ C := Finset.sdiff_subset
  have hout (γ) (hγ : γ ∈ B) : p ∉ kernels M F γ := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hγ
    exact fun hp => h2 (Finset.mem_filter.mpr ⟨h1,hp⟩)
  have hsdiv' : ShieldDiv C (kernels M F) (b7000 + W.hi) D (if useBase then none else s) p := by
    cases useBase
    · exact hsdiv
    · exact trivial
  obtain ⟨y,hy,ho,hlots⟩ := backing_cut_at back (fun γ => RingHom.ker_isPrime _)
    hs.2.1 hs.2.2.1 hsdiv' hadiv hl hu hw hb hout
  have hbx := boxAtAt_upper back hs hsdiv hd huh hh
  have hpx : leClass4 (exactClass4 p) (trim (maxClass4 (boxAtAt D s dh uh wh) a.cap)) :=
    trim_upper (chamber4_exactClass4 p) (leClass4_trans hbx (leClass4_max_left _ _))
  have hyQ : leClass4 a.cap (trim (maxClass4 (boxAtAt D s dh uh wh) a.cap)) :=
    trim_upper hch (leClass4_max_right _ _)
  have hcov : C ⊆ L ∪ B := by
    intro γ hγ
    by_cases hpγ : p ∈ kernels M F γ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hpγ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,fun h => hpγ (Finset.mem_filter.mp h).2⟩)
  have hcard := cred.use src hc (Finset.Subset.refl _) sl back closed (c := fee
    (moving2 (tune W g) (trim (maxClass4 (boxAtAt D s dh uh wh) a.cap)) a.cap a.num)
    (boxAtAt D s dh uh wh) + afterPeelAt W b D (if useBase then none else s) p6 d u₀ w g) fun σ e => by
    have hL := (paired_price2 e hs.1 hs.2.2.2.1 hpx hQ hH hch hyQ hdiv).trans
      (fee_mono (fun _ => le_rfl) hbx)
    have hB := cross_layer (ys := []) (e.restrict hb) (sl.sub hb) hy ho hpeel hlots
      (closed.sub hb) (fun _ h => by simp at h) (by rw [crossOK]; exact hpeel.2.2.1.1)
    exact ((σ.bill_mono hcov).trans (σ.bill_union L B)).trans (Nat.add_le_add hL hB)
  omega

lemma ReserveAt.shield (i : Fin 3) (useBase : Bool) (cred : Credit W b D g t)
    (ok : CheckShield W b D s p6 useBase i d u₀ w dh uh wh g t c)
    (sub : ReserveAt (some i) p6 W b D f c d u₀ w (min dh (D.shields i).1.cap.1.1)
      (min uh (D.shields i).1.cap.1.2.2.1) (min wh (D.shields i).1.cap.1.2.2.2)) :
    ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  obtain ⟨H,hH,hoH⟩ := back.shield i
  by_cases hdiv : p ∣ H
  · have hcap := piece_cap hH hdiv
    exact sub src hc sl back closed hs ⟨H,hH,hoH,hdiv⟩ hadiv hl hu hw
      (le_min hd hcap.1.1) (le_min huh hcap.1.2.2.1) (le_min hh hcap.1.2.2.2)
  · obtain ⟨hpeel,hch,hQ,hcost⟩ := ok
    exact pay_nondiv src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh hH hdiv cred hpeel hch hQ hcost

lemma ReserveAt.peel0 (useBase : Bool) (cred : Credit W b D g t)
    (ok : CheckPeel0 W b D s useBase d u₀ w dh uh wh g t c)
    (sub : ReserveAt s true W b D f c d u₀ w dh uh wh) :
    ReserveAt s false W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  have hadiv' := hadiv
  cases haux : D.aux with
  | nil => simp [CheckPeel0, haux] at ok
  | cons a0 rest =>
    rw [haux] at hadiv'
    obtain ⟨q0, hq0, _, hrest⟩ := hadiv'
    by_cases hdiv : p ∣ q0
    · have hadiv_t : AuxDiv0 C (kernels M F) true p D.aux
          (fun r => r ^ D.a.num ∣ P → r ^ D.z.num ∣ Q → prop r) := by
        rw [haux]; exact ⟨q0, hq0, fun _ => hdiv, hrest⟩
      exact sub src hc sl back closed hs hsdiv hadiv_t hl hu hw hd huh hh
    · unfold CheckPeel0 at ok
      rw [haux] at ok
      obtain ⟨hpeel,hch,hQ,hcost⟩ := ok
      exact pay_nondiv src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh hq0 hdiv cred hpeel hch hQ hcost

lemma ReserveAt.byD (a : ReserveAt s p6 W b D f c d u₀ w x₀ uh wh)
    (b' : ReserveAt s p6 W b D f c (x₀+1) u₀ w dh uh wh) :
    ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  by_cases h : (exactClass4 p).1.1 ≤ x₀
  · exact a src hc sl back closed hs hsdiv hadiv hl hu hw h huh hh
  · exact b' src hc sl back closed hs hsdiv hadiv (lt_of_not_ge h) hu hw hd huh hh

lemma ReserveAt.byU (a : ReserveAt s p6 W b D f c d u₀ w dh x₀ wh)
    (b' : ReserveAt s p6 W b D f c d (x₀+1) w dh uh wh) :
    ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  by_cases h : (exactClass4 p).1.2.2.1 ≤ x₀
  · exact a src hc sl back closed hs hsdiv hadiv hl hu hw hd h hh
  · exact b' src hc sl back closed hs hsdiv hadiv hl (lt_of_not_ge h) hw hd huh hh

lemma ReserveAt.byW (a : ReserveAt s p6 W b D f c d u₀ w dh uh x₀)
    (b' : ReserveAt s p6 W b D f c d u₀ (x₀+1) dh uh wh) :
    ReserveAt s p6 W b D f c d u₀ w dh uh wh := by
  intro u del M Γ F A C prop P Q p src hc sl back closed hs hsdiv hadiv hl hu hw hd huh hh
  by_cases h : (exactClass4 p).1.2.2.2 ≤ x₀
  · exact a src hc sl back closed hs hsdiv hadiv hl hu hw hd huh h
  · exact b' src hc sl back closed hs hsdiv hadiv hl hu (lt_of_not_ge h) hd huh hh

lemma Reserve.free (h : NoMore ((tune W f).static (boxAt D dh wh)) (face W D f)) :
    Reserve W b D f c d w dh wh := ReserveAt.free h

lemma Reserve.pay (cred : Credit W b D g t) (ok : CheckPeel W b D d w g)
    (hx : fee ((tune W f).static (boxAt D dh wh)) (boxAt D dh wh) +
      (afterPeel W b D d w g + t) ≤ c) : Reserve W b D f c d w dh wh :=
  ReserveAt.pay cred ok hx

lemma Reserve.byD (a : Reserve W b D f c d w x₀ wh) (b' : Reserve W b D f c (x₀+1) w dh wh) :
    Reserve W b D f c d w dh wh := ReserveAt.byD a b'

lemma Reserve.byW (a : Reserve W b D f c d w dh x₀) (b' : Reserve W b D f c d (x₀+1) dh wh) :
    Reserve W b D f c d w dh wh := ReserveAt.byW a b'

structure PriceList (W : WindowCert) (b : Boundary) (D : Duo) (c : ℕ) : Prop where
  accept : ∃ f t, Credit W b D f t ∧ Standard W b D f t c ∧
    Reserve W b D f c 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2

theorem PriceList.use (hs : PriceList W b D c) (src : Supply M F A W) (hc : C ⊆ A)
    (sl : Slope C (kernels M F)) (h : Backing C (kernels M F) prop (b7000 + W.hi) D P Q)
    (closed : Closure C (kernels M F) prop b) : C.card ≤ c := by
  obtain ⟨f,t,hf,ok,r⟩ := hs.accept
  rcases standard_or_surplus src hc sl h closed hf ok with he|⟨p,hp⟩
  · exact he
  · have hl := piece_cap h.second hp.2.2.1
    have hw := (le_max_right _ _).trans (chamber4_exactClass4 p).2.2.1
    exact r src hc sl h closed hp trivial (auxDiv0_false h.rest) (Nat.zero_le _) (Nat.zero_le _)
      (by have := hp.2.2.2.2.1; omega) hl.1.1 hl.1.2.2.1 hl.1.2.2.2


end
end Koala7049
