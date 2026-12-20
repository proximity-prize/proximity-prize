import ProximityPrize.SubmissionLower.LiftCross7049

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

local instance ringLiftLedger7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

structure Entry where
  c : Class4
  b : ℕ
  l : Cap4

def Entry.test (e : Entry) : Class4 := (e.c.1, e.c.2 + p7000*e.b)
def Entry.stamp (e : Entry) : Stamp := ⟨e.c,money e.l⟩
def ceiling (c : Cap4) : Class4 := (c,p7000*p7000)

def due (e : Entry) (h : Class4) (S : Ideal Poly4) : ℚ :=
  e.stamp.val S + p7000 * md S UClass4 h

structure Ready (x y h : Class4) (e : Entry) : Prop where
  fits : FitsCurve x.1 y.1 e.c.1 e.l
  bound : I4 x y e.test UClass4 < (p7000 : ℤ)
  safe : e.test.2 ≤ p7000*p7000
  ch : Chamber4 h.1
  room : leClass4 (scaleClass4 e.b (money e.l)) h

variable {h : Class4} {e e' : Entry}

lemma Ready.good (r : Ready x y h e) : e.stamp.good := ⟨r.fits.lz,money_ch r.fits.ch⟩

lemma Ready.under (r : Ready x y h e) (hd : DimLE4 S 2) :
    md S e.test (money e.l) ≤ due e h S := by
  have hn := money_ch r.fits.ch
  have hb := md_mono (A:=UClass4) hd chamber4_U (chamber4_scale hn e.b) r.ch r.room
  rw [md_scale hd chamber4_U hn] at hb
  have he : e.test = addClass4 e.c (scaleClass4 (p7000*e.b) UClass4) := by
    simp [Entry.test,addClass4,scaleClass4,scaleCap4,addCap4,UClass4]
  unfold due Entry.stamp Stamp.val
  rw [he,swap S _ (money e.l),md_add hd hn r.fits.lz (chamber4_scale chamber4_U _),
    md_scale hd hn chamber4_U,swap S (money e.l) e.c,swap S (money e.l) UClass4,Nat.cast_mul]
  rw [mul_assoc (p7000 : ℚ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

lemma Ready.delta (r : Ready x y h e) (hu : Up e.stamp e'.stamp)
    {z : Poly4} (b : PairBound p z x e.test) (ht : Under p z T) :
    (∑ S ∈ T, due e' h S) ≤ (∑ S ∈ T, due e h S) +
      (jumpFee x e.test e.stamp e'.stamp : ℚ) := by
  unfold due
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [b.pay ht hu r.good]

def inSet (T : Finset (Ideal Poly4)) (v : Fin 4 → BaseField) : Prop := ∃ S ∈ T, S ≤ pointKer4 v
def remain (T : Finset (Ideal Poly4)) (g : Poly4) := T.filter fun S => g ∈ S
def leave (T : Finset (Ideal Poly4)) (g : Poly4) := T.filter fun S => g ∉ S

def Archive (p q : Poly4) (T : Finset (Ideal Poly4)) (e : Entry) (v : Fin 4 → BaseField) : Prop :=
  ∀ R, (Ideal.span {p,q}).IsMinimalPrime R → R ≤ pointKer4 v →
    R ∈ T ∨ ∃ f : Poly4, HasCap4 f (ceiling e.c.1) ∧ (∀ S ∈ T, f ∈ S) ∧ f ∉ R


lemma next_archive {α β : Type*} {meets : α → β → Prop} {ok ok' : β → Prop}
    {U : α → Prop} {T T' : Finset α} {g : β}
    (step : ∀ f, ok f → ok' f)
    (hg : ok' g)
    (sub : ∀ S, S ∈ T' ↔ S ∈ T ∧ meets S g)
    (a : ∀ R, U R → R ∈ T ∨ ∃ f, ok f ∧ (∀ S ∈ T, meets S f) ∧ ¬ meets R f) :
    ∀ R, U R → R ∈ T' ∨ ∃ f, ok' f ∧ (∀ S ∈ T', meets S f) ∧ ¬ meets R f := by
  intro R h
  rcases a R h with hR|⟨f,hf,hall,hn⟩
  · by_cases h' : meets R g
    · exact Or.inl ((sub R).mpr ⟨hR,h'⟩)
    · exact Or.inr ⟨g,hg,fun S hS => ((sub S).mp hS).2,h'⟩
  · exact Or.inr ⟨f,step f hf,fun S hS => hall S ((sub S).mp hS).1,hn⟩


lemma Up.upper (hu : Up e.stamp e'.stamp) : leCap4 e.c.1 e'.c.1 := hu.1.1.1

lemma ceil_mono {L L' : Cap4} (hl : leCap4 L L') : leClass4 (ceiling L) (ceiling L') :=
  ⟨hl, Nat.le_refl _⟩

lemma Ready.mono (r : Ready x y h e) (hl : leCap4 e.c.1 e'.c.1) :
    leClass4 e.test (ceiling e'.c.1) := ⟨hl,r.safe⟩

lemma remain_iff (g : Poly4) (S : Ideal Poly4) : S ∈ remain T g ↔ S ∈ T ∧ g ∈ S :=
  Finset.mem_filter
lemma Archive.advance {v : Fin 4 → BaseField} (a : Archive p q T e v)
    (r : Ready x y h e) (hu : Up e.stamp e'.stamp) {g : Poly4} (hc : HasCap4 g e.test) :
    Archive p q (remain T g) e' v := by
  have hl := hu.upper
  have hl' : leClass4 (ceiling e.c.1) (ceiling e'.c.1) := ceil_mono hl
  have hg' := r.mono (e':=e') hl
  intro R hr hv
  exact next_archive (meets:=fun (S : Ideal Poly4) (f : Poly4) => f ∈ S)
    (T:=T) (T':=remain T g) (U:=fun R => (Ideal.span {p,q}).IsMinimalPrime R ∧ R ≤ pointKer4 v)
    (ok:=fun f => HasCap4 f (ceiling e.c.1)) (ok':=fun f => HasCap4 f (ceiling e'.c.1))
    (fun _ h' => hasCap4_mono hl' h') (hasCap4_mono hg' hc)
    (remain_iff g) (fun R h' => a R h'.1 h'.2) R ⟨hr,hv⟩

end
end Koala7049.Lift
