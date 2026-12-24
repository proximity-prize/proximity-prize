import ProximityPrize.SubmissionLower.BookRectMetricViewFiber7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder

variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K} {F : P1.FamilyAt 178827 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp}
variable {w w' : List (Fin 5)}

/-- Integer scaling of a rational jet-coordinate weight. -/
def stepWtFrac (ss tt : ℕ) (t : Fin 5) : ℕ := if t.val < 3 then ss else tt

def wordWtFrac (ss tt : ℕ) (w : List (Fin 5)) : ℕ := (w.map (stepWtFrac ss tt)).sum

lemma wordWtFrac_append (ss tt : ℕ) (w w' : List (Fin 5)) :
    wordWtFrac ss tt (w++w') = wordWtFrac ss tt w + wordWtFrac ss tt w' := by
  simp [wordWtFrac]

lemma wordWtFrac_copies (ss tt : ℕ) (i : Fin 5) (n : ℕ) :
    wordWtFrac ss tt (List.replicate n i) = stepWtFrac ss tt i * n := by
  simp [wordWtFrac,mul_comm]

lemma stepWtFrac_le (h : tt ≤ ss) (i : Fin 5) : stepWtFrac ss tt i ≤ ss := by
  unfold stepWtFrac; split <;> omega

lemma wordWtFrac_le_length (htt : tt ≤ ss) (w : List (Fin 5)) :
    wordWtFrac ss tt w ≤ ss * wordWt 1 w := by
  induction w with
  | nil => simp [wordWtFrac,wordWt]
  | cons t w ih =>
    have hs : stepWt 1 t = 1 := by unfold stepWt; split <;> rfl
    change stepWtFrac ss tt t + wordWtFrac ss tt w ≤ ss * (stepWt 1 t + wordWt 1 w)
    rw [hs,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (stepWtFrac_le htt t) ih

lemma stepWtFrac_mul_le {e : ℕ} (h : ss ≤ tt*e) (i : Fin 5) :
    stepWtFrac ss tt i ≤ tt*stepWt e i := by
  unfold stepWtFrac stepWt; split <;> simp_all

lemma wordWtFrac_mul_le {e : ℕ} (h : ss ≤ tt*e) (w : List (Fin 5)) :
    wordWtFrac ss tt w ≤ tt * wordWt e w := by
  induction w with
  | nil => simp [wordWtFrac,wordWt]
  | cons t w ih =>
    change stepWtFrac ss tt t + wordWtFrac ss tt w ≤ tt*(stepWt e t + wordWt e w)
    rw [Nat.mul_add]
    exact Nat.add_le_add (stepWtFrac_mul_le h t) ih

lemma wordWtFrac_one_le (htt : tt ≤ ss) (w : List (Fin 5)) :
    tt * wordWt 1 w ≤ wordWtFrac ss tt w := by
  induction w with
  | nil => simp [wordWtFrac,wordWt]
  | cons t w ih =>
    have hs : stepWt 1 t = 1 := by unfold stepWt; split <;> rfl
    have hs' : tt ≤ stepWtFrac ss tt t := by unfold stepWtFrac; split <;> omega
    change tt * (stepWt 1 t + wordWt 1 w) ≤ stepWtFrac ss tt t + wordWtFrac ss tt w
    rw [hs,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add hs' ih

def denseFrac (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (A : Finset K) (C : Class4) (b ss tt m : ℕ) : System where
  carrier := {f | Size f C b ∧ ∀ γ ∈ A, ∀ w, wordWtFrac ss tt w ≤ m →
    iterateD w (pack BaseField f) ∈ liftIdeal (mark M F γ)}
  zero_mem' := by
    refine ⟨⟨by simp,by intro i; simpa using hasCap4_zero C⟩,?_⟩
    intro γ hγ w hw
    rw [map_zero,iterateD_zero]
    exact Ideal.zero_mem _
  add_mem' := by
    intro f r hf hr
    refine ⟨sum_size hf.1 hr.1,?_⟩
    intro γ hγ w hw
    rw [map_add,iterateD_add]
    exact Ideal.add_mem _ (hf.2 γ hγ w hw) (hr.2 γ hγ w hw)
  smul_mem' := by
    intro k f hf
    refine ⟨smul_size hf.1 k,?_⟩
    intro γ hγ w hw
    rw [map_smul,iterateD_smul,MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (hf.2 γ hγ w hw)

lemma denseFrac.marks {γ : K} (hγ : γ ∈ A) :
    baseOf (denseFrac M F A C b ss tt m) (mark M F γ) :=
  fun _ hf => mem_pack.mp (hf.2 γ hγ [] (Nat.zero_le _))

lemma denseFrac.shift (hf : f ∈ denseFrac M F A C b ss tt m)
    (h : n + wordWtFrac ss tt w ≤ m) :
    partials w f ∈ denseFrac M F A C b ss tt n := by
  refine ⟨partials_size hf.1 _,?_⟩
  intro γ hγ l hl
  rw [packed_partials,←iterateD_append]
  exact hf.2 γ hγ _ (by rw [wordWtFrac_append];omega)

lemma denseFrac.steady {Δ : Finset K} (hs : Δ ⊆ A) :
    denseFrac M F A C b ss tt m ≤ denseFrac M F Δ C b ss tt m :=
  fun _ hf => ⟨hf.1,fun γ hγ => hf.2 γ (hs hγ)⟩

lemma denseFrac.fewer {Δ : Finset K} (hs : Δ ⊆ A)
    (h : ¬baseOf (denseFrac M F A C b ss tt m) ⊥) :
    ¬baseOf (denseFrac M F Δ C b ss tt m) ⊥ :=
  fun he => h (fun f hf => he f (denseFrac.steady hs hf))

def weightedRampFrac (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (A : Finset K) (C : Class4) (b ss tt m : ℕ)
    (h : ¬baseOf (denseFrac M F A C b ss tt (tt*m)) ⊥) : Ramp where
  floor := fun j => denseFrac M F A C b ss tt (tt*(m-j))
  rises := by
    intro i j hij f hf
    exact ⟨hf.1,fun γ hγ w hw => hf.2 γ hγ w (hw.trans
      (Nat.mul_le_mul_left tt (Nat.sub_le_sub_left hij m)))⟩
  starts := by simpa using h

def DeepFrac (R₀ : Ramp) (ss tt m : ℕ) :=
  ∀ {i j : ℕ} {V : Ideal Poly5} {f : Poly5}, j ≤ m →
    baseOf (R₀.floor j) V → f ∈ R₀.floor i → ∀ w, i ≤ j →
      wordWtFrac ss tt w ≤ tt*(j-i) →
      iterateD w (pack BaseField f) ∈ liftIdeal V

lemma weightedRampFrac.deep (h : ¬baseOf (denseFrac M F A C b ss tt (tt*m)) ⊥) :
    DeepFrac (weightedRampFrac M F A C b ss tt m h) ss tt m := by
  intro i j V f hj hv hf w hij hw
  rw [←packed_partials,mem_pack]
  exact hv _ (denseFrac.shift (m:=tt*(m-i)) (n:=tt*(m-j)) (w:=w) (M:=M) (F:=F) (A:=A)
    (C:=C) (b:=b) (ss:=ss) (tt:=tt) hf (by
      have he : (m-j)+(j-i)=m-i := by omega
      calc
        tt*(m-j)+wordWtFrac ss tt w ≤ tt*(m-j)+tt*(j-i) := Nat.add_le_add_left hw _
        _ = tt*(m-i) := by rw [←Nat.mul_add,he]))

lemma DeepFrac.order (h : DeepFrac R₀ ss tt m) (hj : j ≤ m)
    (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) :
    front (liftIdeal V) 1 1 (j+1-k) (pack BaseField f) := by
  intro r s hrs
  have hk : k+r+s ≤ j := by omega
  have h' := h hj hb hf (List.replicate r 3 ++ List.replicate s 4) (by omega) (by
    rw [wordWtFrac_append,wordWtFrac_copies,wordWtFrac_copies]
    change tt*r+tt*s ≤ tt*(j-k)
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega))
  rw [iterateD_append,iterateD_copies,iterateD_copies] at h'
  exact h'

lemma DeepFrac.square (h : DeepFrac R₀ ss tt m) (hj : j ≤ m)
    (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) (ha : k+a+b≤j) :
    orderAt V a b f := fun _ _ _ _ => h.order hj hb hf _ _ (by omega)

lemma DeepFrac.of_mul_le {e : ℕ} (h : DeepFrac R₀ ss tt m) (he : ss ≤ tt*e) :
    Deep R₀ e m := by
  intro i j V f hj hv hf w hw
  apply h hj hv hf w (by omega)
  exact (wordWtFrac_mul_le he w).trans (Nat.mul_le_mul_left _ (by omega))

end Ladder
end Rect
end
end Koala7054
