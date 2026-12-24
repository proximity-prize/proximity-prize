import ProximityPrize.SubmissionLower.UltraPhysicalFraction
import ProximityPrize.SubmissionLower.BookRectAbsoluteSteps7054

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
open Absolute

variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K} {F : P1.FamilyAt 178827 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp}
variable {w w' : List (Fin 5)}

lemma denseFrac.flow {D : Op} (hd : allowed D) (htt : tt ≤ ss)
    (hf : f ∈ denseFrac M F A C b ss tt m) (hn : n+ss ≤ m) :
    act D f ∈ denseFrac M F A C b ss tt n := by
  refine ⟨act_size hf.1 hd,?_⟩
  intro γ hγ w hw
  rw [packed_act,word_commutes hd]
  apply mark_move hd (hf.2 _ hγ w (by omega))
  intro t
  have hs := stepWtFrac_le htt t
  exact hf.2 _ hγ (t::w) (by
    change stepWtFrac ss tt t + wordWtFrac ss tt w ≤ m
    omega)

lemma denseFrac.mono_budget (hn : n≤m) :
    denseFrac M F A C b ss tt m ≤ denseFrac M F A C b ss tt n :=
  fun _ hf => ⟨hf.1,fun γ hγ w hw => hf.2 γ hγ w (hw.trans hn)⟩

lemma denseFrac.repeat_act {D : Op} (hd : allowed D) (htt : tt ≤ ss)
    (hf : f ∈ denseFrac M F A C b ss tt m) (hn : n+ss*l ≤ m) :
    (act D)^[l] f ∈ denseFrac M F A C b ss tt n := by
  induction l generalizing n with
  | zero => simpa using (denseFrac.mono_budget (n:=n) (m:=m) (by simpa using hn)) hf
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    rw [Nat.mul_succ] at hn
    exact denseFrac.flow hd htt (ih (n:=n+ss) (by omega)) (by omega)

def StrongFrac (R₀ : Ramp) (ss tt m : ℕ) :=
  ∀ D : Op, allowed D → ∀ {k r j : ℕ}, k ≤ j → j ≤ m →
    ss*r ≤ tt*(j-k) → ∀ f ∈ R₀.floor k, (act D)^[r] f ∈ R₀.floor j

lemma StrongFrac.repeated {D : Op} (h : StrongFrac R₀ ss tt m) (hd : allowed D)
    (hf : f ∈ R₀.floor k) (hkj : k≤j) (hjm : j≤m) (hl : ss*l ≤ tt*(j-k)) :
    (act D)^[l] f ∈ R₀.floor j := h D hd hkj hjm hl f hf

lemma weightedRampFrac.strong (htt : tt ≤ ss)
    (hx : ¬baseOf (denseFrac M F A C b ss tt (tt*m)) ⊥) :
    StrongFrac (weightedRampFrac M F A C b ss tt m hx) ss tt m := by
  intro D hd k r j hkj hjm hl f hf
  exact denseFrac.repeat_act (m:=tt*(m-k)) (n:=tt*(m-j)) hd htt hf (by
    have he : (m-j)+(j-k)=m-k := by omega
    calc
      tt*(m-j)+ss*r ≤ tt*(m-j)+tt*(j-k) := Nat.add_le_add_left hl _
      _ = tt*(m-k) := by rw [←Nat.mul_add,he])

end Ladder
end Rect
end
end Koala7054
