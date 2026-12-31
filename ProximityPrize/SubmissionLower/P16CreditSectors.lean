import ProximityPrize.SubmissionLower.P17CreditShiftGroup
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

variable {I : Offers b u p} {lo hi : ℕ}

def partOK (I : Offers b u p) (W : Trial) (d n A U e v : ℕ) :=
  decide (InRange e v ∧ Below e v (295+e) (128+v) ((retag W d).price v)) &&
    (I e v).ok n e v A U ((retag W d).price v)

def sector (I : Offers b u p) (W : Trial) (d n A U lo hi : ℕ) :=
  ∀ e v, possible W e v → lo≤v*64+e → v*64+e<hi → partOK I W d n A U e v

def partTest (I : Offers b u p) (W : Trial) (d n A U lo hi : ℕ) :=
  limits W fun e v => if lo≤v*64+e ∧ v*64+e<hi then partOK I W d n A U e v else true

theorem portion (h : partTest I W d n A U lo hi) : sector I W d n A U lo hi := by
  intro e v hx he hv
  have hc := limits_sound h hx
  rwa [if_pos ⟨he,hv⟩] at hc

theorem sector.join (h : sector I W d n A U lo m) (g : sector I W d n A U m hi) :
    sector I W d n A U lo hi := by
  intro e v hx he hv
  rcases lt_or_ge (v*64+e) m with h'|h'
  · exact h e v hx he h'
  exact g e v hx h' hv

theorem makeCheck {p : ℕ → Bool} (h : ∀ i<n,p i) : check p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [check,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

theorem makeLimits {p : ℕ → ℕ → Bool} (h : ∀ e v,possible W e v → p e v) :
    limits W p := by
  apply makeCheck
  intro i hi
  apply makeCheck
  intro j hj
  split
  · exact h _ _ ⟨by omega,by omega,by assumption,hj⟩
  rfl

def prelim (b u p : ℕ) (W : Trial) (d n A U : ℕ) :=
  decide (W.c≤d ∧ 0<A ∧ 0<U ∧ W.r≤b ∧ W.t≤u ∧ Ahead b u p W.z ∧ n+295+(retag W d).price U<target) &&
  limits W (fun e v => decide (v*64+e<1024))

theorem allParts (h : sector I W d n A U 0 1024) (hx : prelim b u p W d n A U) :
    policy I W d n A U := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hx
  refine Bool.and_eq_true_iff.mpr ⟨h₁,makeLimits ?_⟩
  exact fun e v he => h e v he (Nat.zero_le _) (of_decide_eq_true (limits_sound h₂ he))

end Pine71.Credits
end
