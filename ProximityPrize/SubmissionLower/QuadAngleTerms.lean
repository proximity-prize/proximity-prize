import ProximityPrize.SubmissionLower.QuadArrowGather
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
variable {F G L : (Form k)[X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem frac_twist {E : Type} [Field E] [Algebra (Form k) E] [IsFractionRing (Form k) E]
    (σ : k →+* k) :
    let m := algebraMap (Form k) E
    ∃ τ : E →+* E, (∀ a, τ (m (c₀ a))=m (c₀ (σ a))) ∧ τ (m (y₀ 0))=m (y₀ 0) ∧
       τ (m (y₀ 1))=m (y₀ 1) ∧ τ (m (y₀ 2))=m (y₀ 3) ∧ τ (m (y₀ 3))=m (y₀ 2) := by
  intro m
  let p := Equiv.swap (2:Fin 4) 3
  let f := (MvPolynomial.renameEquiv k p).toRingEquiv
  let s : Form k →+* Form k := f.toRingHom.comp (MvPolynomial.map σ)
  have hi : Function.Injective (m.comp s) :=
    (IsFractionRing.injective (Form k) E).comp
      (f.injective.comp (MvPolynomial.map_injective σ σ.injective))
  let τ : E →+* E := IsFractionRing.lift (g:=m.comp s) hi
  have h (a : Form k) : τ (m a)=m (s a) := IsFractionRing.lift_algebraMap hi a
  have hc (a : k) : s (c₀ a)=c₀ (σ a) := by
    change MvPolynomial.rename p (MvPolynomial.map σ (c₀ a)) = _
    rw [MvPolynomial.map_C,MvPolynomial.rename_C]
  have hx (i : Fin 4) : s (y₀ i) = y₀ (p i) := by
    change MvPolynomial.rename p (MvPolynomial.map σ (y₀ i)) = _
    rw [MvPolynomial.map_X,MvPolynomial.rename_X]
  refine ⟨τ,fun a => by rw [h,hc],?_,?_,?_,?_⟩ <;> rw [h,hx] <;> rfl

theorem Carrier.witness {E : Type} [Field E] [Algebra (Form k) E]
    [IsFractionRing (Form k) E] (h : Carrier F G L) (hF : F≠0) (hG : ¬ L∣G) :
    let m := algebraMap (Form k) E
    ∃ x, F.map m ≠0 ∧ (F.map m).eval x=0 ∧ (G.map m).eval x≠0 ∧
      m (pair L).2≠0 ∧ m (pair L).1=m (pair L).2*x := by
  intro m
  letI : NormalizedGCDMonoid (Form k) := Classical.choice inferInstance
  have hm : Function.Injective m := IsFractionRing.injective .. 
  have hpr := h.prime.isPrimitive (show L.natDegree≠0 by rw [h.linear];decide)
  have h₀ : Irreducible (L.map m) :=
    (hpr.irreducible_iff_irreducible_map_fraction_map (K:=E)).mp h.prime
  have hco : IsCoprime (L.map m) (G.map m) :=
    h₀.coprime_iff_not_dvd.mpr (fun e => hG (hpr.dvd_of_fraction_map_dvd_fraction_map e))
  obtain ⟨x,hx⟩ := exists_root_of_natDegree_eq_one (show (L.map m).natDegree=1 by
    rw [natDegree_map_eq_of_injective hm,h.linear])
  have hn : F.map m≠0 := fun e => hF (map_injective m hm (by rw [e,Polynomial.map_zero]))
  have hf : (F.map m).eval x=0 := by
    obtain ⟨R,hR⟩ := h.sliced
    rw [hR,Polynomial.map_mul,eval_mul,hx.eq_zero,zero_mul]
  have hg : (G.map m).eval x≠0 := by
    obtain ⟨a,b,e⟩ := hco
    intro h
    have h' := congrArg (eval x) e
    rw [eval_add,eval_mul,eval_mul,hx.eq_zero,h,mul_zero,mul_zero,zero_add,eval_one] at h'
    exact zero_ne_one h'
  exact ⟨x,hn,hf,hg,h.screen m x hn hf hg⟩

theorem Carrier.generic [Infinite k] [CharP k 2130706433] (c : Carrier F G L) (σ : k →+* k)
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : F.map φ≠0) (hf : (F.map φ).eval u=0) (hg : (G.map φ).eval u≠0) :
    ∃ (E : Type) (_ : Field E) (_ : Infinite E) (_ : CharP E 2130706433)
      (m : Form k →+* E) (τ : E →+* E) (x : E),
      Function.Injective m ∧ (∀ a:E, ∃ p q:Form k,m q≠0 ∧ a=m p/m q) ∧
      (∀ a,τ (m (c₀ a))=m (c₀ (σ a))) ∧ τ (m (y₀ 0))=m (y₀ 0) ∧
      τ (m (y₀ 1))=m (y₀ 1) ∧ τ (m (y₀ 2))=m (y₀ 3) ∧ τ (m (y₀ 3))=m (y₀ 2) ∧
      F.map m ≠0 ∧ (F.map m).eval x=0 ∧ (G.map m).eval x≠0 ∧
      m (pair L).2≠0 ∧ m (pair L).1=m (pair L).2*x := by
  let E := FractionRing (Form k)
  let m := algebraMap (Form k) E
  have hi : Function.Injective m := IsFractionRing.injective ..
  have hin : Function.Injective (m.comp c₀) := hi.comp (MvPolynomial.C_injective _ _)
  letI : Infinite E := Infinite.of_injective (m.comp c₀) hin
  letI : CharP E 2130706433 := charP_of_injective_ringHom hin _
  have hF : F≠0 := by intro e;rw [e,Polynomial.map_zero] at hn;contradiction
  have hG : ¬L∣G := by
    rintro ⟨R,hR⟩
    exact hg (by rw [hR,Polynomial.map_mul,eval_mul,c.test φ u hn hf hg,zero_mul])
  obtain ⟨τ,hτ,h₁,h₂,h₃,h₄⟩ := frac_twist (E:=E) σ
  obtain ⟨x,hx⟩ := c.witness (E:=E) hF hG
  refine ⟨E,inferInstance,inferInstance,inferInstance,m,τ,x,hi,?_,hτ,h₁,h₂,h₃,h₄,hx⟩
  intro a
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (Form k) a
  exact ⟨p,q,(map_ne_zero_iff m hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hq),he.symm⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
namespace Aster71.Plane.Cubic.Angle
inductive Mode
  | sep (m : ℕ)
  | flat
  | one
  | two (m : ℕ)
  | three
  deriving DecidableEq

inductive Lead
  | mm
  | mn
  | km
  | kn
  | none
  deriving DecidableEq

def Fits (u : Mode) (n a b c k : ℕ) : Prop :=
  match u with
  | .sep m => a + b + c ≤ n ∧ (m - 1) * k + a + 2 * b + 2 * c ≤ m * n
  | .flat => c = 0 ∧ a + b ≤ n ∧ k ≤ 2 * n
  | .one => a + b + 2 * c ≤ n ∧ k + a + b + 2 * c ≤ 2 * n
  | .two m => a + b + 2 * c ≤ n ∧ (m - 1) * k + b + 2 * c ≤ m * n
  | .three => a + b + 2 * c ≤ n ∧ k + a + 3 * c ≤ 2 * n ∧ k + 3 * a + b + 5 * c ≤ 3 * n

def Normal (l : Lead) (a b c : ℕ) : Prop :=
  match l with
  | .mm => b ≤ 1
  | .mn => b = 0 ∨ c = 0
  | .km => a = 0 ∨ b = 0
  | .kn => a = 0 ∨ c = 0
  | .none => True

def Good (u : Mode) (l : Lead) : Prop :=
  match u with
  | .sep m => 2 ≤ m ∧ (l = .mm ∨ l = .mn ∨ l = .km)
  | .flat => l = .none
  | .one => l = .mn
  | .two m => 3 ≤ m ∧ (l = .mn ∨ l = .kn)
  | .three => l = .mn

noncomputable def terms (u : Mode) (l : Lead) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ
    (Finset.range (2 * n + 1))).filter fun x => Fits u n x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      Normal l x.1 x.2.1 x.2.2.1

private theorem slope (m n k : ℕ) (hm : 2 ≤ m) (hk : (m - 1) * k ≤ m * n) : k ≤ 2 * n := by
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < m - 1)
  calc
    (m - 1) * k ≤ m * n := hk
    _ ≤ (2 * (m - 1)) * n := Nat.mul_le_mul_right n (by omega)
    _ = (m - 1) * (2 * n) := by ring

private theorem box {u : Mode} {l : Lead} {n a b c k : ℕ}
    (h : Good u l) (hf : Fits u n a b c k) : a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ k ≤ 2 * n := by
  cases u with
  | sep m =>
    simp only [Fits, Good] at h hf
    have := slope m n k h.1 (by omega)
    omega
  | two m =>
    simp only [Fits, Good] at h hf
    have := slope m n k (by omega) (by omega)
    omega
  | flat => simp only [Fits] at hf; omega
  | one => simp only [Fits] at hf; omega
  | three => simp only [Fits] at hf; omega

theorem mem_terms {u : Mode} {l : Lead} {n a b c k : ℕ} (h : Good u l) :
    (a, b, c, k) ∈ terms u l n ↔ Fits u n a b c k ∧ Normal l a b c := by
  classical
  simp only [terms, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro hf
    obtain ⟨ha, hb, hc, hk⟩ := box h hf.1
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hf⟩

end Aster71.Plane.Cubic.Angle
