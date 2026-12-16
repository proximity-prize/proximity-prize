import ProximityPrize.SubmissionBinaryLower.ExceptionalFibres
import ProximityPrize.SubmissionBinaryLower.P64FoundSupp
import Mathlib.LinearAlgebra.Prod
set_option Elab.async false

-- merged module ExceptionalSystem
section Merged_ExceptionalSystem
set_option Elab.async false

/-! The actual linear recursion of quotient tests at an exceptional fibre.
The auxiliary at step i is a trivariate polynomial supported on a finite box. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
open Polynomial P64Found B6402ExceptionalFibres
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K]
abbrev Fibre (K : Type*) [Field K] := Polynomial (Polynomial (Polynomial K))
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

def box (r w z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (r+1) ×ˢ (Finset.range (w+1) ×ˢ Finset.range (z+1))

def testBox (s J T H i : ℕ) := box (s+3*i) (J+5*i) (T+i*H)
def auxBox (s J T H d i : ℕ) := box (s+3*i) (J+5*i-d) (T+i*H-H)

theorem card_box (r w z : ℕ) : (box r w z).card=(r+1)*((w+1)*(z+1)) := by
  simp [box]

abbrev Aux (K : Type*) (b : ℕ) (B : ℕ → Finset (ℕ×ℕ×ℕ)) :=
  (i : Fin b) → (B i.val → K)

variable {U : Type*} [AddCommGroup U] [Module K U]

noncomputable def divMap : (Fibre K)[X] →ₗ[K] (Fibre K)[X] where
  toFun p := p.divX
  map_add' _ _ := divX_add
  map_smul' c p := by apply Polynomial.ext; intro n; simp only [coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]

noncomputable def constMap : Fibre K →ₗ[K] (Fibre K)[X] where
  toFun p := C p
  map_add' _ _ := map_add _ _ _
  map_smul' c p := by exact (Polynomial.smul_C c p).symm

noncomputable def constantTerm : (Fibre K)[X] →ₗ[K] Fibre K where
  toFun p := p.coeff 0
  map_add' _ _ := coeff_add _ _ _
  map_smul' _ _ := Polynomial.coeff_smul _ _ _

noncomputable def layer (F : (Fibre K)[X]) (a : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) : ℕ → U →ₗ[K] (Fibre K)[X]
  | 0 => g
  | i+1 => divMap.comp
      (((LinearMap.mulLeft K (C a)).comp (layer F a g Q i)) -
       ((LinearMap.mulLeft K F).comp (constMap.comp (Q i))))

noncomputable def errorTerm (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (i : ℕ) : U →ₗ[K] Fibre K :=
  constantTerm.comp (layer F a g Q i) - (LinearMap.mulLeft K L).comp (Q i)

noncomputable def equations (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) : U →ₗ[K] ((i : Fin b) → rows i.val → K) :=
  LinearMap.pi fun i => (extr3 (rows i.val)).comp (errorTerm F a L g Q i.val)

theorem kernel_error (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) (u : U)
    (cover : ∀ i<b, errorTerm F a L g Q i u ∈ supp (rows i))
    (zero : equations F a L g Q b rows u=0) (i : ℕ) (hi : i<b) :
    ((layer F a g Q i) u).coeff 0 = L*(Q i u) := by
  have h : extr3 (rows i) (errorTerm F a L g Q i u)=0 := congrFun zero ⟨i,hi⟩
  have e := comb3_extr3 (cover i hi)
  rw [h,map_zero] at e
  exact sub_eq_zero.mp e.symm

theorem kernel_remainder (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) (u : U)
    (cover : ∀ i<b, errorTerm F a L g Q i u ∈ supp (rows i))
    (zero : equations F a L g Q b rows u=0) :
    remainderConditions F a L b (g u) := by
  have go (n i : ℕ) (bound : i+n≤b) : remainderConditions F a L n (layer F a g Q i u) := by
    induction n generalizing i with
    | zero => trivial
    | succ n ih =>
      refine ⟨Q i u,kernel_error F a L g Q b rows u cover zero i (by omega),?_⟩
      exact ih (i+1) (by omega)
  exact go b 0 (by omega)

theorem zero_quotients (F : (Fibre K)[X]) (a L : Fibre K) (hn : L≠0)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
    (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) (u : U)
    (cover : ∀ i<b, errorTerm F a L g Q i u ∈ supp (rows i))
    (zero : equations F a L g Q b rows u=0) (hg : g u=0) :
    ∀ i<b, Q i u=0 := by
  have go (i : ℕ) (hi : i≤b) : layer F a g Q i u=0 := by
    induction i with
    | zero => exact hg
    | succ i ih =>
      have hprev := ih (by omega)
      have hq := kernel_error F a L g Q b rows u cover zero i (by omega)
      rw [hprev,coeff_zero] at hq
      have hq' := (mul_eq_zero.mp hq.symm).resolve_left hn
      change (C a * (layer F a g Q i u)-F*C (Q i u)).divX=0
      simp [hprev,hq']
  intro i hi
  have hq := kernel_error F a L g Q b rows u cover zero i hi
  rw [go i hi.le,coeff_zero] at hq
  exact (mul_eq_zero.mp hq.symm).resolve_left hn

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem

end Merged_ExceptionalSystem

-- merged module ExceptionalSupport
section Merged_ExceptionalSupport
set_option Elab.async false

/-! The finite rectangular support for the exceptional-fibre recursion,
including all positive t-slices that feed the next constant term. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
open Polynomial P64Found B6402ExceptionalSystem
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

structure Bounds (p : Fibre K) (r w z : ℕ) : Prop where
  slope : WtLE 1 0 0 r p
  ordinate : WtLE 0 1 0 w p
  seed : WtLE 0 0 1 z p

theorem in_box (p : Fibre K) (r w z : ℕ) : p∈supp (box r w z) ↔ Bounds p r w z := by
  constructor
  · intro h
    have limits (a b l : ℕ) (hn : c3 p a b l≠0) : a≤r ∧ b≤w ∧ l≤z := by
      have hp : (a,b,l)∈box r w z := by
        by_contra ha
        exact hn (h a b l ha)
      simpa [box] using hp
    exact ⟨fun a b l h => by simpa using (limits a b l h).1,
      fun a b l h => by simpa using (limits a b l h).2.1,
      fun a b l h => by simpa using (limits a b l h).2.2⟩
  · intro h a b l ha
    by_contra hn
    apply ha
    have a1 := h.slope a b l hn
    have a2 := h.ordinate a b l hn
    have a3 := h.seed a b l hn
    simpa [box] using (show a≤r ∧ b≤w ∧ l≤z by simp at a1 a2 a3; exact ⟨a1,a2,a3⟩)

theorem Bounds.mul {p q : Fibre K} {r w z r' w' z' : ℕ} (h : Bounds p r w z)
    (h' : Bounds q r' w' z') : Bounds (p*q) (r+r') (w+w') (z+z') :=
  ⟨h.slope.mul h'.slope,h.ordinate.mul h'.ordinate,h.seed.mul h'.seed⟩

theorem Bounds.mono {p : Fibre K} {r w z r' w' z' : ℕ} (h : Bounds p r w z)
    (hr : r≤r') (hw : w≤w') (hz : z≤z') : Bounds p r' w' z' :=
  ⟨h.slope.mono hr,h.ordinate.mono hw,h.seed.mono hz⟩

theorem Bounds.sub {p q : Fibre K} {r w z : ℕ} (h : Bounds p r w z) (h' : Bounds q r w z) :
    Bounds (p-q) r w z := by
  apply (in_box _ _ _ _).mp
  intro a b l ho
  have hp := (in_box _ _ _ _).mpr h a b l ho
  have hq := (in_box _ _ _ _).mpr h' a b l ho
  change ((p.coeff b).coeff a).coeff l=0 at hp
  change ((q.coeff b).coeff a).coeff l=0 at hq
  simp only [c3,coeff_sub,hp,hq,sub_self]

variable {U : Type*} [AddCommGroup U] [Module K U]

theorem covered (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (u : U)
    (mR J T H d b : ℕ) (hT : H≤T) (hd : d≤J)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g u).coeff j) (mR+3*j) J T)
    (hQ : ∀ i<b, Bounds (Q i u) (mR+3*i) (J+5*i-d) (T+i*H-H)) :
    ∀ i<b, errorTerm F a L g Q i u ∈ supp (testBox mR J T H i) := by
  have step (i : ℕ) (hi : i≤b) (j : ℕ) :
      Bounds ((layer F a g Q i u).coeff j) (mR+3*(i+j)) (J+5*i) (T+i*H) := by
    induction i generalizing j with
    | zero => simpa [layer] using hG j
    | succ i ih =>
      have ha' := ha.mul (ih (by omega) (j+1))
      have hf' := (hF j).mul (hQ i (by omega))
      change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
      rw [coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
      apply (ha'.mono (by omega) (by omega) (by rw [Nat.succ_mul]; omega)).sub
      apply hf'.mono (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
  intro i hi
  apply (in_box _ _ _ _).mpr
  have one := step i hi.le 0
  have two := hL.mul (hQ i hi)
  change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
  apply (one.mono (by omega) le_rfl le_rfl).sub
  exact two.mono (by omega) (by omega) (by omega)

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport

end Merged_ExceptionalSupport
