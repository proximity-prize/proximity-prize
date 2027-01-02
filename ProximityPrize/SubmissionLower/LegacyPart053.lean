-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart052
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace lqV
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing k4t gfm gfn gfq
open lcD ljF
open lln los lpK lqG
section P2CohTwist
universe u v₁ v₂ v₃ v₄
variable {C : Type u} [Field C]
structure lqU (F : llo.{u, v₁} C) (G : llo.{u, v₂} C) where
  hom : llo.Hom F G
  inv : llo.Hom G F
  kvz : ∀ x, inv.f0 (hom.f0 x) = x
  kvA : ∀ x, inv.f1 (hom.f1 x) = x
  lrd : ∀ x, inv.f2 (hom.f2 x) = x
  lq9 : ∀ x, inv.f01 (hom.f01 x) = x
  lrb : ∀ x, inv.f02 (hom.f02 x) = x
  lrc : ∀ x, inv.f12 (hom.f12 x) = x
  lra : ∀ x, inv.lmc (hom.lmc x) = x
  kvJ : ∀ y, hom.f0 (inv.f0 y) = y
  kvK : ∀ y, hom.f1 (inv.f1 y) = y
  lrq : ∀ y, hom.f2 (inv.f2 y) = y
  lrm : ∀ y, hom.f01 (inv.f01 y) = y
  lro : ∀ y, hom.f02 (inv.f02 y) = y
  lrp : ∀ y, hom.f12 (inv.f12 y) = y
  lrn : ∀ y, hom.lmc (inv.lmc y) = y
namespace lqU
def lqR {F : llo.{u, v₁} C} {G : llo.{u, v₂} C} (e : lqU F G) :
    llo.H0 F ≃ₗ[C] llo.H0 G :=
  LinearEquiv.ofLinearMap (llo.lk7 e.hom) (llo.lk7 e.inv)
    (LinearMap.ext fun _ => Subtype.ext (Prod.ext (e.kvJ _) (Prod.ext (e.kvK _) (e.lrq _))))
    (LinearMap.ext fun _ => Subtype.ext (Prod.ext (e.kvz _) (Prod.ext (e.kvA _) (e.lrd _))))
def lqS {F : llo.{u, v₁} C} {G : llo.{u, v₂} C} (e : lqU F G) :
    llo.H1 F ≃ₗ[C] llo.H1 G :=
  LinearEquiv.ofLinearMap (llo.lk8 e.hom) (llo.lk8 e.inv)
    (LinearMap.ext fun q => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (llo.llq e.hom (llo.llq e.inv y)) = Submodule.Quotient.mk y
      congr 1; exact Subtype.ext (Prod.ext (e.lrm _) (Prod.ext (e.lro _) (e.lrp _))))
    (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (llo.llq e.inv (llo.llq e.hom x)) = Submodule.Quotient.mk x
      congr 1; exact Subtype.ext (Prod.ext (e.lq9 _) (Prod.ext (e.lrb _) (e.lrc _))))
def lqT {F : llo.{u, v₁} C} {G : llo.{u, v₂} C} (e : lqU F G) :
    llo.H2 F ≃ₗ[C] llo.H2 G :=
  LinearEquiv.ofLinearMap (llo.lk9 e.hom) (llo.lk9 e.inv)
    (LinearMap.ext fun q => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.hom.lmc (e.inv.lmc y)) = Submodule.Quotient.mk y
      rw [e.lrn])
    (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.inv.lmc (e.hom.lmc x)) = Submodule.Quotient.mk x
      rw [e.lra])
end lqU
private lemma lq8 {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {i : R →+* S} {s : R} {r : M → N} (h : lla i s r) (w : Sˣ) :
    lla i s (fun x => (w : S) • r x) where
  map_smul a x := by rw [h.map_smul, smul_smul, smul_smul, mul_comm]
  surj y := by
    obtain ⟨n, x, hx⟩ := h.surj ((w⁻¹ : Sˣ) • y)
    refine ⟨n, x, ?_⟩
    rw [hx, smul_smul, mul_comm (w : S), mul_smul]
    congr 1; rw [Units.smul_def, smul_smul, Units.mul_inv, one_smul]
  ker x hx := by
    have h0 : r x = 0 := by
      calc r x = ((w⁻¹ : Sˣ) : S) • ((w : S) • r x) := by rw [smul_smul, Units.inv_mul, one_smul]
        _ = 0 := by rw [hx, smul_zero]
    exact h.ker x h0
private lemma lrJ (m : ℤ) : ((ln4 (C := C) ^ m : (A01 C)ˣ).1 : llb C) = mon C m 0 := by
  have hnat : ∀ k : ℕ, ((ln4 (C := C) ^ k : (A01 C)ˣ).1 : llb C) = (mon C 1 0) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((ln4 (C := C) ^ n : (A01 C)ˣ).1 : llb C) = mon C (n : ℤ) 0
    rw [hnat n, lnt]; simp
  | negSucc n =>
    change (((ln4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : llb C) = mon C (-(n + 1 : ℤ)) 0
    have hpos : ((ln4 (C := C) ^ (n + 1) : (A01 C)ˣ).1 : llb C) = mon C (n + 1 : ℤ) 0 := by
      rw [hnat (n + 1), lnt]; simp
    have hprod : ((ln4 (C := C) ^ (n + 1) : (A01 C)ˣ).1 : llb C) *
        (((ln4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : llb C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((ln4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : llb C)
        = (mon C (-(n + 1 : ℤ)) 0 * mon C (n + 1 : ℤ) 0) *
            (((ln4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : llb C) := by
          rw [lnr]; simp [lnu]
      _ = mon C (-(n + 1 : ℤ)) 0 * (mon C (n + 1 : ℤ) 0 *
            (((ln4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : llb C)) := mul_assoc _ _ _
      _ = mon C (-(n + 1 : ℤ)) 0 := by rw [hprod, mul_one]
private lemma lrK (m : ℤ) : ((loa (C := C) ^ m : (A02 C)ˣ).1 : llb C) = mon C 0 m := by
  have hnat : ∀ k : ℕ, ((loa (C := C) ^ k : (A02 C)ˣ).1 : llb C) = (mon C 0 1) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((loa (C := C) ^ n : (A02 C)ˣ).1 : llb C) = mon C 0 (n : ℤ)
    rw [hnat n, lnt]; simp
  | negSucc n =>
    change (((loa (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : llb C) = mon C 0 (-(n + 1 : ℤ))
    have hpos : ((loa (C := C) ^ (n + 1) : (A02 C)ˣ).1 : llb C) = mon C 0 (n + 1 : ℤ) := by
      rw [hnat (n + 1), lnt]; simp
    have hprod : ((loa (C := C) ^ (n + 1) : (A02 C)ˣ).1 : llb C) *
        (((loa (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : llb C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((loa (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : llb C)
        = (mon C 0 (-(n + 1 : ℤ)) * mon C 0 (n + 1 : ℤ)) *
            (((loa (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : llb C) := by
          rw [lnr]; simp [lnu]
      _ = mon C 0 (-(n + 1 : ℤ)) * (mon C 0 (n + 1 : ℤ) *
            (((loa (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : llb C)) := mul_assoc _ _ _
      _ = mon C 0 (-(n + 1 : ℤ)) := by rw [hprod, mul_one]
private lemma lrL (m : ℤ) : ((lod (C := C) ^ m : (A12 C)ˣ).1 : llb C) = mon C (-m) m := by
  have hnat : ∀ k : ℕ, ((lod (C := C) ^ k : (A12 C)ˣ).1 : llb C) = (mon C (-1) 1) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((lod (C := C) ^ n : (A12 C)ˣ).1 : llb C) = mon C (-(n : ℤ)) (n : ℤ)
    rw [hnat n, lnt]; simp
  | negSucc n =>
    change (((lod (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : llb C) = mon C (n + 1 : ℤ) (-(n + 1 : ℤ))
    have hpos : ((lod (C := C) ^ (n + 1) : (A12 C)ˣ).1 : llb C) = mon C (-(n + 1 : ℤ)) (n + 1 : ℤ) := by
      rw [hnat (n + 1), lnt]; simp
    have hprod : ((lod (C := C) ^ (n + 1) : (A12 C)ˣ).1 : llb C) *
        (((lod (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : llb C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((lod (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : llb C)
        = (mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) * mon C (-(n + 1 : ℤ)) (n + 1 : ℤ)) *
            (((lod (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : llb C) := by
          rw [lnr]; simp [lnu]
      _ = mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) * (mon C (-(n + 1 : ℤ)) (n + 1 : ℤ) *
            (((lod (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : llb C)) := mul_assoc _ _ _
      _ = mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) := by rw [hprod, mul_one]
private lemma lrI (m : ℤ) : ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) = mon C m 0 := by
  have hnat : ∀ k : ℕ, ((ln5 (C := C) ^ k : (llb C)ˣ) : llb C) = (mon C 1 0) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((ln5 (C := C) ^ n : (llb C)ˣ) : llb C) = mon C (n : ℤ) 0
    rw [hnat n, lnt]; simp
  | negSucc n =>
    change (((ln5 (C := C) ^ (n + 1))⁻¹ : (llb C)ˣ) : llb C) = mon C (-(n + 1 : ℤ)) 0
    have hpos : ((ln5 (C := C) ^ (n + 1) : (llb C)ˣ) : llb C) = mon C (n + 1 : ℤ) 0 := by
      rw [hnat (n + 1), lnt]; simp
    have hprod : ((ln5 (C := C) ^ (n + 1) : (llb C)ˣ) : llb C) *
        (((ln5 (C := C) ^ (n + 1))⁻¹ : (llb C)ˣ) : llb C) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((ln5 (C := C) ^ (n + 1))⁻¹ : (llb C)ˣ) : llb C)
        = (mon C (-(n + 1 : ℤ)) 0 * mon C (n + 1 : ℤ) 0) *
            (((ln5 (C := C) ^ (n + 1))⁻¹ : (llb C)ˣ) : llb C) := by
          rw [lnr]; simp [lnu]
      _ = mon C (-(n + 1 : ℤ)) 0 * (mon C (n + 1 : ℤ) 0 *
            (((ln5 (C := C) ^ (n + 1))⁻¹ : (llb C)ˣ) : llb C)) := mul_assoc _ _ _
      _ = mon C (-(n + 1 : ℤ)) 0 := by rw [hprod, mul_one]
def lry (F : llo.{u, v₁} C) (m : ℤ) : llo.{u, v₁} C where
  M0 := F.M0
  M1 := F.M1
  M2 := F.M2
  M01 := F.M01
  M02 := F.M02
  M12 := F.M12
  llc := F.llc
  lmd := F.lmd
  lme := F.lme
  lmf := F.lmf
  lnz := F.lnz
  lnC :=
    { toFun := fun x => ((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • F.lnC x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.lnC (c • x) = c • (_ • F.lnC x)
        rw [map_smul, smul_comm] }
  lnA := F.lnA
  lnE :=
    { toFun := fun x => ((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • F.lnE x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.lnE (c • x) = c • (_ • F.lnE x)
        rw [map_smul, smul_comm] }
  lnD := F.lnD
  lnF :=
    { toFun := fun x => ((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • F.lnF x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.lnF (c • x) = c • (_ • F.lnF x)
        rw [map_smul, smul_comm] }
  lnx := F.lnx
  lny := F.lny
  lnB :=
    { toFun := fun x => ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • F.lnB x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun c x => by
        change _ • F.lnB (c • x) = c • (_ • F.lnB x)
        rw [map_smul, smul_comm] }
  lmZ := F.lmZ
  lm2 := lq8 F.lm2 (ln4 (C := C) ^ m)
  lm0 := F.lm0
  lm4 := lq8 F.lm4 (loa (C := C) ^ m)
  lm3 := F.lm3
  lm5 := lq8 F.lm5 (lod (C := C) ^ m)
  lmX := F.lmX
  lmY := F.lmY
  lm1 := lq8 F.lm1 (ln5 (C := C) ^ m)
  llx := F.llx
  llC := fun x => by
    change F.lnx (((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • F.lnC x) =
      ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • F.lnB (F.lnD x)
    rw [F.lmX.map_smul, F.llC]
    congr 1
    change ((ln4 (C := C) ^ m : (A01 C)ˣ).1 : llb C) = ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C)
    rw [lrJ, lrI]
  llG := fun x => by
    change F.lny (((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • F.lnE x) =
      ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) •
        F.lnB (((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • F.lnF x)
    rw [F.lmY.map_smul, F.lm1.map_smul, F.llG, smul_smul]
    congr 1
    change ((loa (C := C) ^ m : (A02 C)ˣ).1 : llb C) =
      ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) * ((lod (C := C) ^ m : (A12 C)ˣ).1 : llb C)
    rw [lrK, lrI, lrL, lnr]
    simp
def lrG {F : llo.{u, v₁} C} {G : llo.{u, v₂} C} (φ : llo.Hom F G) (m : ℤ) :
    llo.Hom (lry F m) (lry G m) where
  f0 := φ.f0
  f1 := φ.f1
  f2 := φ.f2
  f01 := φ.f01
  f02 := φ.f02
  f12 := φ.f12
  lmc := φ.lmc
  llA := φ.llA
  llE := fun x => by
    change φ.f01 (((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • F.lnC (x : F.M1)) =
      ((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • G.lnC (φ.f1 (x : F.M1))
    rw [map_smul]; exact congr_arg _ (φ.llE (x : F.M1))
  llB := φ.llB
  llH := fun x => by
    change φ.f02 (((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • F.lnE (x : F.M2)) =
      ((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • G.lnE (φ.f2 (x : F.M2))
    rw [map_smul]; exact congr_arg _ (φ.llH (x : F.M2))
  llF := φ.llF
  llI := fun x => by
    change φ.f12 (((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • F.lnF (x : F.M2)) =
      ((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • G.lnF (φ.f2 (x : F.M2))
    rw [map_smul]; exact congr_arg _ (φ.llI (x : F.M2))
  lly := φ.lly
  llz := φ.llz
  llD := fun x => by
    change φ.lmc (((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • F.lnB (x : F.M12)) =
      ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • G.lnB (φ.f12 (x : F.M12))
    rw [map_smul]; exact congr_arg _ (φ.llD (x : F.M12))
def lrH {A : llo.{u, v₁} C} {B : llo.{u, v₂} C} {D : llo.{u, v₃} C}
    (E : llo.SES A B D) (m : ℤ) :
    llo.SES (lry A m) (lry B m) (lry D m) where
  ι := lrG E.ι m
  π := lrG E.π m
  lmB := E.lmB; lmF := E.lmF; lmH := E.lmH
  lmC := E.lmC; lmE := E.lmE; lmG := E.lmG; lmD := E.lmD
  lnL := E.lnL; lnP := E.lnP; lnR := E.lnR
  lnM := E.lnM; lnO := E.lnO; lnQ := E.lnQ; lnN := E.lnN
  llX := E.llX; ll1 := E.ll1; ll3 := E.ll3
  llY := E.llY; ll0 := E.ll0; ll2 := E.ll2; llZ := E.llZ
def lrA (k m : ℤ) : lqU (lry (llj C k) m) (llj C (k + m)) := by
  have hm1 : ∀ (k' m' : ℤ) (x : (llj C k').M1),
      ∀ p ∈ (mon C m' 0 * x.1).coeff.support, p.1 + p.2 ≤ k' + m' ∧ 0 ≤ p.2 := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [lnv] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  have hm2 : ∀ (k' m' : ℤ) (x : (llj C k').M2),
      ∀ p ∈ (mon C 0 m' * x.1).coeff.support, p.1 + p.2 ≤ k' + m' ∧ 0 ≤ p.1 := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [lnv] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  have hm12 : ∀ (k' m' : ℤ) (x : (llj C k').M12),
      ∀ p ∈ (mon C m' 0 * x.1).coeff.support, p.1 + p.2 ≤ k' + m' := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [lnv] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; omega
  have hmk1_back : ∀ x : (llj C (k + m)).M1,
      ∀ p ∈ (mon C (-m) 0 * x.1).coeff.support, p.1 + p.2 ≤ k ∧ 0 ≤ p.2 := fun x p hp => by
    have h := hm1 (k + m) (-m) x p hp; exact ⟨by omega, h.2⟩
  have hmk2_back : ∀ x : (llj C (k + m)).M2,
      ∀ p ∈ (mon C 0 (-m) * x.1).coeff.support, p.1 + p.2 ≤ k ∧ 0 ≤ p.1 := fun x p hp => by
    have h := hm2 (k + m) (-m) x p hp; exact ⟨by omega, h.2⟩
  have hmk12_back : ∀ x : (llj C (k + m)).M12,
      ∀ p ∈ (mon C (-m) 0 * x.1).coeff.support, p.1 + p.2 ≤ k := fun x p hp => by
    have h := hm12 (k + m) (-m) x p hp; omega
  refine
    { hom :=
        { f0 := LinearMap.id
          f1 := { toFun := fun x => ⟨mon C m 0 * x.1, hm1 k m x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C m 0 * (r.1 * x.1) = r.1 * (mon C m 0 * x.1); ring) }
          f2 := { toFun := fun x => ⟨mon C 0 m * x.1, hm2 k m x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C 0 m * (r.1 * x.1) = r.1 * (mon C 0 m * x.1); ring) }
          f01 := LinearMap.id
          f02 := LinearMap.id
          f12 := { toFun := fun x => ⟨mon C m 0 * x.1, hm12 k m x⟩
                   map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                   map_smul' := fun r x => Subtype.ext (by
                     change mon C m 0 * (r.1 * x.1) = r.1 * (mon C m 0 * x.1); ring) }
          lmc := LinearMap.id
          llA := fun _ => rfl
          llE := fun x => Subtype.ext (by
            change ((ln4 (C := C) ^ m : (A01 C)ˣ).1 : llb C) * x.1 = mon C m 0 * x.1
            rw [lrJ])
          llB := fun _ => rfl
          llH := fun x => Subtype.ext (by
            change ((loa (C := C) ^ m : (A02 C)ˣ).1 : llb C) * x.1 = mon C 0 m * x.1
            rw [lrK])
          llF := fun _ => rfl
          llI := fun x => Subtype.ext (by
            change mon C m 0 * (((lod (C := C) ^ m : (A12 C)ˣ).1 : llb C) * x.1) = mon C 0 m * x.1
            rw [lrL, ← mul_assoc, lnr]; simp)
          lly := fun _ => rfl
          llz := fun _ => rfl
          llD := fun x => by
            change ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) * x.1 = mon C m 0 * x.1
            rw [lrI] }
      inv :=
        { f0 := LinearMap.id
          f1 := { toFun := fun x => ⟨mon C (-m) 0 * x.1, hmk1_back x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C (-m) 0 * (r.1 * x.1) = r.1 * (mon C (-m) 0 * x.1); ring) }
          f2 := { toFun := fun x => ⟨mon C 0 (-m) * x.1, hmk2_back x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C 0 (-m) * (r.1 * x.1) = r.1 * (mon C 0 (-m) * x.1); ring) }
          f01 := LinearMap.id
          f02 := LinearMap.id
          f12 := { toFun := fun x => ⟨mon C (-m) 0 * x.1, hmk12_back x⟩
                   map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                   map_smul' := fun r x => Subtype.ext (by
                     change mon C (-m) 0 * (r.1 * x.1) = r.1 * (mon C (-m) 0 * x.1); ring) }
          lmc := LinearMap.id
          llA := fun _ => rfl
          llE := fun x => Subtype.ext (by
            change x.1 = ((ln4 (C := C) ^ m : (A01 C)ˣ).1 : llb C) * (mon C (-m) 0 * x.1)
            rw [lrJ, ← mul_assoc, lnr]; simp [lnu])
          llB := fun _ => rfl
          llH := fun x => Subtype.ext (by
            change x.1 = ((loa (C := C) ^ m : (A02 C)ˣ).1 : llb C) * (mon C 0 (-m) * x.1)
            rw [lrK, ← mul_assoc, lnr]; simp [lnu])
          llF := fun _ => rfl
          llI := fun x => Subtype.ext (by
            change mon C (-m) 0 * x.1 = ((lod (C := C) ^ m : (A12 C)ˣ).1 : llb C) * (mon C 0 (-m) * x.1)
            rw [lrL, ← mul_assoc, lnr]; simp)
          lly := fun _ => rfl
          llz := fun _ => rfl
          llD := fun x => by
            change x.1 = ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) * (mon C (-m) 0 * x.1)
            rw [lrI, ← mul_assoc, lnr]; simp [lnu] }
      kvz := fun _ => rfl
      kvA := fun x => Subtype.ext (by
        change mon C (-m) 0 * (mon C m 0 * x.1) = x.1; rw [← mul_assoc, lnr]; simp [lnu])
      lrd := fun x => Subtype.ext (by
        change mon C 0 (-m) * (mon C 0 m * x.1) = x.1; rw [← mul_assoc, lnr]; simp [lnu])
      lq9 := fun _ => rfl
      lrb := fun _ => rfl
      lrc := fun x => Subtype.ext (by
        change mon C (-m) 0 * (mon C m 0 * x.1) = x.1; rw [← mul_assoc, lnr]; simp [lnu])
      lra := fun _ => rfl
      kvJ := fun _ => rfl
      kvK := fun x => Subtype.ext (by
        change mon C m 0 * (mon C (-m) 0 * x.1) = x.1; rw [← mul_assoc, lnr]; simp [lnu])
      lrq := fun x => Subtype.ext (by
        change mon C 0 m * (mon C 0 (-m) * x.1) = x.1; rw [← mul_assoc, lnr]; simp [lnu])
      lrm := fun _ => rfl
      lro := fun _ => rfl
      lrp := fun x => Subtype.ext (by
        change mon C m 0 * (mon C (-m) 0 * x.1) = x.1; rw [← mul_assoc, lnr]; simp [lnu])
      lrn := fun _ => rfl }
def lrF (n : ℕ) (k m : ℤ) :
    lqU (lry (lmg C n k) m) (lmg C n (k + m)) :=
  let e := lrA (C := C) k m
  { hom :=
      { f0 := { toFun := fun x i => e.hom.f0 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f1 := { toFun := fun x i => e.hom.f1 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.hom.f1.map_smul r (x i) }
        f2 := { toFun := fun x i => e.hom.f2 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.hom.f2.map_smul r (x i) }
        f01 := { toFun := fun x i => e.hom.f01 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f02 := { toFun := fun x i => e.hom.f02 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f12 := { toFun := fun x i => e.hom.f12 (x i),
                 map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                 map_smul' := fun r x => funext fun i => e.hom.f12.map_smul r (x i) }
        lmc :=  { toFun := fun x i => e.hom.lmc (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        llA := fun _ => funext fun _ => e.hom.llA _
        llE := fun _ => funext fun _ => e.hom.llE _
        llB := fun _ => funext fun _ => e.hom.llB _
        llH := fun _ => funext fun _ => e.hom.llH _
        llF := fun _ => funext fun _ => e.hom.llF _
        llI := fun _ => funext fun _ => e.hom.llI _
        lly := fun _ => funext fun _ => e.hom.lly _
        llz := fun _ => funext fun _ => e.hom.llz _
        llD := fun _ => funext fun _ => e.hom.llD _ }
    inv :=
      { f0 := { toFun := fun x i => e.inv.f0 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f1 := { toFun := fun x i => e.inv.f1 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.inv.f1.map_smul r (x i) }
        f2 := { toFun := fun x i => e.inv.f2 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.inv.f2.map_smul r (x i) }
        f01 := { toFun := fun x i => e.inv.f01 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f02 := { toFun := fun x i => e.inv.f02 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f12 := { toFun := fun x i => e.inv.f12 (x i),
                 map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                 map_smul' := fun r x => funext fun i => e.inv.f12.map_smul r (x i) }
        lmc :=  { toFun := fun x i => e.inv.lmc (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        llA := fun _ => funext fun _ => e.inv.llA _
        llE := fun _ => funext fun _ => e.inv.llE _
        llB := fun _ => funext fun _ => e.inv.llB _
        llH := fun _ => funext fun _ => e.inv.llH _
        llF := fun _ => funext fun _ => e.inv.llF _
        llI := fun _ => funext fun _ => e.inv.llI _
        lly := fun _ => funext fun _ => e.inv.lly _
        llz := fun _ => funext fun _ => e.inv.llz _
        llD := fun _ => funext fun _ => e.inv.llD _ }
    kvz := fun _ => funext fun _ => e.kvz _
    kvA := fun _ => funext fun _ => e.kvA _
    lrd := fun _ => funext fun _ => e.lrd _
    lq9 := fun _ => funext fun _ => e.lq9 _
    lrb := fun _ => funext fun _ => e.lrb _
    lrc := fun _ => funext fun _ => e.lrc _
    lra := fun _ => funext fun _ => e.lra _
    kvJ := fun _ => funext fun _ => e.kvJ _
    kvK := fun _ => funext fun _ => e.kvK _
    lrq := fun _ => funext fun _ => e.lrq _
    lrm := fun _ => funext fun _ => e.lrm _
    lro := fun _ => funext fun _ => e.lro _
    lrp := fun _ => funext fun _ => e.lrp _
    lrn := fun _ => funext fun _ => e.lrn _ }
theorem lrw (m : ℤ) (hm : -2 ≤ m) : Subsingleton (llo.H2 (llj C m)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  suffices h0 : ∀ q : llo.H2 (llj C m), q = 0 by rw [h0 q₁, h0 q₂]
  intro q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  let z' : llb C := z
  let y01 : (llj C m).M01 := ⟨lmS (fun p => 0 ≤ p.2) z', fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [lmT] at h
    split_ifs at h with hc; exact hc; exact absurd rfl h⟩
  let y02 : (llj C m).M02 := ⟨-(lmS (fun p => p.2 < 0 ∧ 0 ≤ p.1) z'), fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, lmT] at h
    split_ifs at h with hc; exact hc.2; exact absurd rfl h⟩
  let y12 : (llj C m).M12 := ⟨lmS (fun p => p.2 < 0 ∧ p.1 < 0 ∧ p.1 + p.2 ≤ m) z', fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [lmT] at h
    split_ifs at h with hc; exact hc.2.2; exact absurd rfl h⟩
  refine ⟨(y01, y02, y12), ?_⟩
  change (y12.1 - y02.1 + y01.1 : llb C) = z'
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change y12.1.coeff p - y02.1.coeff p + y01.1.coeff p = z'.coeff p
  simp only [y01, y02, y12, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, lmT]
  by_cases h2 : 0 ≤ p.2
  · have h2' : ¬ (p.2 < 0) := by omega
    simp only [h2, h2', false_and, ↓reduceIte, neg_zero, sub_zero, zero_add]
  · have h2' : p.2 < 0 := by omega
    by_cases h1 : 0 ≤ p.1
    · have h1' : ¬ (p.1 < 0) := by omega
      simp only [h2, h2', h1, h1', and_self, false_and, and_false, ↓reduceIte, sub_neg_eq_add, zero_add, add_zero]
    · have h1' : p.1 < 0 := by omega
      have h3 : p.1 + p.2 ≤ m := by omega
      simp only [h2, h2', h1, h1', h3, and_self, and_false, ↓reduceIte, neg_zero, sub_zero, add_zero]
lemma lru (n : ℕ) (m : ℤ) : Subsingleton (llo.H1 (lmg C n m)) :=
  ⟨fun q₁ q₂ => by
    suffices h0 : ∀ q : llo.H1 (lmg C n m), q = 0 by rw [h0 q₁, h0 q₂]
    intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    let y01 : Fin n → (llj C m).M01 := y.1.1
    let y02 : Fin n → (llj C m).M02 := y.1.2.1
    let y12 : Fin n → (llj C m).M12 := y.1.2.2
    have hcoord : ∀ i : Fin n, ∃ x : llo.C0 (llj C m), llo.d0 (llj C m) x = (y01 i, y02 i, y12 i) := fun i => by
      have hyi : llo.d1 (llj C m) (y01 i, y02 i, y12 i) = 0 :=
        congr_fun (LinearMap.mem_ker.mp y.2 : (fun j => llo.d1 (llj C m) (y01 j, y02 j, y12 j)) = 0) i
      have h0 := (lnJ (C := C) m).elim
        (Submodule.Quotient.mk (p := llo.B1 (llj C m)) ⟨(y01 i, y02 i, y12 i), hyi⟩) 0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    choose xi hxi using hcoord
    refine ⟨((fun i => (xi i).1 : (lmg C n m).M0), (fun i => (xi i).2.1 : (lmg C n m).M1),
      (fun i => (xi i).2.2 : (lmg C n m).M2)), ?_⟩
    exact Prod.ext (funext fun i => congr_arg Prod.fst (hxi i))
      (Prod.ext (funext fun i => congr_arg (fun p => p.2.1) (hxi i))
        (funext fun i => congr_arg (fun p => p.2.2) (hxi i)))⟩
lemma lrx (n : ℕ) (m : ℤ) (hm : -2 ≤ m) :
    Subsingleton (llo.H2 (lmg C n m)) :=
  ⟨fun q₁ q₂ => by
    suffices h0 : ∀ q : llo.H2 (lmg C n m), q = 0 by rw [h0 q₁, h0 q₂]
    intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    let get2 : (lmg C n m).C2 → (Fin n → (llj C m).C2) := id
    have hcoord : ∀ i : Fin n, ∃ y : llo.C1 (llj C m), llo.d1 (llj C m) y = get2 z i := fun i =>
      (Submodule.Quotient.mk_eq_zero _).mp ((lrw (C := C) m hm).elim
        (Submodule.Quotient.mk (get2 z i)) 0)
    choose yi hyi using hcoord
    exact ⟨((fun i => (yi i).1 : (lmg C n m).M01), (fun i => (yi i).2.1 : (lmg C n m).M02),
      (fun i => (yi i).2.2 : (lmg C n m).M12)), funext hyi⟩⟩
theorem lq5 (F : llo C) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (llo.H2 (lry F m)) := by
  obtain ⟨n, k, φ, hφ⟩ := lmb F
  let E := llo.lnI φ hφ
  refine ⟨(k : ℤ) - 2, fun m hm => ⟨fun q₁ q₂ => ?_⟩⟩
  let Em := lrH E m
  have hsubO : Subsingleton (llo.H2 (lry (lmg C n (-(k : ℤ))) m)) :=
    (lrF (C := C) n (-(k : ℤ)) m).lqT.toEquiv.subsingleton_congr.mpr
      (lrx n (-(k : ℤ) + m) (by omega))
  obtain ⟨a₁, rfl⟩ := llo.H2_π_surj Em q₁
  obtain ⟨a₂, rfl⟩ := llo.H2_π_surj Em q₂
  rw [hsubO.elim a₁ a₂]
theorem lq4 (F : llo C) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Subsingleton (llo.H1 (lry F m)) := by
  obtain ⟨n, k, φ, hφ⟩ := lmb F
  let E := llo.lnI φ hφ
  obtain ⟨m₁, hm₁⟩ := lq5 (llo.lmO φ)
  refine ⟨m₁, fun m hm => ⟨fun q₁ q₂ => ?_⟩⟩
  suffices h0 : ∀ q : llo.H1 (lry F m), q = 0 by rw [h0 q₁, h0 q₂]
  intro q
  let Em := lrH E m
  have hsub2 : Subsingleton (llo.H2 (lry (llo.lmO φ) m)) := hm₁ m hm
  have hker : q ∈ LinearMap.ker (llo.llS Em) := by
    rw [LinearMap.mem_ker]; exact hsub2.elim _ 0
  rw [llo.ll8 Em] at hker
  obtain ⟨b, rfl⟩ := hker
  have hsub1 : Subsingleton (llo.H1 (lry (lmg C n (-(k : ℤ))) m)) :=
    (lrF (C := C) n (-(k : ℤ)) m).lqS.toEquiv.subsingleton_congr.mpr
      (lru n (-(k : ℤ) + m))
  rw [hsub1.elim b 0, map_zero]
theorem lq2 (F : llo C) :
    ∃ k₀ : ℕ, ∀ m : ℕ, k₀ ≤ m →
      ∃ (N : ℕ) (s : Fin N → llo.H0 (lry F (m : ℤ))),
        Submodule.span (A0 C) (Set.range fun i => (s i).1.1) = ⊤ ∧
        Submodule.span (A1 C) (Set.range fun i => (s i).1.2.1) = ⊤ ∧
        Submodule.span (A2 C) (Set.range fun i => (s i).1.2.2) = ⊤ := by
  obtain ⟨n, k, φ, hφ⟩ := lmb F
  refine ⟨k, fun m hm => ?_⟩
  let d : ℤ := -(k : ℤ) + (m : ℤ)
  have hd_nn : 0 ≤ d := by dsimp only [d]; omega
  let eIso := lrF (C := C) n (-(k : ℤ)) (m : ℤ)
  let φm := lrG φ (m : ℤ)
  let g0 : llo.H0 (llj C d) :=
    ⟨(⟨mon C 0 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨le_rfl, le_rfl⟩⟩,
      ⟨mon C 0 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩,
      ⟨mon C 0 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let g1 : llo.H0 (llj C d) :=
    ⟨(⟨mon C d 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨hd_nn, le_rfl⟩⟩,
      ⟨mon C d 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩,
      ⟨mon C d 0, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, hd_nn⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let g2 : llo.H0 (llj C d) :=
    ⟨(⟨mon C 0 d, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨le_rfl, hd_nn⟩⟩,
      ⟨mon C 0 d, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, hd_nn⟩⟩,
      ⟨mon C 0 d, fun p hp => by
        have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [h]; exact ⟨by omega, le_rfl⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let singleH0 : Fin n → llo.H0 (llj C d) → llo.H0 (lmg C n d) := fun i g =>
    ⟨((fun j => if j = i then g.1.1 else 0),
      (fun j => if j = i then g.1.2.1 else 0),
      (fun j => if j = i then g.1.2.2 else 0)),
     LinearMap.mem_ker.mpr (Prod.ext
       (funext fun j => by
         change (llj C d).lnC (if j = i then g.1.2.1 else 0) -
           (llj C d).lnz (if j = i then g.1.1 else 0) = 0
         split_ifs
         · exact congr_arg Prod.fst (LinearMap.mem_ker.mp g.2)
         · simp)
       (Prod.ext
         (funext fun j => by
           change (llj C d).lnE (if j = i then g.1.2.2 else 0) -
             (llj C d).lnA (if j = i then g.1.1 else 0) = 0
           split_ifs
           · exact congr_arg (fun p => p.2.1) (LinearMap.mem_ker.mp g.2)
           · simp)
         (funext fun j => by
           change (llj C d).lnF (if j = i then g.1.2.2 else 0) -
             (llj C d).lnD (if j = i then g.1.2.1 else 0) = 0
           split_ifs
           · exact congr_arg (fun p => p.2.2) (LinearMap.mem_ker.mp g.2)
           · simp)))⟩
  let pushSec : llo.H0 (lmg C n d) → llo.H0 (lry F (m : ℤ)) := fun g =>
    llo.lk7 φm (llo.lk7 eIso.inv g)
  let s : Fin (n + n + n) → llo.H0 (lry F (m : ℤ)) :=
    Fin.addCases (Fin.addCases (fun i => pushSec (singleH0 i g0)) (fun i => pushSec (singleH0 i g1)))
      (fun i => pushSec (singleH0 i g2))
  refine ⟨n + n + n, s, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hφ.s0 y
    let x' := eIso.hom.f0 x
    have hx_eq : x = eIso.inv.f0 x' := (eIso.kvz x).symm
    rw [hx_eq]
    have hx'_sum : x' = ∑ i : Fin n, (⟨(x' i).1, (x' i).2⟩ : A0 C) • (singleH0 i g0).1.1 := by
      have hT : ∀ (T : Finset (Fin n)) (j : Fin n),
          ((∑ i ∈ T, (⟨(x' i).1, (x' i).2⟩ : A0 C) • (singleH0 i g0).1.1 : (lmg C n d).M0) j) =
            if j ∈ T then x' j else 0 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro j; simp; rfl
        | insert a s ha ih =>
          intro j
          rw [Finset.sum_insert ha]
          change ((⟨(x' a).1, (x' a).2⟩ : A0 C) • (singleH0 a g0).1.1) j +
            (∑ i ∈ s, (⟨(x' i).1, (x' i).2⟩ : A0 C) • (singleH0 i g0).1.1 : (lmg C n d).M0) j = _
          rw [ih j]
          by_cases hja : j = a
          · subst hja
            have hnot : j ∉ s := ha
            simp only [Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change (⟨(x' j).1, (x' j).2⟩ : A0 C) • (if j = j then g0.1.1 else 0) = x' j
            simp only [↓reduceIte]
            apply Subtype.ext; change (x' j).1 * mon C 0 0 = (x' j).1; rw [lnu, mul_one]
          · have h0 : ((⟨(x' a).1, (x' a).2⟩ : A0 C) • (singleH0 a g0).1.1) j = 0 := by
              change (⟨(x' a).1, (x' a).2⟩ : A0 C) • (if j = a then g0.1.1 else 0) = 0
              simp only [hja, ↓reduceIte, smul_zero]
            rw [h0, zero_add]; by_cases hjs : j ∈ s <;> simp [hja, hjs]
      funext j; simpa using (hT Finset.univ j).symm
    change φm.f0 (eIso.inv.f0 x') ∈ _
    rw [hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Fin.castAdd n (Fin.castAdd n i), by
      dsimp only [s]; rw [Fin.addCases_left, Fin.addCases_left]; rfl⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hφ.s1 y
    let x' := eIso.hom.f1 x
    have hx_eq : x = eIso.inv.f1 x' := (eIso.kvA x).symm
    rw [hx_eq]
    let c1 : Fin n → A1 C := fun i => ⟨mon C (-d) 0 * (x' i).1, fun p hp => by
      have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
      have h2 := (x' i).2 _ (Finsupp.mem_support_iff.mpr h1); dsimp at h2; exact ⟨by omega, by omega⟩⟩
    have hx'_sum : x' = ∑ i : Fin n, c1 i • (singleH0 i g1).1.2.1 := by
      have hT : ∀ (T : Finset (Fin n)) (j : Fin n),
          ((∑ i ∈ T, c1 i • (singleH0 i g1).1.2.1 : (lmg C n d).M1) j) =
            if j ∈ T then x' j else 0 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro j; simp; rfl
        | insert a s ha ih =>
          intro j
          rw [Finset.sum_insert ha]
          change (c1 a • (singleH0 a g1).1.2.1) j +
            (∑ i ∈ s, c1 i • (singleH0 i g1).1.2.1 : (lmg C n d).M1) j = _
          rw [ih j]
          by_cases hja : j = a
          · subst hja
            have hnot : j ∉ s := ha
            simp only [Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change c1 j • (if j = j then g1.1.2.1 else 0) = x' j
            simp only [↓reduceIte]
            apply Subtype.ext; change (mon C (-d) 0 * (x' j).1) * mon C d 0 = (x' j).1
            rw [mul_comm (mon C (-d) 0), mul_assoc, lnr]; simp [lnu]
          · have h0 : (c1 a • (singleH0 a g1).1.2.1) j = 0 := by
              change c1 a • (if j = a then g1.1.2.1 else 0) = 0
              simp only [hja, ↓reduceIte, smul_zero]
            rw [h0, zero_add]; by_cases hjs : j ∈ s <;> simp [hja, hjs]
      funext j; simpa using (hT Finset.univ j).symm
    change φm.f1 (eIso.inv.f1 x') ∈ _
    rw [hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Fin.castAdd n (Fin.natAdd n i), by
      dsimp only [s]; rw [Fin.addCases_left, Fin.addCases_right]; rfl⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hφ.s2 y
    let x' := eIso.hom.f2 x
    have hx_eq : x = eIso.inv.f2 x' := (eIso.lrd x).symm
    rw [hx_eq]
    let c2 : Fin n → A2 C := fun i => ⟨mon C 0 (-d) * (x' i).1, fun p hp => by
      have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
      have h2 := (x' i).2 _ (Finsupp.mem_support_iff.mpr h1); dsimp at h2; exact ⟨by omega, by omega⟩⟩
    have hx'_sum : x' = ∑ i : Fin n, c2 i • (singleH0 i g2).1.2.2 := by
      have hT : ∀ (T : Finset (Fin n)) (j : Fin n),
          ((∑ i ∈ T, c2 i • (singleH0 i g2).1.2.2 : (lmg C n d).M2) j) =
            if j ∈ T then x' j else 0 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro j; simp; rfl
        | insert a s ha ih =>
          intro j
          rw [Finset.sum_insert ha]
          change (c2 a • (singleH0 a g2).1.2.2) j +
            (∑ i ∈ s, c2 i • (singleH0 i g2).1.2.2 : (lmg C n d).M2) j = _
          rw [ih j]
          by_cases hja : j = a
          · subst hja
            have hnot : j ∉ s := ha
            simp only [Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change c2 j • (if j = j then g2.1.2.2 else 0) = x' j
            simp only [↓reduceIte]
            apply Subtype.ext; change (mon C 0 (-d) * (x' j).1) * mon C 0 d = (x' j).1
            rw [mul_comm (mon C 0 (-d)), mul_assoc, lnr]; simp [lnu]
          · have h0 : (c2 a • (singleH0 a g2).1.2.2) j = 0 := by
              change c2 a • (if j = a then g2.1.2.2 else 0) = 0
              simp only [hja, ↓reduceIte, smul_zero]
            rw [h0, zero_add]; by_cases hjs : j ∈ s <;> simp [hja, hjs]
      funext j; simpa using (hT Finset.univ j).symm
    change φm.f2 (eIso.inv.f2 x') ∈ _
    rw [hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Fin.natAdd (n + n) i, by
      dsimp only [s]; rw [Fin.addCases_right]; rfl⟩
private def lre (R : Type*) [CommRing R]
    {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [AddCommGroup M₄] [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    (a : M₁ →ₗ[R] M₂) (b : M₃ →ₗ[R] M₄) (c : M₂ →ₗ[R] M₄)
    (h : ∀ x, ∃ y, c (a x) = b y) : (M₂ ⧸ LinearMap.range a) →ₗ[R] (M₄ ⧸ LinearMap.range b) :=
  Submodule.liftQ (LinearMap.range a) ((LinearMap.range b).mkQ.comp c) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := h x; exact ⟨y, hy.symm⟩)
private def lqY {F₁ : llo.{u, v₁} C} {G₁ : llo.{u, v₂} C}
    {F₂ : llo.{u, v₃} C} {G₂ : llo.{u, v₄} C}
    (i₁ : llo.Hom F₁ G₁) (i₂ : llo.Hom F₂ G₂) (g : llo.Hom G₁ G₂)
    (h0 : ∀ x, ∃ y, g.f0 (i₁.f0 x) = i₂.f0 y)
    (h1 : ∀ x, ∃ y, g.f1 (i₁.f1 x) = i₂.f1 y)
    (h2 : ∀ x, ∃ y, g.f2 (i₁.f2 x) = i₂.f2 y)
    (h01 : ∀ x, ∃ y, g.f01 (i₁.f01 x) = i₂.f01 y)
    (h02 : ∀ x, ∃ y, g.f02 (i₁.f02 x) = i₂.f02 y)
    (h12 : ∀ x, ∃ y, g.f12 (i₁.f12 x) = i₂.f12 y)
    (h012 : ∀ x, ∃ y, g.lmc (i₁.lmc x) = i₂.lmc y) :
    llo.Hom (lqb i₁) (lqb i₂) where
  f0 := lre (A0 C) i₁.f0 i₂.f0 g.f0 h0
  f1 := lre (A1 C) i₁.f1 i₂.f1 g.f1 h1
  f2 := lre (A2 C) i₁.f2 i₂.f2 g.f2 h2
  f01 := lre (A01 C) i₁.f01 i₂.f01 g.f01 h01
  f02 := lre (A02 C) i₁.f02 i₂.f02 g.f02 h02
  f12 := lre (A12 C) i₁.f12 i₂.f12 g.f12 h12
  lmc := lre (llb C) i₁.lmc i₂.lmc g.lmc h012
  llA := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f01)) (g.llA x)
  llE := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f01)) (g.llE x)
  llB := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f02)) (g.llB x)
  llH := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f02)) (g.llH x)
  llF := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f12)) (g.llF x)
  llI := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f12)) (g.llI x)
  lly := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.lmc)) (g.lly x)
  llz := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.lmc)) (g.llz x)
  llD := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.lmc)) (g.llD x)
private def lqZ {F₁ : llo.{u, v₁} C} {G₁ : llo.{u, v₂} C}
    {F₂ : llo.{u, v₃} C} {G₂ : llo.{u, v₄} C}
    (i₁ : llo.Hom F₁ G₁) (i₂ : llo.Hom F₂ G₂) (eG : lqU G₁ G₂)
    (hF_fwd0 : ∀ x, ∃ y, eG.hom.f0 (i₁.f0 x) = i₂.f0 y)
    (hF_fwd1 : ∀ x, ∃ y, eG.hom.f1 (i₁.f1 x) = i₂.f1 y)
    (hF_fwd2 : ∀ x, ∃ y, eG.hom.f2 (i₁.f2 x) = i₂.f2 y)
    (hF_fwd01 : ∀ x, ∃ y, eG.hom.f01 (i₁.f01 x) = i₂.f01 y)
    (hF_fwd02 : ∀ x, ∃ y, eG.hom.f02 (i₁.f02 x) = i₂.f02 y)
    (hF_fwd12 : ∀ x, ∃ y, eG.hom.f12 (i₁.f12 x) = i₂.f12 y)
    (hF_fwd012 : ∀ x, ∃ y, eG.hom.lmc (i₁.lmc x) = i₂.lmc y)
    (hF_bwd0 : ∀ x, ∃ y, eG.inv.f0 (i₂.f0 x) = i₁.f0 y)
    (hF_bwd1 : ∀ x, ∃ y, eG.inv.f1 (i₂.f1 x) = i₁.f1 y)
    (hF_bwd2 : ∀ x, ∃ y, eG.inv.f2 (i₂.f2 x) = i₁.f2 y)
    (hF_bwd01 : ∀ x, ∃ y, eG.inv.f01 (i₂.f01 x) = i₁.f01 y)
    (hF_bwd02 : ∀ x, ∃ y, eG.inv.f02 (i₂.f02 x) = i₁.f02 y)
    (hF_bwd12 : ∀ x, ∃ y, eG.inv.f12 (i₂.f12 x) = i₁.f12 y)
    (hF_bwd012 : ∀ x, ∃ y, eG.inv.lmc (i₂.lmc x) = i₁.lmc y) :
    lqU (lqb i₁) (lqb i₂) where
  hom := lqY i₁ i₂ eG.hom hF_fwd0 hF_fwd1 hF_fwd2 hF_fwd01 hF_fwd02 hF_fwd12 hF_fwd012
  inv := lqY i₂ i₁ eG.inv hF_bwd0 hF_bwd1 hF_bwd2 hF_bwd01 hF_bwd02 hF_bwd12 hF_bwd012
  kvz := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f0)) (eG.kvz x)
  kvA := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f1)) (eG.kvA x)
  lrd := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f2)) (eG.lrd x)
  lq9 := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f01)) (eG.lq9 x)
  lrb := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f02)) (eG.lrb x)
  lrc := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.f12)) (eG.lrc x)
  lra := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₁.lmc)) (eG.lra x)
  kvJ := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f0)) (eG.kvJ x)
  kvK := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f1)) (eG.kvK x)
  lrq := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f2)) (eG.lrq x)
  lrm := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f01)) (eG.lrm x)
  lro := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f02)) (eG.lro x)
  lrp := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.f12)) (eG.lrp x)
  lrn := fun q => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact congr_arg (Submodule.Quotient.mk (p := LinearMap.range i₂.lmc)) (eG.lrn x)
private def lrD {F : llo.{u, v₁} C} {G : llo.{u, v₂} C}
    (i : llo.Hom F G) (m : ℤ) :
    llo.Hom (lry (lqb i) m) (lqb (lrG i m)) where
  f0 := LinearMap.id; f1 := LinearMap.id; f2 := LinearMap.id
  f01 := LinearMap.id; f02 := LinearMap.id; f12 := LinearMap.id; lmc := LinearMap.id
  llA := fun _ => rfl
  llE := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • (LinearMap.range i.f01).mkQ (G.lnC x) =
      (LinearMap.range i.f01).mkQ (((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • G.lnC x)
    rw [map_smul]
  llB := fun _ => rfl
  llH := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • (LinearMap.range i.f02).mkQ (G.lnE x) =
      (LinearMap.range i.f02).mkQ (((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • G.lnE x)
    rw [map_smul]
  llF := fun _ => rfl
  llI := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • (LinearMap.range i.f12).mkQ (G.lnF x) =
      (LinearMap.range i.f12).mkQ (((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • G.lnF x)
    rw [map_smul]
  lly := fun _ => rfl
  llz := fun _ => rfl
  llD := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • (LinearMap.range i.lmc).mkQ (G.lnB x) =
      (LinearMap.range i.lmc).mkQ (((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • G.lnB x)
    rw [map_smul]
private def lrC {F : llo.{u, v₁} C} {G : llo.{u, v₂} C}
    (i : llo.Hom F G) (m : ℤ) :
    llo.Hom (lqb (lrG i m)) (lry (lqb i) m) where
  f0 := LinearMap.id; f1 := LinearMap.id; f2 := LinearMap.id
  f01 := LinearMap.id; f02 := LinearMap.id; f12 := LinearMap.id; lmc := LinearMap.id
  llA := fun _ => rfl
  llE := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f01).mkQ (((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • G.lnC x) =
      ((ln4 (C := C) ^ m : (A01 C)ˣ) : A01 C) • (LinearMap.range i.f01).mkQ (G.lnC x)
    rw [map_smul]
  llB := fun _ => rfl
  llH := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f02).mkQ (((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • G.lnE x) =
      ((loa (C := C) ^ m : (A02 C)ˣ) : A02 C) • (LinearMap.range i.f02).mkQ (G.lnE x)
    rw [map_smul]
  llF := fun _ => rfl
  llI := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f12).mkQ (((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • G.lnF x) =
      ((lod (C := C) ^ m : (A12 C)ˣ) : A12 C) • (LinearMap.range i.f12).mkQ (G.lnF x)
    rw [map_smul]
  lly := fun _ => rfl
  llz := fun _ => rfl
  llD := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.lmc).mkQ (((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • G.lnB x) =
      ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) • (LinearMap.range i.lmc).mkQ (G.lnB x)
    rw [map_smul]
private def lrE {F : llo.{u, v₁} C} {G : llo.{u, v₂} C}
    (i : llo.Hom F G) (m : ℤ) :
    lqU (lry (lqb i) m) (lqb (lrG i m)) where
  hom := lrD i m
  inv := lrC i m
  kvz := fun _ => rfl; kvA := fun _ => rfl; lrd := fun _ => rfl
  lq9 := fun _ => rfl; lrb := fun _ => rfl; lrc := fun _ => rfl; lra := fun _ => rfl
  kvJ := fun _ => rfl; kvK := fun _ => rfl; lrq := fun _ => rfl
  lrm := fun _ => rfl; lro := fun _ => rfl; lrp := fun _ => rfl; lrn := fun _ => rfl
def lqU.trans {F : llo.{u, v₁} C} {G : llo.{u, v₂} C} {H : llo.{u, v₃} C}
    (e₁ : lqU F G) (e₂ : lqU G H) : lqU F H where
  hom :=
    { f0 := e₂.hom.f0.comp e₁.hom.f0, f1 := e₂.hom.f1.comp e₁.hom.f1, f2 := e₂.hom.f2.comp e₁.hom.f2
      f01 := e₂.hom.f01.comp e₁.hom.f01, f02 := e₂.hom.f02.comp e₁.hom.f02
      f12 := e₂.hom.f12.comp e₁.hom.f12, lmc := e₂.hom.lmc.comp e₁.hom.lmc
      llA := fun x => by dsimp; rw [e₁.hom.llA, e₂.hom.llA]
      llE := fun x => by dsimp; rw [e₁.hom.llE, e₂.hom.llE]
      llB := fun x => by dsimp; rw [e₁.hom.llB, e₂.hom.llB]
      llH := fun x => by dsimp; rw [e₁.hom.llH, e₂.hom.llH]
      llF := fun x => by dsimp; rw [e₁.hom.llF, e₂.hom.llF]
      llI := fun x => by dsimp; rw [e₁.hom.llI, e₂.hom.llI]
      lly := fun x => by dsimp; rw [e₁.hom.lly, e₂.hom.lly]
      llz := fun x => by dsimp; rw [e₁.hom.llz, e₂.hom.llz]
      llD := fun x => by dsimp; rw [e₁.hom.llD, e₂.hom.llD] }
  inv :=
    { f0 := e₁.inv.f0.comp e₂.inv.f0, f1 := e₁.inv.f1.comp e₂.inv.f1, f2 := e₁.inv.f2.comp e₂.inv.f2
      f01 := e₁.inv.f01.comp e₂.inv.f01, f02 := e₁.inv.f02.comp e₂.inv.f02
      f12 := e₁.inv.f12.comp e₂.inv.f12, lmc := e₁.inv.lmc.comp e₂.inv.lmc
      llA := fun x => by dsimp; rw [e₂.inv.llA, e₁.inv.llA]
      llE := fun x => by dsimp; rw [e₂.inv.llE, e₁.inv.llE]
      llB := fun x => by dsimp; rw [e₂.inv.llB, e₁.inv.llB]
      llH := fun x => by dsimp; rw [e₂.inv.llH, e₁.inv.llH]
      llF := fun x => by dsimp; rw [e₂.inv.llF, e₁.inv.llF]
      llI := fun x => by dsimp; rw [e₂.inv.llI, e₁.inv.llI]
      lly := fun x => by dsimp; rw [e₂.inv.lly, e₁.inv.lly]
      llz := fun x => by dsimp; rw [e₂.inv.llz, e₁.inv.llz]
      llD := fun x => by dsimp; rw [e₂.inv.llD, e₁.inv.llD] }
  kvz := fun x => by dsimp; rw [e₂.kvz, e₁.kvz]
  kvA := fun x => by dsimp; rw [e₂.kvA, e₁.kvA]
  lrd := fun x => by dsimp; rw [e₂.lrd, e₁.lrd]
  lq9 := fun x => by dsimp; rw [e₂.lq9, e₁.lq9]
  lrb := fun x => by dsimp; rw [e₂.lrb, e₁.lrb]
  lrc := fun x => by dsimp; rw [e₂.lrc, e₁.lrc]
  lra := fun x => by dsimp; rw [e₂.lra, e₁.lra]
  kvJ := fun y => by dsimp; rw [e₁.kvJ, e₂.kvJ]
  kvK := fun y => by dsimp; rw [e₁.kvK, e₂.kvK]
  lrq := fun y => by dsimp; rw [e₁.lrq, e₂.lrq]
  lrm := fun y => by dsimp; rw [e₁.lrm, e₂.lrm]
  lro := fun y => by dsimp; rw [e₁.lro, e₂.lro]
  lrp := fun y => by dsimp; rw [e₁.lrp, e₂.lrp]
  lrn := fun y => by dsimp; rw [e₁.lrn, e₂.lrn]
end P2CohTwist
section SurfaceSheafTwist
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
omit [IsAlgClosed C] in
private lemma lri (S : k6J C K) (D : S.toProjModel.gfg)
    {x : K} (hx : x ≠ 0) (m : ℤ) : S.k7P D (x ^ m) = m * S.k7P D x := by
  cases m with
  | ofNat n =>
    change S.k7P D (x ^ (n : ℤ)) = (n : ℤ) * S.k7P D x
    rw [zpow_natCast, lcr S D hx n]
  | negSucc n =>
    rw [zpow_negSucc, lcj S D (x ^ (n + 1)), lcr S D hx (n + 1)]
    change -(((n + 1 : ℕ) : ℤ) * S.k7P D x) = -(↑(n + 1) : ℤ) * S.k7P D x; ring
def lrf {S : k6J C K} (π : ljD S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    lqU (loq π (E + S.k3D g)) (loq π E) := by
  have hfwd : ∀ {U : S.toProjModel.gfg → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.k3D g) D ≤ S.k7P D x) →
      (g * x = 0 ∨ ∀ D, U D → -E D ≤ S.k7P D (g * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.k3E hg] at h1
      rw [lco S D hg hx0]; omega
  have hbwd : ∀ {U : S.toProjModel.gfg → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -E D ≤ S.k7P D x) →
      (g⁻¹ * x = 0 ∨ ∀ D, U D → -(E + S.k3D g) D ≤ S.k7P D (g⁻¹ * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.k3E hg, lco S D (inv_ne_zero hg) hx0, lcj S D g]
      omega
  refine
    { hom :=
        { f0 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r.1 * x.1.val) = lpa π r.1 * (g * x.1.val); ring)) }
          f1 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r.1 * x.1.val) = lpa π r.1 * (g * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r.1 * x.1.val) = lpa π r.1 * (g * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r.1 * x.1.val) = lpa π r.1 * (g * x.1.val); ring)) }
          f02 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r.1 * x.1.val) = lpa π r.1 * (g * x.1.val); ring)) }
          f12 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r.1 * x.1.val) = lpa π r.1 * (g * x.1.val); ring)) }
          lmc :=  { toFun := fun x => ⟨⟨g * x.1.val⟩, by
                      by_cases hx0 : x.1.val = 0
                      · exact Or.inl (by rw [hx0, mul_zero])
                      · right; intro D h0 h1 h2
                        have h := x.2.resolve_left hx0 D h0 h1 h2
                        rw [Finsupp.add_apply, S.k3E hg] at h
                        rw [lco S D hg hx0]; omega⟩,
                    map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                    map_smul' := fun r x => Subtype.ext (loj.ext (by change g * (lpa π r * x.1.val) = lpa π r * (g * x.1.val); ring)) }
          llA := fun _ => rfl, llE := fun _ => rfl, llB := fun _ => rfl
          llH := fun _ => rfl, llF := fun _ => rfl, llI := fun _ => rfl
          lly := fun _ => rfl, llz := fun _ => rfl, llD := fun _ => rfl }
      inv :=
        { f0 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r.1 * x.1.val) = lpa π r.1 * (g⁻¹ * x.1.val); ring)) }
          f1 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r.1 * x.1.val) = lpa π r.1 * (g⁻¹ * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r.1 * x.1.val) = lpa π r.1 * (g⁻¹ * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r.1 * x.1.val) = lpa π r.1 * (g⁻¹ * x.1.val); ring)) }
          f02 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r.1 * x.1.val) = lpa π r.1 * (g⁻¹ * x.1.val); ring)) }
          f12 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r.1 * x.1.val) = lpa π r.1 * (g⁻¹ * x.1.val); ring)) }
          lmc :=  { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, by
                      by_cases hx0 : x.1.val = 0
                      · exact Or.inl (by rw [hx0, mul_zero])
                      · right; intro D h0 h1 h2
                        have h := x.2.resolve_left hx0 D h0 h1 h2
                        rw [Finsupp.add_apply, S.k3E hg, lco S D (inv_ne_zero hg) hx0, lcj S D g]
                        omega⟩,
                    map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                    map_smul' := fun r x => Subtype.ext (loj.ext (by change g⁻¹ * (lpa π r * x.1.val) = lpa π r * (g⁻¹ * x.1.val); ring)) }
          llA := fun _ => rfl, llE := fun _ => rfl, llB := fun _ => rfl
          llH := fun _ => rfl, llF := fun _ => rfl, llI := fun _ => rfl
          lly := fun _ => rfl, llz := fun _ => rfl, llD := fun _ => rfl }
      kvz := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      kvA := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      lrd := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      lq9 := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      lrb := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      lrc := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      lra := fun _ => Subtype.ext (loj.ext (inv_mul_cancel_left₀ hg _))
      kvJ := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))
      kvK := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))
      lrq := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))
      lrm := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))
      lro := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))
      lrp := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))
      lrn := fun _ => Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _)) }
def lrg {S : k6J C K} (π : ljD S)
    (C₀ : S.toProjModel.gfg) (E : S.Div) {g : K} (hg : g ≠ 0) :
    lqU (lpJ π C₀ (E + S.k3D g)) (lpJ π C₀ E) := by
  have heq_sub : E + S.k3D g - Finsupp.single C₀ (1 : ℤ) =
      E - Finsupp.single C₀ (1 : ℤ) + S.k3D g := by abel
  let eG := lrf π E hg
  let eF := lrf π (E - Finsupp.single C₀ (1 : ℤ)) hg
  have hcast : ∀ {U : S.toProjModel.gfg → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.k3D g - Finsupp.single C₀ (1 : ℤ)) D ≤ S.k7P D x) ↔
      (x = 0 ∨ ∀ D, U D → -(E - Finsupp.single C₀ (1 : ℤ) + S.k3D g) D ≤ S.k7P D x) := by
    rw [heq_sub]
  exact lqZ (lqm π (E + S.k3D g) C₀) (lqm π E C₀) eG
    (fun x => ⟨eF.hom.f0 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f1 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f2 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f01 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f02 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.f12 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x => ⟨eF.hom.lmc ⟨x.1, by rw [← heq_sub]; exact x.2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f0 x).1, hcast.mpr (eF.inv.f0 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f1 x).1, hcast.mpr (eF.inv.f1 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f2 x).1, hcast.mpr (eF.inv.f2 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f01 x).1, hcast.mpr (eF.inv.f01 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f02 x).1, hcast.mpr (eF.inv.f02 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.f12 x).1, hcast.mpr (eF.inv.f12 x).2⟩, rfl⟩)
    (fun x => ⟨⟨(eF.inv.lmc x).1, by rw [heq_sub]; exact (eF.inv.lmc x).2⟩, rfl⟩)
def lrz {S : k6J C K} (π : ljD S) (D : S.Div) (m : ℤ) :
    lqU (lry (loq π D) m) (loq π (D + m • π.lka 0)) := by
  have hH0_0 : ∀ D' : S.toProjModel.gfg, π.B 0 ≤ D'.1 → π.lka 0 D' = 0 :=
    fun D' h => (π.lkd 0 D').mpr h
  have hH0_1 : ∀ D' : S.toProjModel.gfg, π.B 1 ≤ D'.1 → π.lka 0 D' = -S.k7P D' π.u := fun D' h => by
    have h1 := congr_arg (fun div : S.Div => div D') (π.lkc 0 1)
    rw [Finsupp.add_apply, (π.lkd 1 D').mpr h,
      S.k3E (div_ne_zero (π.lkI 1) (π.lkI 0))] at h1
    change 0 = π.lka 0 D' + S.k7P D' π.u at h1; omega
  have hH0_2 : ∀ D' : S.toProjModel.gfg, π.B 2 ≤ D'.1 → π.lka 0 D' = -S.k7P D' π.v := fun D' h => by
    have h1 := congr_arg (fun div : S.Div => div D') (π.lkc 0 2)
    rw [Finsupp.add_apply, (π.lkd 2 D').mpr h,
      S.k3E (div_ne_zero (π.lkI 2) (π.lkI 0))] at h1
    change 0 = π.lka 0 D' + S.k7P D' π.v at h1; omega
  have hf0 : ∀ {U : S.toProjModel.gfg → Prop} (_hU : ∀ D', U D' → π.B 0 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -D D' ≤ S.k7P D' x) ↔
      (x = 0 ∨ ∀ D', U D' → -(D + m • π.lka 0) D' ≤ S.k7P D' x) := by
    intro U hU x
    constructor <;> refine fun h => h.imp id fun hx D' hUD' => ?_
    · rw [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero]
      exact hx D' hUD'
    · have := hx D' hUD'
      rwa [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero] at this
  have hf1_fwd : ∀ {U : S.toProjModel.gfg → Prop} (_hU : ∀ D', U D' → π.B 1 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -D D' ≤ S.k7P D' x) →
      (π.u ^ m * x = 0 ∨ ∀ D', U D' → -(D + m • π.lka 0) D' ≤ S.k7P D' (π.u ^ m * x)) := by
    intro U hU x hx
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [lco S D' (zpow_ne_zero m π.lkG) hx0, lri S D' π.lkG m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')]
      linarith
  have hf1_bwd : ∀ {U : S.toProjModel.gfg → Prop} (_hU : ∀ D', U D' → π.B 1 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -(D + m • π.lka 0) D' ≤ S.k7P D' x) →
      (π.u ^ (-m) * x = 0 ∨ ∀ D', U D' → -D D' ≤ S.k7P D' (π.u ^ (-m) * x)) := by
    intro U hU x hx
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')] at h1
      rw [lco S D' (zpow_ne_zero (-m) π.lkG) hx0, lri S D' π.lkG (-m)]
      linarith
  have hf2_fwd : ∀ {x : K},
      (x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -D D' ≤ S.k7P D' x) →
      (π.v ^ m * x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -(D + m • π.lka 0) D' ≤ S.k7P D' (π.v ^ m * x)) := fun {x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [lco S D' (zpow_ne_zero m π.lkH) hx0, lri S D' π.lkH m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD']
      linarith
  have hf2_bwd : ∀ {x : K},
      (x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -(D + m • π.lka 0) D' ≤ S.k7P D' x) →
      (π.v ^ (-m) * x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -D D' ≤ S.k7P D' (π.v ^ (-m) * x)) := fun {x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD'] at h1
      rw [lco S D' (zpow_ne_zero (-m) π.lkH) hx0, lri S D' π.lkH (-m)]
      linarith
  have hu_inv : ∀ z : K, π.u ^ (-m) * (π.u ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.lkG, neg_add_cancel, zpow_zero, one_mul]
  have hu_inv' : ∀ z : K, π.u ^ m * (π.u ^ (-m) * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.lkG, add_neg_cancel, zpow_zero, one_mul]
  have hv_inv : ∀ z : K, π.v ^ (-m) * (π.v ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.lkH, neg_add_cancel, zpow_zero, one_mul]
  have hv_inv' : ∀ z : K, π.v ^ m * (π.v ^ (-m) * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.lkH, add_neg_cancel, zpow_zero, one_mul]
  have huv_eq : lpa π (mon C (-m) m) = π.u ^ (-m) * π.v ^ m := lpl π (-m) m
  refine
    { hom :=
        { f0 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f1 := { toFun := fun x => ⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h => h) x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change π.u ^ m * (lpa π r.1 * x.1.val) = lpa π r.1 * (π.u ^ m * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨π.v ^ m * x.1.val⟩, hf2_fwd x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change π.v ^ m * (lpa π r.1 * x.1.val) = lpa π r.1 * (π.v ^ m * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f02 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f12 := { toFun := fun x => ⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h => h.1) x.2⟩,
                   map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change π.u ^ m * (lpa π r.1 * x.1.val) = lpa π r.1 * (π.u ^ m * x.1.val); ring)) }
          lmc :=  { toFun := fun x => ⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
                      rw [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero]
                      exact h D' h0 h1 h2⟩,
                    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          llA := fun _ => rfl
          llE := fun x => Subtype.ext (loj.ext (by
            change lpa π ((ln4 (C := C) ^ m : (A01 C)ˣ).1 : llb C) * x.1.val = π.u ^ m * x.1.val
            rw [lrJ, lpl, zpow_zero, mul_one]))
          llB := fun _ => rfl
          llH := fun x => Subtype.ext (loj.ext (by
            change lpa π ((loa (C := C) ^ m : (A02 C)ˣ).1 : llb C) * x.1.val = π.v ^ m * x.1.val
            rw [lrK, lpl, zpow_zero, one_mul]))
          llF := fun _ => rfl
          llI := fun x => Subtype.ext (loj.ext (by
            change π.u ^ m * (lpa π ((lod (C := C) ^ m : (A12 C)ˣ).1 : llb C) * x.1.val) = π.v ^ m * x.1.val
            rw [lrL, huv_eq, ← mul_assoc, ← mul_assoc, ← zpow_add₀ π.lkG, add_neg_cancel, zpow_zero, one_mul]))
          lly := fun _ => rfl
          llz := fun _ => rfl
          llD := fun x => Subtype.ext (loj.ext (by
            change lpa π ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) * x.1.val = π.u ^ m * x.1.val
            rw [lrI, lpl, zpow_zero, mul_one])) }
      inv :=
        { f0 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f1 := { toFun := fun x => ⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h => h) x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change π.u ^ (-m) * (lpa π r.1 * x.1.val) = lpa π r.1 * (π.u ^ (-m) * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨π.v ^ (-m) * x.1.val⟩, hf2_bwd x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (loj.ext (by change π.v ^ (-m) * (lpa π r.1 * x.1.val) = lpa π r.1 * (π.v ^ (-m) * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f02 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f12 := { toFun := fun x => ⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h => h.1) x.2⟩,
                   map_add' := fun _ _ => Subtype.ext (loj.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (loj.ext (by change π.u ^ (-m) * (lpa π r.1 * x.1.val) = lpa π r.1 * (π.u ^ (-m) * x.1.val); ring)) }
          lmc :=  { toFun := fun x => ⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
                      have h1' := h D' h0 h1 h2
                      rwa [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero] at h1'⟩,
                    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          llA := fun _ => rfl
          llE := fun x => Subtype.ext (loj.ext (by
            change x.1.val = lpa π ((ln4 (C := C) ^ m : (A01 C)ˣ).1 : llb C) * (π.u ^ (-m) * x.1.val)
            rw [lrJ, lpl, zpow_zero, mul_one, hu_inv']))
          llB := fun _ => rfl
          llH := fun x => Subtype.ext (loj.ext (by
            change x.1.val = lpa π ((loa (C := C) ^ m : (A02 C)ˣ).1 : llb C) * (π.v ^ (-m) * x.1.val)
            rw [lrK, lpl, zpow_zero, one_mul, hv_inv']))
          llF := fun _ => rfl
          llI := fun x => Subtype.ext (loj.ext (by
            change π.u ^ (-m) * x.1.val = lpa π ((lod (C := C) ^ m : (A12 C)ˣ).1 : llb C) * (π.v ^ (-m) * x.1.val)
            rw [lrL, huv_eq, mul_assoc (π.u ^ (-m)), ← mul_assoc (π.v ^ m),
              ← zpow_add₀ π.lkH, add_neg_cancel, zpow_zero, one_mul]))
          lly := fun _ => rfl
          llz := fun _ => rfl
          llD := fun x => Subtype.ext (loj.ext (by
            change x.1.val = lpa π ((ln5 (C := C) ^ m : (llb C)ˣ) : llb C) * (π.u ^ (-m) * x.1.val)
            rw [lrI, lpl, zpow_zero, mul_one, hu_inv'])) }
      kvz := fun _ => rfl
      kvA := fun _ => Subtype.ext (loj.ext (hu_inv _))
      lrd := fun _ => Subtype.ext (loj.ext (hv_inv _))
      lq9 := fun _ => rfl
      lrb := fun _ => rfl
      lrc := fun _ => Subtype.ext (loj.ext (hu_inv _))
      lra := fun _ => rfl
      kvJ := fun _ => rfl
      kvK := fun _ => Subtype.ext (loj.ext (hu_inv' _))
      lrq := fun _ => Subtype.ext (loj.ext (hv_inv' _))
      lrm := fun _ => rfl
      lro := fun _ => rfl
      lrp := fun _ => Subtype.ext (loj.ext (hu_inv' _))
      lrn := fun _ => rfl }
def lrB {S : k6J C K} (π : ljD S)
    (C₀ : S.toProjModel.gfg) (D : S.Div) (m : ℤ) :
    lqU (lry (lpJ π C₀ D) m) (lpJ π C₀ (D + m • π.lka 0)) := by
  have heq : D - Finsupp.single C₀ 1 + m • π.lka 0 =
      D + m • π.lka 0 - Finsupp.single C₀ 1 := by abel
  let eG := lrz π D m
  let eF := lrz π (D - Finsupp.single C₀ 1) m
  have h1 : lqU (lry (lpJ π C₀ D) m) (lqb (lrG (lqm π D C₀) m)) :=
    lrE (lqm π D C₀) m
  have h2 : lqU (lqb (lrG (lqm π D C₀) m))
      (lpJ π C₀ (D + m • π.lka 0)) :=
    lqZ (lrG (lqm π D C₀) m) (lqm π (D + m • π.lka 0) C₀) eG
      (fun x => ⟨⟨(eF.hom.f0 x).1, by rw [← heq]; exact (eF.hom.f0 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f1 x).1, by rw [← heq]; exact (eF.hom.f1 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f2 x).1, by rw [← heq]; exact (eF.hom.f2 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f01 x).1, by rw [← heq]; exact (eF.hom.f01 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f02 x).1, by rw [← heq]; exact (eF.hom.f02 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.f12 x).1, by rw [← heq]; exact (eF.hom.f12 x).2⟩, rfl⟩)
      (fun x => ⟨⟨(eF.hom.lmc x).1, by rw [← heq]; exact (eF.hom.lmc x).2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f0 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f1 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f2 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f01 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f02 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.f12 ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
      (fun x => ⟨eF.inv.lmc ⟨x.1, by rw [heq]; exact x.2⟩, rfl⟩)
  exact h1.trans h2
theorem lq6 {S : k6J C K} (π : ljD S) (D : S.Div) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Subsingleton (llo.H1 (loq π (D + (m : ℤ) • π.lka 0))) ∧
      Subsingleton (llo.H2 (loq π (D + (m : ℤ) • π.lka 0))) := by
  obtain ⟨m₁, hm₁⟩ := lq4 (loq π D)
  obtain ⟨m₂, hm₂⟩ := lq5 (loq π D)
  refine ⟨(max m₁ m₂).toNat, fun m hm => ?_⟩
  have hmZ1 : m₁ ≤ (m : ℤ) := le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  have hmZ2 : m₂ ≤ (m : ℤ) := le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  let e := lrz π D (m : ℤ)
  exact ⟨e.lqS.toEquiv.subsingleton_congr.mp (hm₁ (m : ℤ) hmZ1),
    e.lqT.toEquiv.subsingleton_congr.mp (hm₂ (m : ℤ) hmZ2)⟩
theorem lq7 {S : k6J C K} (π : ljD S)
    (C₀ : S.toProjModel.gfg) (D : S.Div) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Subsingleton (llo.H1 (lpJ π C₀ (D + (m : ℤ) • π.lka 0))) ∧
      Subsingleton (llo.H2 (lpJ π C₀ (D + (m : ℤ) • π.lka 0))) := by
  obtain ⟨m₁, hm₁⟩ := lq4 (lpJ π C₀ D)
  obtain ⟨m₂, hm₂⟩ := lq5 (lpJ π C₀ D)
  refine ⟨(max m₁ m₂).toNat, fun m hm => ?_⟩
  have hmZ1 : m₁ ≤ (m : ℤ) := le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  have hmZ2 : m₂ ≤ (m : ℤ) := le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  let e := lrB π C₀ D (m : ℤ)
  exact ⟨e.lqS.toEquiv.subsingleton_congr.mp (hm₁ (m : ℤ) hmZ1),
    e.lqT.toEquiv.subsingleton_congr.mp (hm₂ (m : ℤ) hmZ2)⟩
theorem lq3 {S : k6J C K} (π : ljD S) (D : S.Div) :
    ∃ k₀ : ℕ, ∀ m : ℕ, k₀ ≤ m →
      ∃ (N : ℕ) (t : Fin N → lov S (D + (m : ℤ) • π.lka 0)),
        ∀ (a : Fin 3) (x : K), lpS π a (D + (m : ℤ) • π.lka 0) x →
          ∃ c : Fin N → π.P a, x = ∑ i, (c i).1 * (t i).1 := by
  obtain ⟨k₀, hk₀⟩ := lq2 (loq π D)
  refine ⟨k₀, fun m hm => ?_⟩
  obtain ⟨N, s, hspan0, hspan1, hspan2⟩ := hk₀ m hm
  let E := D + (m : ℤ) • π.lka 0
  let e := lrz π D (m : ℤ)
  let sE : Fin N → llo.H0 (loq π E) := fun i => e.lqR (s i)
  let t : Fin N → lov S E := fun i => loi π E (sE i)
  have ht_chart0 : ∀ i, ((sE i).1.1).1.val = (t i).1 := fun _ => rfl
  have ht_chart1 : ∀ i, ((sE i).1.2.1).1.val = (t i).1 := fun i => by
    have hker := LinearMap.mem_ker.mp (sE i).2
    exact sub_eq_zero.mp (congr_arg (fun z : (loq π E).M01 => z.1.val) (congr_arg Prod.fst hker))
  have ht_chart2 : ∀ i, ((sE i).1.2.2).1.val = (t i).1 := fun i => by
    have hker := LinearMap.mem_ker.mp (sE i).2
    exact sub_eq_zero.mp (congr_arg (fun z : (loq π E).M02 => z.1.val) (congr_arg (fun p => p.2.1) hker))
  refine ⟨N, t, fun a x hx => ?_⟩
  fin_cases a
  · let y : (loq π E).M0 := ⟨⟨x⟩, hx⟩
    have hy_mem : e.inv.f0 y ∈ Submodule.span (A0 C) (Set.range fun i => (s i).1.1) := by rw [hspan0]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    refine ⟨fun i => loV π (c i), ?_⟩
    have hEq := congr_arg (fun z : (loq π E).M0 => z.1.val) (by
      calc y = e.hom.f0 (e.inv.f0 y) := (e.kvJ y).symm
        _ = e.hom.f0 (∑ i : Fin N, c i • (s i).1.1) := by
            rw [← hc, Finsupp.sum_fintype c (fun i a => a • (s i).1.1) (fun _ => zero_smul _ _)]
        _ = ∑ i : Fin N, c i • (sE i).1.1 := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    change x = _ at hEq
    rw [hEq]
    have hval_sum : ∀ T : Finset (Fin N),
        ((∑ i ∈ T, c i • (sE i).1.1 : (loq π E).M0)).1.val =
          ∑ i ∈ T, (loV π (c i)).1 * (t i).1 := fun T => by
      induction T using Finset.induction_on with
      | empty => simp; rfl
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.1).1.val + (∑ j ∈ T, c j • (sE j).1.1 : (loq π E).M0).1.val = _
        rw [ih]; congr 1
    exact hval_sum Finset.univ
  · let y : (loq π E).M1 := ⟨⟨x⟩, hx⟩
    have hy_mem : e.inv.f1 y ∈ Submodule.span (A1 C) (Set.range fun i => (s i).1.2.1) := by rw [hspan1]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    refine ⟨fun i => loW π (c i), ?_⟩
    have hEq := congr_arg (fun z : (loq π E).M1 => z.1.val) (by
      calc y = e.hom.f1 (e.inv.f1 y) := (e.kvK y).symm
        _ = e.hom.f1 (∑ i : Fin N, c i • (s i).1.2.1) := by
            rw [← hc, Finsupp.sum_fintype c (fun i a => a • (s i).1.2.1) (fun _ => zero_smul _ _)]
        _ = ∑ i : Fin N, c i • (sE i).1.2.1 := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    change x = _ at hEq
    rw [hEq]
    have hval_sum : ∀ T : Finset (Fin N),
        ((∑ i ∈ T, c i • (sE i).1.2.1 : (loq π E).M1)).1.val =
          ∑ i ∈ T, (loW π (c i)).1 * (t i).1 := fun T => by
      induction T using Finset.induction_on with
      | empty => simp; rfl
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.2.1).1.val + (∑ j ∈ T, c j • (sE j).1.2.1 : (loq π E).M1).1.val = _
        rw [ih]; congr 1
        change lpa π (c i).1 * ((sE i).1.2.1).1.val = (loW π (c i)).1 * (t i).1
        rw [ht_chart1]; rfl
    exact hval_sum Finset.univ
  · let y : (loq π E).M2 := ⟨⟨x⟩, hx⟩
    have hy_mem : e.inv.f2 y ∈ Submodule.span (A2 C) (Set.range fun i => (s i).1.2.2) := by rw [hspan2]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain ⟨c, hc⟩ := hy_mem
    refine ⟨fun i => loY π (c i), ?_⟩
    have hEq := congr_arg (fun z : (loq π E).M2 => z.1.val) (by
      calc y = e.hom.f2 (e.inv.f2 y) := (e.lrq y).symm
        _ = e.hom.f2 (∑ i : Fin N, c i • (s i).1.2.2) := by
            rw [← hc, Finsupp.sum_fintype c (fun i a => a • (s i).1.2.2) (fun _ => zero_smul _ _)]
        _ = ∑ i : Fin N, c i • (sE i).1.2.2 := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    change x = _ at hEq
    rw [hEq]
    have hval_sum : ∀ T : Finset (Fin N),
        ((∑ i ∈ T, c i • (sE i).1.2.2 : (loq π E).M2)).1.val =
          ∑ i ∈ T, (loY π (c i)).1 * (t i).1 := fun T => by
      induction T using Finset.induction_on with
      | empty => simp; rfl
      | insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.2.2).1.val + (∑ j ∈ T, c j • (sE j).1.2.2 : (loq π E).M2).1.val = _
        rw [ih]; congr 1
        change lpa π (c i).1 * ((sE i).1.2.2).1.val = (loY π (c i)).1 * (t i).1
        rw [ht_chart2]; rfl
    exact hval_sum Finset.univ
end SurfaceSheafTwist
section SmoothCurveQSheaf
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
def lrk (S : k6J C K) (E : S.toProjModel.gfg)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    (D : S.Div) : ge2.Divisor C (IsLocalRing.ResidueField E.1) :=
  ∑ D' ∈ D.support,
    if h : D' = E then 0
    else ∑ P ∈ (lap S h).toFinset.attach,
      Finsupp.single (e ⟨P.1, ((lap S h).mem_toFinset.mp P.2).2⟩)
        (D D' * (laJ S P.1 D' E : ℤ))
lemma lrl (S : k6J C K) (E : S.toProjModel.gfg)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    {D : S.Div} (hnotE : E ∉ D.support) (P : { P : S.toProjModel.k6E // P.k7O E }) :
    lrk S E e D (e P) = ∑ D' ∈ D.support, D D' * (laJ S P.1 D' E : ℤ) := by
  unfold lrk
  change (Finsupp.applyAddHom (e P)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun D' hD' => ?_
  have hne : D' ≠ E := fun hEq => hnotE (hEq ▸ hD')
  rw [dite_eq_right hne, map_sum]
  by_cases hPD' : P.1.k7O D'
  · have hPmem : P.1 ∈ (lap S hne).toFinset :=
      (lap S hne).mem_toFinset.mpr ⟨hPD', P.2⟩
    rw [Finset.sum_eq_single ⟨P.1, hPmem⟩
      (fun Q _ hQne => by
        change Finsupp.single (e ⟨Q.1, _⟩) _ (e P) = 0
        rw [Finsupp.single_eq_of_ne]
        intro hEq
        have hQeq : Q.1 = P.1 := congr_arg (fun z : { x : S.toProjModel.k6E // x.k7O E } => z.1) (e.injective hEq).symm
        exact hQne (Subtype.ext hQeq))
      (fun h => absurd (Finset.mem_attach _ _) h)]
    change Finsupp.single (e P) (D D' * (laJ S P.1 D' E : ℤ)) (e P) = _
    rw [Finsupp.single_eq_same]
  · rw [laP S P.1 hPD' E, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun Q _ => ?_
    change Finsupp.single (e ⟨Q.1, _⟩) _ (e P) = 0
    rw [Finsupp.single_eq_of_ne]
    intro hEq
    have hQeq : Q.1 = P.1 := congr_arg Subtype.val (e.injective hEq).symm
    exact hPD' (hQeq ▸ ((lap S hne).mem_toFinset.mp Q.2).1)
private lemma lq0 (F L : Type*) [Field F] [Field L]
    [Algebra (RatFunc F) L] [Algebra F L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (ge2.k1y F) L]
    [IsScalarTower (ge2.k1y F) (RatFunc F) L]
    [IsScalarTower F (ge2.k1y F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    {ι : Type*} (s : Finset ι) (f : ι → ge2.Divisor F L) :
    ge2.Divisor.deg F L (∑ i ∈ s, f i) = ∑ i ∈ s, ge2.Divisor.deg F L (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ge2.Divisor.deg_zero F L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ge2.Divisor.deg_add, ih]
private lemma lrj (F L : Type*) [Field F] [Field L]
    [Algebra (RatFunc F) L] [Algebra F L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (ge2.k1y F) L]
    [IsScalarTower (ge2.k1y F) (RatFunc F) L]
    [IsScalarTower F (ge2.k1y F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (v : ge2.Place F L) {x : L} (hx : x ≠ 0) (k : ℤ) :
    ge2.Place.ord F L v (x ^ k) = k * ge2.Place.ord F L v x := by
  have hnat : ∀ n : ℕ, ge2.Place.ord F L v (x ^ n) = (n : ℤ) * ge2.Place.ord F L v x := fun n => by
    induction n with
    | zero => rw [pow_zero, ge2.Place.ord_one]; simp
    | succ m ih =>
      rw [pow_succ, ge2.Place.ord_mul F L v (pow_ne_zero m hx) hx, ih]
      push_cast; ring
  cases k with
  | ofNat n =>
    change ge2.Place.ord F L v (x ^ (n : ℤ)) = (n : ℤ) * ge2.Place.ord F L v x
    rw [zpow_natCast, hnat n]
  | negSucc n =>
    rw [zpow_negSucc, ge2.Place.ord_inv F L v (pow_ne_zero (n + 1) hx), hnat (n + 1)]
    change -(((n + 1 : ℕ) : ℤ) * ge2.Place.ord F L v x) = -(↑(n + 1) : ℤ) * ge2.Place.ord F L v x; ring
lemma lq1 (S : k6J C K) (E : S.toProjModel.gfg)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    {D : S.Div} (hnotE : E ∉ D.support) :
    ge2.Divisor.deg C (IsLocalRing.ResidueField E.1) (lrk S E e D) =
      inter S D (Finsupp.single E 1) := by
  unfold lrk
  rw [lq0 C (IsLocalRing.ResidueField E.1)]
  have hRHS : inter S D (Finsupp.single E 1) = ∑ D' ∈ D.support, D D' * (la1 S D' E : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single D]
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun D' hD' => ?_
    have hne : D' ≠ E := fun hEq => hnotE (hEq ▸ hD')
    rw [show Finsupp.single D' (D D') = D D' • Finsupp.single D' (1 : ℤ) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      laE S D' E, la8 S hne]; ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun D' hD' => ?_
  have hne : D' ≠ E := fun hEq => hnotE (hEq ▸ hD')
  rw [dite_eq_right hne, lq0 C (IsLocalRing.ResidueField E.1)]
  have hsum_att : (∑ P ∈ (lap S hne).toFinset.attach,
      ge2.Divisor.deg C (IsLocalRing.ResidueField E.1)
        (Finsupp.single (e ⟨P.1, ((lap S hne).mem_toFinset.mp P.2).2⟩)
          (D D' * (laJ S P.1 D' E : ℤ)))) =
      ∑ P ∈ (lap S hne).toFinset, D D' * (laJ S P D' E : ℤ) := by
    rw [← Finset.sum_attach (lap S hne).toFinset]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [ge2.Divisor.k1Y,
      ge2.Place.k1T C (IsLocalRing.ResidueField E.1), Nat.cast_one, mul_one]
  rw [hsum_att, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 1; unfold la1; rw [dite_eq_right hne]
omit [IsAlgClosed C] in
private lemma lrh (S : k6J C K) (E : S.toProjModel.gfg)
    {x : K} (hx : x ≠ 0) :
    0 < S.k7P E x ↔ ∃ h : x ∈ E.1, IsLocalRing.residue E.1 ⟨x, h⟩ = 0 := by
  constructor
  · intro hpos
    have h := (k67 E.1 hx).mp hpos
    exact ⟨h.1, Ideal.Quotient.eq_zero_iff_mem.mpr h.2⟩
  · rintro ⟨hm, hres⟩
    exact (k67 E.1 hx).mpr ⟨hm, Ideal.Quotient.eq_zero_iff_mem.mp hres⟩
private lemma lrs (S : k6J C K) (E : S.toProjModel.gfg)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.k6E // P.k7O E }) (a : P.1.1),
      a ≠ 0 → S.k7P E a.1 = 0 →
        (k4t.k4H P.1.1 a (kZy S P.1 E) : ℤ) =
          ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D : S.Div} (hnotE : E ∉ D.support)
    (P : { P : S.toProjModel.k6E // P.k7O E }) :
    ∃ hmem : lqr S P.1 D ∈ E.1,
      IsLocalRing.residue E.1 ⟨lqr S P.1 D, hmem⟩ ≠ 0 ∧
      ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
        (IsLocalRing.residue E.1 ⟨lqr S P.1 D, hmem⟩) = -lrk S E e D (e P) := by
  have hDE0 : D E = 0 := Finsupp.notMem_support_iff.mp hnotE
  have hld0 := lqs S P.1 D
  have hordE0 : S.k7P E (lqr S P.1 D) = 0 := by rw [lqz S P.1 D E P.2, hDE0, neg_zero]
  have hmem : lqr S P.1 D ∈ E.1 := (lpy S E hld0).mp hordE0.ge
  have hne : IsLocalRing.residue E.1 ⟨lqr S P.1 D, hmem⟩ ≠ 0 := fun h0 => by
    have hpos : 0 < S.k7P E (lqr S P.1 D) :=
      (lrh S E hld0).mpr ⟨hmem, h0⟩
    omega
  refine ⟨hmem, hne, ?_⟩
  rw [lrl S E e hnotE P]
  have hprod_ord : ∀ T : Finset S.toProjModel.gfg, E ∉ T →
      ∃ (hm : (∏ D' ∈ T, (kZy S P.1 D').1 ^ (-D D')) ∈ E.1),
        IsLocalRing.residue E.1 ⟨∏ D' ∈ T, (kZy S P.1 D').1 ^ (-D D'), hm⟩ ≠ 0 ∧
        ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
          (IsLocalRing.residue E.1 ⟨∏ D' ∈ T, (kZy S P.1 D').1 ^ (-D D'), hm⟩) =
          ∑ D' ∈ T, (-D D') * (laJ S P.1 D' E : ℤ) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨E.1.one_mem, by change IsLocalRing.residue E.1 1 ≠ 0; rw [map_one]; exact one_ne_zero, ?_⟩
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact ge2.Place.ord_one C (IsLocalRing.ResidueField E.1) (e P)
    | insert D' T hD'T ih =>
      intro hEn
      have hD'E : D' ≠ E := fun hEq => hEn (hEq ▸ Finset.mem_insert_self _ _)
      obtain ⟨hmT, hresT, hordT⟩ := ih (fun h => hEn (Finset.mem_insert_of_mem h))
      have hloc_ord0 : S.k7P E (kZy S P.1 D').1 = 0 := k8F S P.1 P.2 hD'E
      have hloc_ne0 := k8A S P.1 D'
      have hpow_ne0 : (kZy S P.1 D').1 ^ (-D D') ≠ 0 := zpow_ne_zero _ hloc_ne0
      have hpow_ord0 : S.k7P E ((kZy S P.1 D').1 ^ (-D D')) = 0 := by
        rw [lri S E hloc_ne0 (-D D'), hloc_ord0, mul_zero]
      have hmPow : (kZy S P.1 D').1 ^ (-D D') ∈ E.1 := (lpy S E hpow_ne0).mp hpow_ord0.ge
      have hresLoc_ne0 : IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1, P.2 (kZy S P.1 D').2⟩ ≠ 0 := fun h0 => by
        have hpos := (lrh S E hloc_ne0).mpr ⟨P.2 (kZy S P.1 D').2, h0⟩
        omega
      have hresPow_gen : ∀ (k : ℤ) (hk : (kZy S P.1 D').1 ^ k ∈ E.1),
          IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1 ^ k, hk⟩ =
            (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1, P.2 (kZy S P.1 D').2⟩) ^ k := fun k => by
        cases k with
        | ofNat n =>
          intro hk
          have heq : (⟨(kZy S P.1 D').1 ^ (Int.ofNat n), hk⟩ : E.1) =
              ⟨(kZy S P.1 D').1, P.2 (kZy S P.1 D').2⟩ ^ n :=
            Subtype.ext (by change (kZy S P.1 D').1 ^ (n : ℤ) = _; rw [zpow_natCast, Subalgebra.coe_pow])
          rw [heq, map_pow]
          exact (zpow_natCast _ n).symm
        | negSucc n =>
          intro hk
          rw [show (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1, P.2 (kZy S P.1 D').2⟩) ^ Int.negSucc n =
              ((IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1, P.2 (kZy S P.1 D').2⟩) ^ (n + 1))⁻¹ from
            zpow_negSucc _ n]
          apply mul_right_cancel₀ (pow_ne_zero (n + 1) hresLoc_ne0)
          rw [inv_mul_cancel₀ (pow_ne_zero (n + 1) hresLoc_ne0), ← map_pow, ← map_mul]
          have h1 : (⟨(kZy S P.1 D').1 ^ Int.negSucc n, hk⟩ : E.1) *
              ⟨(kZy S P.1 D').1, P.2 (kZy S P.1 D').2⟩ ^ (n + 1) = 1 := by
            apply Subtype.ext; change (kZy S P.1 D').1 ^ Int.negSucc n * (kZy S P.1 D').1 ^ (n + 1) = 1
            rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hloc_ne0)]
          rw [h1, map_one]
      have hresPow_eq := hresPow_gen (-D D') hmPow
      have hresPow_ne0 : IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1 ^ (-D D'), hmPow⟩ ≠ 0 := by
        rw [hresPow_eq]; exact zpow_ne_zero _ hresLoc_ne0
      have hmIns : (∏ x ∈ insert D' T, (kZy S P.1 x).1 ^ (-D x)) ∈ E.1 := by
        rw [Finset.prod_insert hD'T]; exact E.1.mul_mem hmPow hmT
      have hresIns : IsLocalRing.residue E.1 ⟨∏ x ∈ insert D' T, (kZy S P.1 x).1 ^ (-D x), hmIns⟩ =
          IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1 ^ (-D D'), hmPow⟩ *
          IsLocalRing.residue E.1 ⟨∏ x ∈ T, (kZy S P.1 x).1 ^ (-D x), hmT⟩ := by
        rw [← map_mul]; congr 1; apply Subtype.ext; exact Finset.prod_insert hD'T
      refine ⟨hmIns, by rw [hresIns]; exact mul_ne_zero hresPow_ne0 hresT, ?_⟩
      rw [hresIns, ge2.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hresPow_ne0 hresT,
        hordT, hresPow_eq, lrj C (IsLocalRing.ResidueField E.1) (e P) hresLoc_ne0 (-D D'),
        ← he_len P (kZy S P.1 D') (k8x S P.1 D') hloc_ord0, Finset.sum_insert hD'T]
      rfl
  obtain ⟨hm, _, hord⟩ := hprod_ord D.support hnotE
  have hEq : (⟨lqr S P.1 D, hmem⟩ : E.1) = ⟨∏ D' ∈ D.support, (kZy S P.1 D').1 ^ (-D D'), hm⟩ := rfl
  rw [hEq, hord, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun D' _ => by ring
private lemma lrt (S : k6J C K)
    (E : S.toProjModel.gfg) (hsmooth : lcC S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.k6E // P.k7O E }) (a : P.1.1),
      a ≠ 0 → S.k7P E a.1 = 0 →
        (k4t.k4H P.1.1 a (kZy S P.1 E) : ℤ) =
          ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    (P : { P : S.toProjModel.k6E // P.k7O E }) (g : IsLocalRing.ResidueField E.1)
    (hg : g = 0 ∨ 0 ≤ ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g) :
    ∃ r : P.1.1, IsLocalRing.residue E.1 ⟨r.1, P.2 r.2⟩ = g := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨0, map_zero _⟩
  · have hord_nn : 0 ≤ ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g := hg.resolve_left hg0
    obtain ⟨hdom, hdvr, φ, hφ_inj, hφ_mk, dIw, _⟩ := lc3 S E P.1 P.2 (hsmooth P.1 P.2)
    let I_P : Ideal P.1.1 := Ideal.span ({kZy S P.1 E} : Set P.1.1)
    let A_P := P.1.1 ⧸ I_P
    let : Algebra A_P (IsLocalRing.ResidueField E.1) := φ.toRingHom.toAlgebra
    have : IsFractionRing A_P (IsLocalRing.ResidueField E.1) := dIw
    obtain ⟨a, b, hb_nzd, hgab⟩ := IsFractionRing.div_surjective (A := A_P) g
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
    have ha0 : a ≠ 0 := fun h0 => hg0 (by rw [← hgab, h0, map_zero, zero_div])
    have hba_or : b ∣ a ∨ a ∣ b := by
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A_P
      obtain ⟨na, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
      obtain ⟨nb, ub, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      by_cases hle : nb ≤ na
      · left; refine ⟨(ua : A_P) * (ub⁻¹ : A_Pˣ) * ϖ ^ (na - nb), ?_⟩
        have : (ub : A_P) * ϖ ^ nb * ((ua : A_P) * (ub⁻¹ : A_Pˣ) * ϖ ^ (na - nb)) =
            ((ub : A_P) * (ub⁻¹ : A_Pˣ)) * (ua : A_P) * (ϖ ^ nb * ϖ ^ (na - nb)) := by ring
        rw [this, Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le hle]
      · right; refine ⟨(ub : A_P) * (ua⁻¹ : A_Pˣ) * ϖ ^ (nb - na), ?_⟩
        have : (ua : A_P) * ϖ ^ na * ((ub : A_P) * (ua⁻¹ : A_Pˣ) * ϖ ^ (nb - na)) =
            ((ua : A_P) * (ua⁻¹ : A_Pˣ)) * (ub : A_P) * (ϖ ^ na * ϖ ^ (nb - na)) := by ring
        rw [this, Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
    rcases hba_or with ⟨c, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨r, ?_⟩
      rw [← hφ_mk r, ← hgab, map_mul]
      have hφb0 : algebraMap A_P (IsLocalRing.ResidueField E.1) b ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hb0
      exact (mul_div_cancel_left₀ _ hφb0).symm
    · by_cases ht_u : IsUnit t
      · obtain ⟨u, rfl⟩ := ht_u
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : A_Pˣ).1
        refine ⟨r, ?_⟩
        rw [← hφ_mk r, hr, ← hgab, map_mul]
        have hφa0 : φ a ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr ha0
        have hφu0 : φ (u : A_P) ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr u.ne_zero
        change φ (u⁻¹ : A_Pˣ).1 = φ a / (φ a * φ (u : A_P))
        rw [div_mul_eq_div_div, div_self hφa0, one_div]
        apply mul_right_cancel₀ hφu0
        rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hφu0]
      · exfalso
        obtain ⟨rt, rfl⟩ := Ideal.Quotient.mk_surjective t
        have ht0 : Ideal.Quotient.mk I_P rt ≠ 0 := fun h0 => hb0 (by rw [h0, mul_zero])
        have hrt_ordE0 : S.k7P E rt.1 = 0 := by
          have hrt_notI : rt ∉ I_P := fun h => ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
          have hrt0 : rt.1 ≠ 0 := fun h0 => hrt_notI (by rw [show rt = 0 from Subtype.ext h0]; exact I_P.zero_mem)
          have hnn := (lpy S E hrt0).mpr (P.2 rt.2)
          have hnotpos : ¬ (0 < S.k7P E rt.1) := fun hpos => hrt_notI (by
            dsimp only [I_P]
            rw [← k8z S P.1 E P.2]; exact ((k67 E.1 hrt0).mp hpos).2)
          omega
        have hrt_ne0 : rt ≠ 0 := fun h0 => ht0 (by rw [h0, map_zero])
        have hrt_m : rt ∈ maximalIdeal P.1.1 := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu; exact ht_u (hu.map (Ideal.Quotient.mk I_P))
        have hlen_pos : 1 ≤ k4t.k4H P.1.1 rt (kZy S P.1 E) := by
          have hspan_le : Ideal.span ({rt, kZy S P.1 E} : Set P.1.1) ≤ maximalIdeal P.1.1 := by
            rw [Ideal.span_le]; rintro z (rfl | rfl)
            · exact hrt_m
            · exact IsLocalRing.le_maximalIdeal (k8z S P.1 E P.2 ▸
                (k8H S P.1 E P.2).1).ne_top (Ideal.subset_span rfl)
          have hnt : Nontrivial (P.1.1 ⧸ Ideal.span ({rt, kZy S P.1 E} : Set P.1.1)) :=
            Ideal.Quotient.nontrivial_iff.mpr fun htop =>
              (IsLocalRing.maximalIdeal.isMaximal P.1.1).ne_top (eq_top_iff.mpr (htop ▸ hspan_le))
          have hfin : Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, kZy S P.1 E} : Set P.1.1)) ≠ ⊤ :=
            k4t.k4G hrt_ne0 (by
              intro p hp hp_ht ⟨hrt_p, hu_p⟩
              have hI_le : I_P ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hu_p
              let qE : Ideal P.1.1 := (maximalIdeal E.1).comap (Subalgebra.inclusion P.2).toRingHom
              have hqE_info := k8H S P.1 E P.2
              have : qE.IsPrime := hqE_info.1
              have hqE_eq_I : qE = I_P := k8z S P.1 E P.2
              have hp_lt : p < maximalIdeal P.1.1 :=
                lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top)
                  ((k4s.k4A p).mp hp_ht).2
              have hq_eq : qE = p := k4s.k4v hqE_info.2.1 hp_lt (hqE_eq_I ▸ hI_le)
              have hrt_I : rt ∈ I_P := hqE_eq_I ▸ hq_eq.symm ▸ hrt_p
              exact ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr hrt_I))
          have hposE : 0 < Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, kZy S P.1 E} : Set P.1.1)) :=
            Module.length_pos_iff.mpr hnt
          by_contra h0; push Not at h0
          unfold k4t.k4H at h0
          have hzero : Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, kZy S P.1 E} : Set P.1.1)) = 0 := by
            rw [← ENat.natCast_toNat hfin, Nat.lt_one_iff.mp h0]; rfl
          exact (ne_of_gt hposE) hzero
        have hφa0 : algebraMap A_P (IsLocalRing.ResidueField E.1) a ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr ha0
        have hφt0 : algebraMap A_P (IsLocalRing.ResidueField E.1) (Ideal.Quotient.mk I_P rt) ≠ 0 :=
          (map_ne_zero_iff φ hφ_inj).mpr ht0
        have hg_inv : g = (IsLocalRing.residue E.1 ⟨rt.1, P.2 rt.2⟩)⁻¹ := by
          rw [← hgab, map_mul, div_mul_eq_div_div, div_self hφa0, one_div, ← hφ_mk rt]; rfl
        have hord_t : 1 ≤ ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨rt.1, P.2 rt.2⟩) := by
          rw [← he_len P rt hrt_ne0 hrt_ordE0]; exact_mod_cast hlen_pos
        rw [hg_inv, ge2.Place.ord_inv C (IsLocalRing.ResidueField E.1) (e P)
          (by rw [← hφ_mk rt]; exact hφt0)] at hord_nn
        omega
private lemma lrr {S : k6J C K} (π : ljD S)
    (E : S.toProjModel.gfg) (hsmooth : lcC S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.k6E // P.k7O E }) (a : P.1.1),
      a ≠ 0 → S.k7P E a.1 = 0 →
        (k4t.k4H P.1.1 a (kZy S P.1 E) : ℤ) =
          ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D : S.Div} (hnotE : E ∉ D.support)
    (f : ge2.k3Y C (IsLocalRing.ResidueField E.1) (lrk S E e D))
    (a : Fin 3) (hBa : π.B a ≤ E.1) :
    ∃ (x : K) (_ : lpS π a D x) (hxE : x ∈ E.1),
      IsLocalRing.residue E.1 ⟨x, hxE⟩ = f.1 := by
  have hDE0 : D E = 0 := Finsupp.notMem_support_iff.mp hnotE
  have hmemE : ∀ x : K, lpS π a D x → x ∈ E.1 := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact E.1.zero_mem
    · exact (lpy S E hx0).mp (by have := hx.resolve_left hx0 E hBa; rwa [hDE0, neg_zero] at this)
  let I_a : Ideal (π.B a) :=
    { carrier := {b : π.B a | ∃ (x : K) (hx : lpS π a D x),
        IsLocalRing.residue E.1 ⟨x, hmemE x hx⟩ = IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ * f.1}
      add_mem' := by
        rintro b₁ b₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        refine ⟨x₁ + x₂, lpT π a D hx₁ hx₂, ?_⟩
        have hadd1 : IsLocalRing.residue E.1 ⟨x₁ + x₂, hmemE (x₁ + x₂) (lpT π a D hx₁ hx₂)⟩ =
            IsLocalRing.residue E.1 ⟨x₁, hmemE x₁ hx₁⟩ + IsLocalRing.residue E.1 ⟨x₂, hmemE x₂ hx₂⟩ := by
          change IsLocalRing.residue E.1 ((⟨x₁, hmemE x₁ hx₁⟩ : E.1) + ⟨x₂, hmemE x₂ hx₂⟩) = _
          exact map_add (IsLocalRing.residue E.1) _ _
        have hadd2 : IsLocalRing.residue E.1 ⟨(b₁ + b₂).1, hBa (b₁ + b₂).2⟩ =
            IsLocalRing.residue E.1 ⟨b₁.1, hBa b₁.2⟩ + IsLocalRing.residue E.1 ⟨b₂.1, hBa b₂.2⟩ := by
          change IsLocalRing.residue E.1 ((⟨b₁.1, hBa b₁.2⟩ : E.1) + ⟨b₂.1, hBa b₂.2⟩) = _
          exact map_add (IsLocalRing.residue E.1) _ _
        rw [hadd1, h₁, h₂, hadd2, add_mul]
      zero_mem' := ⟨0, Or.inl rfl, by
        change IsLocalRing.residue E.1 0 = IsLocalRing.residue E.1 0 * f.1; simp⟩
      smul_mem' := by
        rintro r b ⟨x, hx, h⟩
        refine ⟨r.1 * x, lpU π a D r hx, ?_⟩
        have hm1 : IsLocalRing.residue E.1 ⟨r.1 * x, hmemE (r.1 * x) (lpU π a D r hx)⟩ =
            IsLocalRing.residue E.1 ⟨r.1, hBa r.2⟩ * IsLocalRing.residue E.1 ⟨x, hmemE x hx⟩ := by
          change IsLocalRing.residue E.1 ((⟨r.1, hBa r.2⟩ : E.1) * ⟨x, hmemE x hx⟩) = _
          exact map_mul (IsLocalRing.residue E.1) _ _
        have hm2 : IsLocalRing.residue E.1 ⟨(r * b).1, hBa (r * b).2⟩ =
            IsLocalRing.residue E.1 ⟨r.1, hBa r.2⟩ * IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ := by
          change IsLocalRing.residue E.1 ((⟨r.1, hBa r.2⟩ : E.1) * ⟨b.1, hBa b.2⟩) = _
          exact map_mul (IsLocalRing.residue E.1) _ _
        rw [hm1, h, smul_eq_mul, hm2, mul_assoc] }
  have hIa_top : I_a = ⊤ := by
    by_contra hne_top
    obtain ⟨m, hm_max, hI_le⟩ := Ideal.exists_le_maximal I_a hne_top
    obtain ⟨P, hP_loc⟩ := π.ljJ a m hm_max
    have hBaP : π.B a ≤ P.1 := hP_loc.symm ▸ fun z hz => k7z _ m hz
    have hm_eq : m = (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom := by
      apply hm_max.eq_of_le (lqq π a P hBaP).1.ne_top
      intro z hz
      change (⟨z.1, hBaP z.2⟩ : P.1) ∈ maximalIdeal P.1
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hnu := (k7L (π.B a) m z).mp hz
      apply hnu; obtain ⟨u, hu'⟩ := hu
      exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (P.1)ˣ).1.1, hP_loc ▸ (u⁻¹ : (P.1)ˣ).1.2⟩, Subtype.ext (by
        have h1 := congr_arg Subtype.val u.mul_inv
        have h2 : u.1.1 = z.1 := congr_arg Subtype.val hu'
        change z.1 * (u⁻¹ : (P.1)ˣ).1.1 = 1; rw [← h2]; exact h1)⟩
    let q_E : Ideal (π.B a) := (maximalIdeal E.1).comap (Subalgebra.inclusion hBa).toRingHom
    have hqE_le_I : q_E ≤ I_a := fun b hb => ⟨0, Or.inl rfl, by
      have hb0 : IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
      rw [hb0, zero_mul]; exact map_zero _⟩
    have hqE_le : q_E ≤ m := le_trans hqE_le_I hI_le
    have hPE : P.k7O E := by
      obtain ⟨_, _, hEloc⟩ := lpp π a E hBa
      change P.1 ≤ E.1; rw [hP_loc, hEloc]
      rintro z ⟨r, s, hs, rfl⟩; exact ⟨r, s, fun hq => hs (hqE_le hq), rfl⟩
    let P' : { P : S.toProjModel.k6E // P.k7O E } := ⟨P, hPE⟩
    obtain ⟨hld_E, hld_res_ne0, hld_ord⟩ := lrs S E e he_len hnotE P'
    let g : IsLocalRing.ResidueField E.1 := f.1 / IsLocalRing.residue E.1 ⟨lqr S P D, hld_E⟩
    have hg_ord : g = 0 ∨ 0 ≤ ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P') g := by
      by_cases hf0 : f.1 = 0
      · exact Or.inl (by simp [g, hf0])
      · right
        have hle := (ge2.Place.k4j C (IsLocalRing.ResidueField E.1) (e P') hf0 _).mp (f.2 (e P'))
        dsimp only [g]
        rw [ge2.Place.ord_div C (IsLocalRing.ResidueField E.1) (e P') hf0 hld_res_ne0, hld_ord]; omega
    obtain ⟨r, hr_res⟩ := lrt S E hsmooth e he_len P' g hg_ord
    let y : K := r.1 * lqr S P D
    have hy_P : y = 0 ∨ ∀ D', P.k7O D' → -D D' ≤ S.k7P D' y := by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right; intro D' hPD'
        have hr0 : r.1 ≠ 0 := left_ne_zero_of_mul hy0
        rw [lco S D' hr0 (lqs S P D), lqz S P D D' hPD']
        have hnn := (lpy S D' hr0).mpr (hPD' r.2); omega
    obtain ⟨u, hu_notm, hu_sect⟩ := lqi π a P hBaP D y hy_P
    have hu_Ia : u ∈ I_a := by
      refine ⟨u.1 * y, hu_sect, ?_⟩
      have heq : (⟨u.1 * y, hmemE (u.1 * y) hu_sect⟩ : E.1) =
          ⟨u.1, hBa u.2⟩ * (⟨r.1, hPE r.2⟩ * ⟨lqr S P D, hld_E⟩) := Subtype.ext rfl
      rw [heq, map_mul, map_mul, hr_res, div_mul_cancel₀ _ hld_res_ne0]
    exact hu_notm (show u ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le hu_Ia)
  have h1_Ia : (1 : π.B a) ∈ I_a := hIa_top ▸ Submodule.mem_top
  obtain ⟨x, hx, hres⟩ := h1_Ia
  refine ⟨x, hx, hmemE x hx, ?_⟩
  rw [hres]; change IsLocalRing.residue E.1 1 * f.1 = f.1; rw [map_one, one_mul]
lemma lqQ {S : k6J C K} (π : ljD S)
    (E : S.toProjModel.gfg) (hsmooth : lcC S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (e : { P : S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
    (he_len : ∀ (P : { P : S.toProjModel.k6E // P.k7O E }) (a : P.1.1),
      a ≠ 0 → S.k7P E a.1 = 0 →
        (k4t.k4H P.1.1 a (kZy S P.1 E) : ℤ) =
          ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D : S.Div} (hnotE : E ∉ D.support) :
    ∃ Φ : llo.H0 (lpJ π E D) ≃ₗ[C] ge2.k3Y C (IsLocalRing.ResidueField E.1) (lrk S E e D),
      ∀ (g : lov S D),
        (Φ (llo.lk7 (lqc (lqm π D E)) ((loi π D).symm g))).1 =
          IsLocalRing.residue E.1 ⟨g.1, by
            by_cases hg0 : g.1 = 0
            · rw [hg0]; exact E.1.zero_mem
            · exact (lpy S E hg0).mp (by
                have h := (lpt.mp g.2).resolve_left hg0 E
                rwa [Finsupp.notMem_support_iff.mp hnotE, neg_zero] at h)⟩ := by
  have hDE0 : D E = 0 := Finsupp.notMem_support_iff.mp hnotE
  have hmemE : ∀ (a : Fin 3) (hBa : π.B a ≤ E.1) (x : K), lpS π a D x → x ∈ E.1 := fun a hBa x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact E.1.zero_mem
    · exact (lpy S E hx0).mp (by have := hx.resolve_left hx0 E hBa; rwa [hDE0, neg_zero] at this)
  have hres0_iff : ∀ (a : Fin 3) (hBa : π.B a ≤ E.1) (x : K) (hx : lpS π a D x),
      IsLocalRing.residue E.1 ⟨x, hmemE a hBa x hx⟩ = 0 ↔
        lpS π a (D - Finsupp.single E 1) x := fun a hBa x hx => by
    constructor
    · intro h0
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right; intro D' hBa'
        by_cases hEq : D' = E
        · subst hEq
          have hpos : 0 < S.k7P D' x := (lrh S D' hx0).mpr ⟨hmemE a hBa x hx, h0⟩
          rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0]; omega
        · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hEq, sub_zero]
          exact hx.resolve_left hx0 D' hBa'
    · intro hx'
      by_cases hx0 : x = 0
      · have : (⟨x, hmemE a hBa x hx⟩ : E.1) = 0 := Subtype.ext hx0; rw [this, map_zero]
      · have h1 := hx'.resolve_left hx0 E hBa
        rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0] at h1
        exact ((lrh S E hx0).mp (by omega)).2
  have hres_smul : ∀ (c : C) (x : K) (hx : x ∈ E.1) (hcx : algebraMap C K c * x ∈ E.1),
      IsLocalRing.residue E.1 ⟨algebraMap C K c * x, hcx⟩ = c • IsLocalRing.residue E.1 ⟨x, hx⟩ := fun c x hx hcx => by
    have hmul : (⟨algebraMap C K c * x, hcx⟩ : E.1) = algebraMap C E.1 c * ⟨x, hx⟩ := Subtype.ext rfl
    rw [hmul, map_mul, Algebra.smul_def]; rfl
  let mkRes0 (hBa : π.B 0 ≤ E.1) : (lpJ π E D).M0 →ₗ[C] IsLocalRing.ResidueField E.1 :=
    Submodule.liftQ ((LinearMap.range (lqm π D E).f0).restrictScalars C)
      { toFun := fun x => IsLocalRing.residue E.1 ⟨x.1.val, hmemE 0 hBa x.1.val x.2⟩
        map_add' := fun _ _ => by rw [← map_add]; rfl
        map_smul' := fun c x => hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact (hres0_iff 0 hBa y.1.val ((lqm π D E).f0 y).2).mpr y.2)
  let mkRes1 (hBa : π.B 1 ≤ E.1) : (lpJ π E D).M1 →ₗ[C] IsLocalRing.ResidueField E.1 :=
    Submodule.liftQ ((LinearMap.range (lqm π D E).f1).restrictScalars C)
      { toFun := fun x => IsLocalRing.residue E.1 ⟨x.1.val, hmemE 1 hBa x.1.val x.2⟩
        map_add' := fun _ _ => by rw [← map_add]; rfl
        map_smul' := fun c x => hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact (hres0_iff 1 hBa y.1.val ((lqm π D E).f1 y).2).mpr y.2)
  let mkRes2 (hBa : π.B 2 ≤ E.1) : (lpJ π E D).M2 →ₗ[C] IsLocalRing.ResidueField E.1 :=
    Submodule.liftQ ((LinearMap.range (lqm π D E).f2).restrictScalars C)
      { toFun := fun x => IsLocalRing.residue E.1 ⟨x.1.val, hmemE 2 hBa x.1.val x.2⟩
        map_add' := fun _ _ => by rw [← map_add]; rfl
        map_smul' := fun c x => hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; exact (hres0_iff 2 hBa y.1.val ((lqm π D E).f2 y).2).mpr y.2)
  have hagree_aux : ∀ (x y : K) (hx : x ∈ E.1) (hy : y ∈ E.1)
      (hd : x - y = 0 ∨ -(D - Finsupp.single E (1 : ℤ)) E ≤ S.k7P E (x - y)),
      IsLocalRing.residue E.1 ⟨y, hy⟩ = IsLocalRing.residue E.1 ⟨x, hx⟩ := fun x y hx hy hd => by
    have hsub0 : IsLocalRing.residue E.1 ⟨x - y, E.1.sub_mem hx hy⟩ = 0 := by
      rcases hd with h0 | hord
      · have : (⟨x - y, E.1.sub_mem hx hy⟩ : E.1) = 0 := Subtype.ext h0; rw [this, map_zero]
      · by_cases hxy0 : x - y = 0
        · have : (⟨x - y, E.1.sub_mem hx hy⟩ : E.1) = 0 := Subtype.ext hxy0; rw [this, map_zero]
        · rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0] at hord
          exact ((lrh S E hxy0).mp (by omega)).2
    have hsub_map : IsLocalRing.residue E.1 ⟨x, hx⟩ - IsLocalRing.residue E.1 ⟨y, hy⟩ = 0 := by
      rw [← map_sub]; exact hsub0
    exact (sub_eq_zero.mp hsub_map).symm
  have hagree01 : ∀ (h0 : π.B 0 ≤ E.1) (h1 : π.B 1 ≤ E.1) (s : llo.H0 (lpJ π E D)),
      mkRes0 h0 s.1.1 = mkRes1 h1 s.1.2.1 := fun h0 h1 s => by
    obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective _ s.1.1
    obtain ⟨x1, hx1⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
    have hker := sub_eq_zero.mp (congr_arg Prod.fst (LinearMap.mem_ker.mp s.2))
    rw [← hx0, ← hx1] at hker ⊢
    change Submodule.Quotient.mk ((loq π D).lnC x1) = Submodule.Quotient.mk ((loq π D).lnz x0) at hker
    rw [Submodule.Quotient.eq] at hker
    obtain ⟨y, hy⟩ := hker
    have hdiff : x1.1.val - x0.1.val = y.1.val := (congr_arg (fun z : (loq π D).M01 => z.1.val) hy).symm
    exact hagree_aux x1.1.val x0.1.val _ _ (y.2.imp (fun h => hdiff.trans h) (fun h => hdiff ▸ h E ⟨h0, h1⟩))
  have hagree02 : ∀ (h0 : π.B 0 ≤ E.1) (h2 : π.B 2 ≤ E.1) (s : llo.H0 (lpJ π E D)),
      mkRes0 h0 s.1.1 = mkRes2 h2 s.1.2.2 := fun h0 h2 s => by
    obtain ⟨x0, hx0⟩ := Submodule.Quotient.mk_surjective _ s.1.1
    obtain ⟨x2, hx2⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
    have hker := sub_eq_zero.mp (congr_arg (fun p => p.2.1) (LinearMap.mem_ker.mp s.2))
    rw [← hx0, ← hx2] at hker ⊢
    change Submodule.Quotient.mk ((loq π D).lnE x2) = Submodule.Quotient.mk ((loq π D).lnA x0) at hker
    rw [Submodule.Quotient.eq] at hker
    obtain ⟨y, hy⟩ := hker
    have hdiff : x2.1.val - x0.1.val = y.1.val := (congr_arg (fun z : (loq π D).M02 => z.1.val) hy).symm
    exact hagree_aux x2.1.val x0.1.val _ _ (y.2.imp (fun h => hdiff.trans h) (fun h => hdiff ▸ h E ⟨h0, h2⟩))
  have hagree12 : ∀ (h1 : π.B 1 ≤ E.1) (h2 : π.B 2 ≤ E.1) (s : llo.H0 (lpJ π E D)),
      mkRes1 h1 s.1.2.1 = mkRes2 h2 s.1.2.2 := fun h1 h2 s => by
    obtain ⟨x1, hx1⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
    obtain ⟨x2, hx2⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
    have hker := sub_eq_zero.mp (congr_arg (fun p => p.2.2) (LinearMap.mem_ker.mp s.2))
    rw [← hx1, ← hx2] at hker ⊢
    change Submodule.Quotient.mk ((loq π D).lnF x2) = Submodule.Quotient.mk ((loq π D).lnD x1) at hker
    rw [Submodule.Quotient.eq] at hker
    obtain ⟨y, hy⟩ := hker
    have hdiff : x2.1.val - x1.1.val = y.1.val := (congr_arg (fun z : (loq π D).M12 => z.1.val) hy).symm
    exact hagree_aux x2.1.val x1.1.val _ _ (y.2.imp (fun h => hdiff.trans h) (fun h => hdiff ▸ h E ⟨h1, h2⟩))
  have hcovE : π.B 0 ≤ E.1 ∨ π.B 1 ≤ E.1 ∨ π.B 2 ≤ E.1 := by
    obtain ⟨a, ha⟩ := π.ljN E
    match a, ha with
    | 0, ha => exact Or.inl ha
    | 1, ha => exact Or.inr (Or.inl ha)
    | 2, ha => exact Or.inr (Or.inr ha)
  let proj0 : llo.H0 (lpJ π E D) →ₗ[C] (lpJ π E D).M0 :=
    { toFun := fun s => s.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let proj1 : llo.H0 (lpJ π E D) →ₗ[C] (lpJ π E D).M1 :=
    { toFun := fun s => s.1.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let proj2 : llo.H0 (lpJ π E D) →ₗ[C] (lpJ π E D).M2 :=
    { toFun := fun s => s.1.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let toL : llo.H0 (lpJ π E D) →ₗ[C] IsLocalRing.ResidueField E.1 :=
    if h0 : π.B 0 ≤ E.1 then (mkRes0 h0).comp proj0
    else if h1 : π.B 1 ≤ E.1 then (mkRes1 h1).comp proj1
    else (mkRes2 ((hcovE.resolve_left h0).resolve_left h1)).comp proj2
  have htoL0 : ∀ (h0 : π.B 0 ≤ E.1) (s : llo.H0 (lpJ π E D)), toL s = mkRes0 h0 s.1.1 := fun h0 s => by
    dsimp only [toL]; rw [dite_eq_left h0]; rfl
  have htoL1 : ∀ (h1 : π.B 1 ≤ E.1) (s : llo.H0 (lpJ π E D)), toL s = mkRes1 h1 s.1.2.1 := fun h1 s => by
    dsimp only [toL]; split_ifs with h0
    · exact hagree01 h0 h1 s
    · rfl
  have htoL2 : ∀ (h2 : π.B 2 ≤ E.1) (s : llo.H0 (lpJ π E D)), toL s = mkRes2 h2 s.1.2.2 := fun h2 s => by
    dsimp only [toL]; split_ifs with h0 h1
    · exact hagree02 h0 h2 s
    · exact hagree12 h1 h2 s
    · rfl
  have htoL_mem : ∀ s : llo.H0 (lpJ π E D),
      toL s ∈ ge2.k3Y C (IsLocalRing.ResidueField E.1) (lrk S E e D) := by
    intro s v
    let P := e.symm v
    have heP : e P = v := e.apply_symm_apply v
    rw [← heP]
    by_cases hf0 : toL s = 0
    · rw [hf0, map_zero]; exact zero_le
    · rw [ge2.Place.k4j C (IsLocalRing.ResidueField E.1) (e P) hf0]
      obtain ⟨a, hBaP⟩ := π.ljM P.1
      have hBaE : π.B a ≤ E.1 := le_trans hBaP P.2
      have hex_x : ∃ (x : K) (hx : lpS π a D x),
          toL s = IsLocalRing.residue E.1 ⟨x, hmemE a hBaE x hx⟩ := by
        fin_cases a
        · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.1
          exact ⟨x.1.val, x.2, by rw [htoL0 hBaE s, ← hx]; rfl⟩
        · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
          exact ⟨x.1.val, x.2, by rw [htoL1 hBaE s, ← hx]; rfl⟩
        · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
          exact ⟨x.1.val, x.2, by rw [htoL2 hBaE s, ← hx]; rfl⟩
      obtain ⟨x, hx, hres_x⟩ := hex_x
      have hq_memP : x / lqr S P.1 D ∈ P.1.1 := lqg π a P.1 hBaP D hx
      let qP : P.1.1 := ⟨x / lqr S P.1 D, hq_memP⟩
      obtain ⟨hld_E, hld_res_ne0, hld_ord⟩ := lrs S E e he_len hnotE P
      have hx_eq_mul : (⟨x, hmemE a hBaE x hx⟩ : E.1) = ⟨qP.1, P.2 qP.2⟩ * ⟨lqr S P.1 D, hld_E⟩ :=
        Subtype.ext (div_mul_cancel₀ x (lqs S P.1 D)).symm
      have hres_mul : toL s = IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩ *
          IsLocalRing.residue E.1 ⟨lqr S P.1 D, hld_E⟩ := by
        rw [hres_x, hx_eq_mul, map_mul]
      have hq_res_ne0 : IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩ ≠ 0 := fun h0 =>
        hf0 (by rw [hres_mul, h0, zero_mul])
      have hq_ne0 : qP ≠ 0 := fun h0 => hq_res_ne0 (by
        have : (⟨qP.1, P.2 qP.2⟩ : E.1) = 0 := Subtype.ext (congr_arg (fun z : P.1.1 => z.1) h0)
        rw [this, map_zero])
      have hq_ordE0 : S.k7P E qP.1 = 0 := by
        have hq0 : qP.1 ≠ 0 := fun h0 => hq_ne0 (Subtype.ext h0)
        have hnn := (lpy S E hq0).mpr (P.2 qP.2)
        have hnotpos : ¬ (0 < S.k7P E qP.1) := fun hpos =>
          hq_res_ne0 ((lrh S E hq0).mp hpos).2
        omega
      have hq_ord_nn : 0 ≤ ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
          (IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩) := by
        rw [← he_len P qP hq_ne0 hq_ordE0]; exact Nat.cast_nonneg _
      rw [hres_mul, ge2.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hq_res_ne0 hld_res_ne0, hld_ord]
      omega
  let toRR : llo.H0 (lpJ π E D) →ₗ[C] ge2.k3Y C (IsLocalRing.ResidueField E.1) (lrk S E e D) :=
    { toFun := fun s => ⟨toL s, htoL_mem s⟩
      map_add' := fun _ _ => Subtype.ext (map_add toL _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul toL _ _) }
  have htoRR_inj : Function.Injective toRR := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have hsL : toL s = 0 := congr_arg Subtype.val hs
    have hkill : ∀ (a : Fin 3) (x : K), ¬ π.B a ≤ E.1 → lpS π a D x →
        lpS π a (D - Finsupp.single E 1) x := fun a x hnot hx =>
      hx.imp id fun h D' hBa' => by
        have hne : D' ≠ E := fun hEq => hnot (hEq ▸ hBa')
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]
        exact h D' hBa'
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.1
      rw [← hx]; change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
      by_cases h0 : π.B 0 ≤ E.1
      · have h0' := htoL0 h0 s; rw [hsL, ← hx] at h0'
        exact ⟨⟨x.1, (hres0_iff 0 h0 x.1.val x.2).mp h0'.symm⟩, rfl⟩
      · exact ⟨⟨x.1, hkill 0 x.1.val h0 x.2⟩, rfl⟩
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.1
      rw [← hx]; change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
      by_cases h1 : π.B 1 ≤ E.1
      · have h1' := htoL1 h1 s; rw [hsL, ← hx] at h1'
        exact ⟨⟨x.1, (hres0_iff 1 h1 x.1.val x.2).mp h1'.symm⟩, rfl⟩
      · exact ⟨⟨x.1, hkill 1 x.1.val h1 x.2⟩, rfl⟩
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ s.1.2.2
      rw [← hx]; change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
      by_cases h2 : π.B 2 ≤ E.1
      · have h2' := htoL2 h2 s; rw [hsL, ← hx] at h2'
        exact ⟨⟨x.1, (hres0_iff 2 h2 x.1.val x.2).mp h2'.symm⟩, rfl⟩
      · exact ⟨⟨x.1, hkill 2 x.1.val h2 x.2⟩, rfl⟩
  have htoRR_surj : Function.Surjective toRR := by
    intro f
    have hchart_lift := fun a hBa => lrr π E hsmooth e he_len hnotE f a hBa
    have hdiff_mem : ∀ {a b : Fin 3} (ha : π.B a ≤ E.1) (hb : π.B b ≤ E.1)
        (xa xb : K) (hxa : lpS π a D xa) (hxb : lpS π b D xb)
        (hra : IsLocalRing.residue E.1 ⟨xa, hmemE a ha xa hxa⟩ = f.1)
        (hrb : IsLocalRing.residue E.1 ⟨xb, hmemE b hb xb hxb⟩ = f.1),
        xb - xa = 0 ∨ ∀ D', (π.B a ≤ D'.1 ∧ π.B b ≤ D'.1) → -(D - Finsupp.single E (1 : ℤ)) D' ≤ S.k7P D' (xb - xa) :=
      fun ha hb xa xb hxa hxb hra hrb => by
        by_cases hd0 : xb - xa = 0
        · exact Or.inl hd0
        · right; intro D' ⟨hDa, hDb⟩
          by_cases hDE : D' = E
          · subst hDE
            have hres_sub : IsLocalRing.residue D'.1 ⟨xb - xa, D'.1.sub_mem (hmemE _ hb xb hxb) (hmemE _ ha xa hxa)⟩ = 0 := by
              have := map_sub (IsLocalRing.residue D'.1) ⟨xb, hmemE _ hb xb hxb⟩ ⟨xa, hmemE _ ha xa hxa⟩
              rw [hrb, hra, sub_self] at this; exact this
            have hpos := (lrh S D' hd0).mpr ⟨_, hres_sub⟩
            rw [Finsupp.sub_apply, Finsupp.single_eq_same, hDE0]; omega
          · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hDE, sub_zero]
            have hordb : xb = 0 ∨ -D D' ≤ S.k7P D' xb := hxb.imp id fun h => h D' hDb
            have horda : xa = 0 ∨ -D D' ≤ S.k7P D' xa := hxa.imp id fun h => h D' hDa
            by_cases hbz : xb = 0
            · rw [hbz, zero_sub, gfo.lcp]; exact horda.resolve_left (by simpa [hbz] using hd0)
            · by_cases haz : xa = 0
              · rw [haz, sub_zero]; exact hordb.resolve_left hbz
              · rw [sub_eq_add_neg]
                exact le_trans (le_min (hordb.resolve_left hbz) (by rw [gfo.lcp]; exact horda.resolve_left haz))
                  (lpv S D' hbz (neg_ne_zero.mpr haz) (by rwa [← sub_eq_add_neg]))
    let q0 : (lpJ π E D).M0 :=
      if h0 : π.B 0 ≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 0 h0).choose⟩, (hchart_lift 0 h0).choose_spec.choose⟩ else 0
    let q1 : (lpJ π E D).M1 :=
      if h1 : π.B 1 ≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 1 h1).choose⟩, (hchart_lift 1 h1).choose_spec.choose⟩ else 0
    let q2 : (lpJ π E D).M2 :=
      if h2 : π.B 2 ≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 2 h2).choose⟩, (hchart_lift 2 h2).choose_spec.choose⟩ else 0
    have hglue : llo.d0 (lpJ π E D) (q0, q1, q2) = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (lpJ π E D).lnC q1 - (lpJ π E D).lnz q0 = 0; rw [sub_eq_zero]
        by_cases h0 : π.B 0 ≤ E.1
        · by_cases h1 : π.B 1 ≤ E.1
          · simp only [q0, q1, h0, h1, ↓reduceDIte]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            rw [Submodule.Quotient.eq]
            exact ⟨⟨⟨(hchart_lift 1 h1).choose - (hchart_lift 0 h0).choose⟩,
              hdiff_mem h0 h1 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 1 h1).choose_spec.choose
                (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
                (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub01 : ∀ q : (lpJ π E D).M01, q = 0 := fun q => by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD1⟩ => ?_⟩, rfl⟩
              have hne : D' ≠ E := fun hEq => h1 (hEq ▸ hD1)
              rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD1⟩
            exact (hsub01 _).trans (hsub01 _).symm
        · have hsub01 : ∀ q : (lpJ π E D).M01, q = 0 := fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD1⟩ => ?_⟩, rfl⟩
            have hne : D' ≠ E := fun hEq => h0 (hEq ▸ hD0)
            rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD1⟩
          exact (hsub01 _).trans (hsub01 _).symm
      · change (lpJ π E D).lnE q2 - (lpJ π E D).lnA q0 = 0; rw [sub_eq_zero]
        by_cases h0 : π.B 0 ≤ E.1
        · by_cases h2 : π.B 2 ≤ E.1
          · simp only [q0, q2, h0, h2, ↓reduceDIte]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            rw [Submodule.Quotient.eq]
            exact ⟨⟨⟨(hchart_lift 2 h2).choose - (hchart_lift 0 h0).choose⟩,
              hdiff_mem h0 h2 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
                (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
                (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub02 : ∀ q : (lpJ π E D).M02, q = 0 := fun q => by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD2⟩ => ?_⟩, rfl⟩
              have hne : D' ≠ E := fun hEq => h2 (hEq ▸ hD2)
              rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD2⟩
            exact (hsub02 _).trans (hsub02 _).symm
        · have hsub02 : ∀ q : (lpJ π E D).M02, q = 0 := fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD2⟩ => ?_⟩, rfl⟩
            have hne : D' ≠ E := fun hEq => h0 (hEq ▸ hD0)
            rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD0, hD2⟩
          exact (hsub02 _).trans (hsub02 _).symm
      · change (lpJ π E D).lnF q2 - (lpJ π E D).lnD q1 = 0; rw [sub_eq_zero]
        by_cases h1 : π.B 1 ≤ E.1
        · by_cases h2 : π.B 2 ≤ E.1
          · simp only [q1, q2, h1, h2, ↓reduceDIte]
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
            rw [Submodule.Quotient.eq]
            exact ⟨⟨⟨(hchart_lift 2 h2).choose - (hchart_lift 1 h1).choose⟩,
              hdiff_mem h1 h2 _ _ (hchart_lift 1 h1).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
                (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
                (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub12 : ∀ q : (lpJ π E D).M12, q = 0 := fun q => by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
              refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD1, hD2⟩ => ?_⟩, rfl⟩
              have hne : D' ≠ E := fun hEq => h2 (hEq ▸ hD2)
              rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD1, hD2⟩
            exact (hsub12 _).trans (hsub12 _).symm
        · have hsub12 : ∀ q : (lpJ π E D).M12, q = 0 := fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x = 0; rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨⟨x.1, x.2.imp id fun h D' ⟨hD1, hD2⟩ => ?_⟩, rfl⟩
            have hne : D' ≠ E := fun hEq => h1 (hEq ▸ hD1)
            rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; exact h D' ⟨hD1, hD2⟩
          exact (hsub12 _).trans (hsub12 _).symm
    refine ⟨⟨(q0, q1, q2), LinearMap.mem_ker.mpr hglue⟩, Subtype.ext ?_⟩
    rcases hcovE with h0 | h1 | h2
    · change toL ⟨(q0, q1, q2), _⟩ = f.1
      rw [htoL0 h0]; simp only [q0, h0, ↓reduceDIte]
      exact (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
    · change toL ⟨(q0, q1, q2), _⟩ = f.1
      rw [htoL1 h1]; simp only [q1, h1, ↓reduceDIte]
      exact (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
    · change toL ⟨(q0, q1, q2), _⟩ = f.1
      rw [htoL2 h2]; simp only [q2, h2, ↓reduceDIte]
      exact (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec
  refine ⟨LinearEquiv.ofBijective toRR ⟨htoRR_inj, htoRR_surj⟩, fun g => ?_⟩
  rcases hcovE with h0 | h1 | h2
  · exact (htoL0 h0 _).trans rfl
  · exact (htoL1 h1 _).trans rfl
  · exact (htoL2 h2 _).trans rfl
theorem lqX {S : k6J C K} (π : ljD S)
    (E : S.toProjModel.gfg) (hsmooth : lcC S E)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)] :
    llo.chi (lpJ π E 0) = 1 - (ge2.k2z C (IsLocalRing.ResidueField E.1) : ℤ) := by
  obtain ⟨e, _, he_len⟩ := lcD.lc4 S E hsmooth
  obtain ⟨a, hBaE⟩ := π.ljN E
  obtain ⟨m₀, hm₀⟩ := lq7 π E 0
  let d : ℤ := inter S (π.lka 0) (Finsupp.single E 1)
  have hd_pos : 0 < d := π.lkg E
  let m : ℕ := max m₀ (2 * ge2.k2z C (IsLocalRing.ResidueField E.1) + 1)
  have hm_ge : m₀ ≤ m := le_max_left _ _
  obtain ⟨hH1_0, hH2_0⟩ := hm₀ m hm_ge
  rw [zero_add] at hH1_0 hH2_0
  have hlin : (m : ℤ) • π.lka a = (m : ℤ) • π.lka 0 +
      S.k3D ((π.y a / π.y 0) ^ m) := by
    have h1 := π.lkc 0 a
    have hpow : S.k3D ((π.y a / π.y 0) ^ m) = (m : ℤ) • S.k3D (π.y a / π.y 0) := by
      ext D'
      rw [S.k3E (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))),
        lcr S D' (div_ne_zero (π.lkI a) (π.lkI 0)) m,
        Finsupp.smul_apply, S.k3E (div_ne_zero (π.lkI a) (π.lkI 0)), smul_eq_mul]
    rw [h1, smul_add, hpow]
  let eShift := lrg π E ((m : ℤ) • π.lka 0) (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0)))
  have hH1_a : Subsingleton (llo.H1 (lpJ π E ((m : ℤ) • π.lka a))) := by
    rw [hlin]; exact eShift.lqS.toEquiv.subsingleton_congr.mpr hH1_0
  have hH2_a : Subsingleton (llo.H2 (lpJ π E ((m : ℤ) • π.lka a))) := by
    rw [hlin]; exact eShift.lqT.toEquiv.subsingleton_congr.mpr hH2_0
  have hnotE : E ∉ ((m : ℤ) • π.lka a).support := by
    rw [Finsupp.notMem_support_iff, Finsupp.smul_apply, (π.lkd a E).mpr hBaE, smul_zero]
  obtain ⟨Φ, _⟩ := lqQ π E hsmooth e he_len hnotE
  let Δ := lrk S E e ((m : ℤ) • π.lka a)
  have hdegΔ : ge2.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ = (m : ℤ) * d := by
    rw [lq1 S E e hnotE, hlin, map_add, LinearMap.add_apply,
      laz S _, add_zero, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have hrr := ge2.k3T C (IsLocalRing.ResidueField E.1) Δ
  have hKsub_neg : ge2.Divisor.deg C (IsLocalRing.ResidueField E.1)
      (ge2.k1G C (IsLocalRing.ResidueField E.1) - Δ) < 0 := by
    rw [ge2.Divisor.k1Z, ge2.k1S C (IsLocalRing.ResidueField E.1), hdegΔ]
    have hm_gt : (2 * ge2.k2z C (IsLocalRing.ResidueField E.1) + 1 : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast le_max_right m₀ _
    nlinarith
  have hrrK0 : ge2.k3V C (IsLocalRing.ResidueField E.1)
      (ge2.k1G C (IsLocalRing.ResidueField E.1) - Δ) = 0 :=
    ge2.k3W C (IsLocalRing.ResidueField E.1) hKsub_neg
  have hfin0 : (Module.finrank C (llo.H0 (lpJ π E ((m : ℤ) • π.lka a))) : ℤ) =
      (m : ℤ) * d + 1 - (ge2.k2z C (IsLocalRing.ResidueField E.1) : ℤ) := by
    rw [Φ.finrank_eq]
    change (ge2.k3V C (IsLocalRing.ResidueField E.1) Δ : ℤ) = _
    rw [hrrK0, hdegΔ] at hrr; omega
  have hchi_a : llo.chi (lpJ π E ((m : ℤ) • π.lka a)) =
      (m : ℤ) * d + 1 - (ge2.k2z C (IsLocalRing.ResidueField E.1) : ℤ) := by
    unfold llo.chi
    rw [Module.finrank_zero_of_subsingleton (M := llo.H1 _),
      Module.finrank_zero_of_subsingleton (M := llo.H2 _), hfin0]; omega
  have hchi_step := lp0 π E 0 ((m : ℤ) • π.lka a)
  rw [zero_add, hlin, map_add, LinearMap.add_apply, laz S _, add_zero,
    map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hchi_step
  rw [← hlin] at hchi_step
  linarith
lemma lrv {S : k6J C K} (π : ljD S)
    {M D : S.Div} (hM : ∀ E : S.Div, Module.finrank C (llo.H2 (loq π E)) ≤ Module.finrank C (lov S (M - E)))
    (hneg : inter S (M - D) (π.lka 0) < 0) :
    Subsingleton (llo.H2 (loq π D)) := by
  have hbot : lov S (M - D) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    by_contra hf0
    have heff : ∀ D', 0 ≤ (M - D + S.k3D f) D' := fun D' => by
      have hord := (lpt.mp hf).resolve_left hf0 D'
      rw [Finsupp.add_apply, S.k3E hf0]; omega
    have hnn := lqI π heff
    rw [map_add, LinearMap.add_apply, laz S f, add_zero] at hnn
    omega
  have hfin0 : Module.finrank C (llo.H2 (loq π D)) = 0 := by
    have hle := hM D; rw [hbot, finrank_bot] at hle; omega
  have : FiniteDimensional C (llo.H2 (loq π D)) := lln.lmn _
  exact Module.finrank_zero_iff.mp hfin0
theorem lqW {S : k6J C K} (π : ljD S)
    (E : S.toProjModel.gfg) (hsmooth : lcC S E)
    (hE2 : inter S (Finsupp.single E 1) (Finsupp.single E 1) = -1)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra C[X] (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
    [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
    (hg0 : ge2.k2z C (IsLocalRing.ResidueField E.1) = 0)
    (D : S.Div) (k : ℕ) (hk : inter S D (Finsupp.single E 1) = (k : ℤ))
    (hH1_base : Subsingleton (llo.H1 (loq π D)))
    (hH2_all : ∀ r : ℕ, r ≤ k → Subsingleton (llo.H2 (loq π (D + (r : ℤ) • Finsupp.single E 1)))) :
    (∀ r : ℕ, r ≤ k → Subsingleton (llo.H1 (loq π (D + (r : ℤ) • Finsupp.single E 1)))) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ k →
      Function.Surjective (llo.lk7 (lqc (lqm π (D + (r : ℤ) • Finsupp.single E 1) E)))) := by
  obtain ⟨e, _, he_len⟩ := lcD.lc4 S E hsmooth
  have hchi0 : llo.chi (lpJ π E 0) = 1 := by
    rw [lqX π E hsmooth, hg0]; simp
  have hH1_Q : ∀ r : ℕ, r ≤ k →
      Subsingleton (llo.H1 (lpJ π E (D + (r : ℤ) • Finsupp.single E 1))) := by
    intro r hr
    let Dr := D + (r : ℤ) • Finsupp.single E 1
    let sesR := lqB (lqm π Dr E)
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M0 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M1 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M2 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M01 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M02 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M12 => w.1) h))
      (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).llc => w.1) h))
    have hH2_Q : Subsingleton (llo.H2 (lpJ π E Dr)) := ⟨fun q₁ q₂ => by
      obtain ⟨a₁, rfl⟩ := llo.H2_π_surj sesR q₁
      obtain ⟨a₂, rfl⟩ := llo.H2_π_surj sesR q₂
      rw [(hH2_all r hr).elim a₁ a₂]⟩
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := gfq.lah S E
    let g : K := ϖ ^ (-Dr E)
    have k8r : g ≠ 0 := zpow_ne_zero _ hϖ0
    have hnotE : E ∉ (Dr + S.k3D g).support := by
      rw [Finsupp.notMem_support_iff, Finsupp.add_apply, S.k3E k8r,
        lri S E hϖ0 (-Dr E), hϖ1]; ring
    let eShift := lrg π E Dr k8r
    obtain ⟨Φ, _⟩ := lqQ π E hsmooth e he_len hnotE
    let Δ := lrk S E e (Dr + S.k3D g)
    have hdegΔ : ge2.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ = (k : ℤ) - (r : ℤ) := by
      rw [lq1 S E e hnotE, map_add, LinearMap.add_apply, laz S g, add_zero]
      dsimp only [Dr]
      rw [map_add, LinearMap.add_apply, hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hE2]; ring
    have hrr := ge2.k3T C (IsLocalRing.ResidueField E.1) Δ
    have hKsub_neg : ge2.Divisor.deg C (IsLocalRing.ResidueField E.1)
        (ge2.k1G C (IsLocalRing.ResidueField E.1) - Δ) < 0 := by
      rw [ge2.Divisor.k1Z, ge2.k1S C (IsLocalRing.ResidueField E.1), hg0, hdegΔ]; omega
    have hrrK0 : ge2.k3V C (IsLocalRing.ResidueField E.1)
        (ge2.k1G C (IsLocalRing.ResidueField E.1) - Δ) = 0 :=
      ge2.k3W C (IsLocalRing.ResidueField E.1) hKsub_neg
    have hh0 : (Module.finrank C (llo.H0 (lpJ π E Dr)) : ℤ) = (k : ℤ) - (r : ℤ) + 1 := by
      rw [← eShift.lqR.finrank_eq, Φ.finrank_eq]
      change (ge2.k3V C (IsLocalRing.ResidueField E.1) Δ : ℤ) = _
      rw [hrrK0, hdegΔ, hg0] at hrr; omega
    have hchi_Dr : llo.chi (lpJ π E Dr) = (k : ℤ) - (r : ℤ) + 1 := by
      have hadd := lp0 π E 0 Dr
      rw [zero_add, hchi0] at hadd
      have hinter : inter S Dr (Finsupp.single E 1) = (k : ℤ) - (r : ℤ) := by
        dsimp only [Dr]
        rw [map_add, LinearMap.add_apply, hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hE2]; ring
      linarith
    have hfin1 : Module.finrank C (llo.H1 (lpJ π E Dr)) = 0 := by
      unfold llo.chi at hchi_Dr
      rw [Module.finrank_zero_of_subsingleton (M := llo.H2 (lpJ π E Dr)), hh0] at hchi_Dr
      omega
    have : FiniteDimensional C (llo.H1 (lpJ π E Dr)) := lln.lml _
    exact Module.finrank_zero_iff.mp hfin1
  have hH1_O : ∀ r : ℕ, r ≤ k →
      Subsingleton (llo.H1 (loq π (D + (r : ℤ) • Finsupp.single E 1))) := by
    intro r; induction r with
    | zero => intro _; simpa using hH1_base
    | succ m ih =>
      intro hmk
      have hm_le : m ≤ k := Nat.le_of_succ_le hmk
      have hprev := ih hm_le
      have hQ := hH1_Q (m + 1) hmk
      let Dsucc := D + ((m + 1 : ℕ) : ℤ) • Finsupp.single E 1
      have hsub_eq : Dsucc - Finsupp.single E 1 = D + (m : ℤ) • Finsupp.single E 1 := by
        dsimp only [Dsucc]; push_cast; rw [add_smul, one_smul]; abel
      let sesM := lqB (lqm π Dsucc E)
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).M0 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).M1 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).M2 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).M01 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).M02 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).M12 => w.1) h))
        (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dsucc).llc => w.1) h))
      refine ⟨fun q₁ q₂ => ?_⟩
      suffices h0 : ∀ q : llo.H1 (loq π Dsucc), q = 0 by rw [h0 q₁, h0 q₂]
      intro q
      have hker : q ∈ LinearMap.ker (llo.lk8 sesM.π) := by
        rw [LinearMap.mem_ker]; exact hQ.elim _ 0
      rw [llo.ll7 sesM] at hker
      obtain ⟨a, rfl⟩ := hker
      have hsub_prev : Subsingleton (llo.H1 (loq π (Dsucc - Finsupp.single E 1))) := by
        rw [hsub_eq]; exact hprev
      rw [hsub_prev.elim a 0, map_zero]
  refine ⟨hH1_O, fun r hr1 hrk => ?_⟩
  let Dr := D + (r : ℤ) • Finsupp.single E 1
  have hsub_eq : Dr - Finsupp.single E 1 = D + ((r - 1 : ℕ) : ℤ) • Finsupp.single E 1 := by
    dsimp only [Dr]
    have h1 : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
    rw [h1, add_smul, one_smul]; abel
  let sesR := lqB (lqm π Dr E)
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M0 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M1 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M2 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M01 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M02 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).M12 => w.1) h))
    (fun _ _ h => Subtype.ext (congr_arg (fun w : (loq π Dr).llc => w.1) h))
  have hprev_sub : Subsingleton (llo.H1 (loq π (Dr - Finsupp.single E 1))) := by
    rw [hsub_eq]; exact hH1_O (r - 1) (by omega)
  intro z
  have hker : z ∈ LinearMap.ker (llo.llO sesR) := by
    rw [LinearMap.mem_ker]; exact hprev_sub.elim _ 0
  rw [llo.ll5 sesR] at hker
  exact hker
end SmoothCurveQSheaf
end
end lqV
