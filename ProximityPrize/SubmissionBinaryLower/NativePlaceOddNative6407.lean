import ProximityPrize.SubmissionBinaryLower.NativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceContent6407
import ProximityPrize.SubmissionBinaryLower.HighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.ProfileTowerMinors6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407ExteriorHasse B6407TerminalResultant B6407ProfileTowerMinors B6407HighThreeProfile
open B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

theorem native_zero_P0_centre {D : KerD45Data} (S : KerD45Syzygy D)
    (zero : S.P0=0) (q r M : E) (Mn : M ≠ 0)
    (q2 : q^2=planeMap (D.gj 2*D.gj 1).derivative)
    (r2 : r^2=planeMap (D.gj 1*D.gj 0).derivative) : r = q*(planeValue S)^2 := by
  let δ := S.p.comp (X^2)
  have dn : planeMap δ ≠ 0 := by
    intro H
    have d : δ = 0 := (IsFractionRing.injective K[X] E) (by simpa using H)
    exact S.hp ((comp_X_sq_eq_zero_iff _).mp d)
  have e := mapped_native_shifted_minor S q r M ((r+q*(planeValue S)^2)/M^2) Mn q2 r2 rfl
  rw [zero, zero_comp, map_zero] at e
  have divz := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (pow_ne_zero 3 dn) (pow_ne_zero 4 Mn)))
  have h := (div_eq_zero_iff.mp divz).resolve_right (pow_ne_zero 2 Mn)
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

theorem native_shifted_wronskians {D : KerD45Data} (p q r liftY : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let h := D.f1.eval liftY
    (p+q*liftY)^2=(D.gj 2*h).derivative ∧ (r+q*liftY^2)^2=(D.gj 1*h).derivative := by
  dsimp only
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  have form : D.f1.eval liftY = a*liftY^4+b*liftY^2+c := by
    rw [D.f1_eq_sum, Fin.sum_univ_three]
    simp [eval_add, eval_mul, eval_C, eval_pow, eval_X, a, b, c]
    ring
  change p^2=(a*c).derivative at p2
  change q^2=(a*b).derivative at q2
  change r^2=(b*c).derivative at r2
  constructor
  · rw [form, add_pow_char _ _ 2, mul_pow, p2, q2]
    have e : a*(a*liftY^4+b*liftY^2+c) = (a*liftY^2)^2+(a*b)*liftY^2+a*c := by ring
    rw [e, derivative_add, derivative_add, derivative_square, derivative_mul (f := a*b),
      derivative_square, mul_zero, add_zero, zero_add]
    ring
  · rw [form, add_pow_char _ _ 2, mul_pow, r2, q2]
    have e : b*(a*liftY^4+b*liftY^2+c) = (a*b)*liftY^4+(b*liftY)^2+b*c := by ring
    rw [e, derivative_add, derivative_add, derivative_square, derivative_mul (f := a*b),
      derivative_fourth, mul_zero, add_zero, add_zero, ← pow_mul liftY]
    ring

/-- The two mixed order lower bounds at original coordinates are consequences
of the actual differentiated free-row contacts, even for a plane with poles. -/
theorem native_mixed_wronskian_contacts {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (small : D.k i ≤ 4) (p q r liftY : K[X]) (flat : liftY.derivative = 0)
    (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i))
    (un : S.R+(S.p.comp (X^2))*liftY ≠ 0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (pn : p+q*liftY ≠ 0) (rn : r+q*liftY^2 ≠ 0) :
    let x := BinaryIRSProfile.domain i
    let ordP := (p+q*liftY).rootMultiplicity x
    let ordR := (r+q*liftY^2).rootMultiplicity x
    let ordV := ord x (planeValue S + planeMap liftY)
    let a := ((D.gj 2).rootMultiplicity x : ℤ)
    let b := ((D.gj 1).rootMultiplicity x : ℤ)
    let c := ((D.f1.eval liftY).rootMultiplicity x : ℤ)
    let k := (D.k i : ℤ)
    min (a+2*k) (c+max 0 (2*k-4)) ≤ 2*(ordP:ℤ)+ordV ∧
      min (b+2*k) (c+max 0 (2*k-2)) ≤ 2*(ordR:ℤ)+ordV := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let δ := S.p.comp (X^2)
  let U := S.R+δ*liftY
  have dn : δ ≠ 0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have dmap : planeMap δ ≠ 0 := fun z => dn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have V : planeValue S+planeMap liftY = planeMap U/planeMap δ := by
    change planeMap S.R/planeMap δ+planeMap liftY = _
    simp only [U,map_add,map_mul]
    field_simp
  obtain ⟨hc,hb,ha⟩ := native_derivative_contacts_of_flat_lift S i small liftY flat lift
  obtain ⟨pSq,rSq⟩ := native_shifted_wronskians p q r liftY p2 q2 r2
  have mixP := mixed_wronskian_contact x (D.gj 2) (D.f1.eval liftY) U δ (p+q*liftY)
    (2*D.k i-4) (2*D.k i) un dn pn pSq ha hc
  have mixR := mixed_wronskian_contact x (D.gj 1) (D.f1.eval liftY) U δ (r+q*liftY^2)
    (2*D.k i-2) (2*D.k i) un dn rn rSq hb hc
  rw [V]
  dsimp only [x,planeMap] at mixP mixR ⊢
  constructor <;> omega

/-- The local 27-fold charge at a native original coordinate. The branch
specific determinant normalization and fibre shape are the remaining inputs. -/
theorem native_original_odd_charge {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0 = 0) (i : I) (site : OddChargeSite) (node : site.isNode = 1)
    (siteContact : site.contact = (D.k i : ℤ)) (bn : D.gj 1 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0) (T rootK : E) (tn : T ≠ 0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (normalize : rootK = planeMap (D.gj 2)*T^2)
    (det : (planeMap p)^2 + planeMap q*planeMap r = (planeMap Ndom)^2*rootK^2)
    (fibre : ∀ yLift : K[X], (X-C (BinaryIRSProfile.domain i))^8 ∣ yLift-C (D.y i) → D.f1.eval yLift ≠ 0 →
      site.fibre ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
        ((D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
        ((D.f1.eval yLift).rootMultiplicity (BinaryIRSProfile.domain i))) :
    let x := BinaryIRSProfile.domain i
    27*(((D.gj 2).rootMultiplicity x : ℤ)%2) ≤
      7*((D.gj 2).rootMultiplicity x : ℤ) + 2*((D.ResY.rootMultiplicity x : ℤ)-site.base) +
        site.allowance := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  have nz (f : K[X]) (hn : f ≠ 0) : planeMap f ≠ 0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have qne := nz q qn
  obtain ⟨mLine, mCoeff, _⟩ := locator_structure
  have mderiv : Ndom.derivative ≠ 0 := by rw [mLine]; exact C_ne_zero.mpr mCoeff
  have mNon : Ndom ≠ 0 := fun e => mderiv (by rw [e, derivative_zero])
  have mr : Ndom.rootMultiplicity x = 1 := by
    have pos := (rootMultiplicity_pos mNon).mpr (locator_root i)
    have le := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom x mderiv
    rw [mLine, rootMultiplicity_C] at le
    change 0 < Ndom.rootMultiplicity x at pos
    omega
  have ordM : ord x (planeMap Ndom) = site.isNode := by rw [ord_algebraMap, mr, Nat.cast_one, node]
  have small : D.k i ≤ 4 := by cases site <;> simp [OddChargeSite.contact] at siteContact <;> omega
  obtain ⟨liftY, yflat, jets, vnon, cnon, pnon, rnon⟩ := exists_flat_quartic_lift x (D.y i)
    (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r)
    (planeValue S) (nz _ D.g2_ne_zero) qne
  let V := planeValue S + planeMap liftY
  let U := S.R+δ*liftY
  let h := D.f1.eval liftY
  let p' := p+q*liftY
  let r' := r+q*liftY^2
  have he : h = a*liftY^4+b*liftY^2+c := by
    unfold h
    rw [D.f1_eq_sum, Fin.sum_univ_three]
    simp [eval_add, eval_mul, eval_C, eval_pow, eval_X, a,b,c]
    ring
  have hn : h ≠ 0 := fun z => cnon (by simpa only [he,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
  have pn' : p' ≠ 0 := fun z => pnon (by simpa only [p',map_add,map_mul,map_zero] using congrArg planeMap z)
  have rn' : r' ≠ 0 := fun z => rnon (by simpa only [r',map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
  have dNon : δ ≠ 0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have Vq : V = planeMap U/planeMap δ := by
    have := nz δ dNon
    change planeMap S.R/planeMap δ+planeMap liftY = _
    simp only [U,map_add,map_mul]
    field_simp
  have Un : U ≠ 0 := fun e => vnon (by change V=0; rw [Vq,e,map_zero,zero_div])
  have pMap : planeMap (a*c).derivative = (planeMap p)^2 := by rw [← p2, map_pow]
  have qMap : planeMap (a*b).derivative = (planeMap q)^2 := by rw [← q2, map_pow]
  have rMap : planeMap (b*c).derivative = (planeMap r)^2 := by rw [← r2, map_pow]
  have centre := native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) (nz _ mNon)
    qMap.symm rMap.symm
  have centre' : planeMap r' = planeMap q*V^2 := by
    simp only [r',V,map_add,map_mul,map_pow, add_pow_char _ _ 2]
    rw [centre]
    ring
  have det' : (planeMap p')^2+planeMap q*planeMap r'=(planeMap Ndom)^2*rootK^2 := by
    simp only [p',r',map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
    linear_combination det + CharTwo.two_eq_zero (R := E)*(planeMap q)^2*(planeMap liftY)^2
  have res := mapped_native_resultant S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom)
    (rootK^2) pMap qMap rMap det
  have res' : planeMap D.ResY = (planeMap a*V^4+planeMap b*V^2+planeMap h)*(planeMap Ndom)^8*rootK^8 := by
    rw [(mapped_native_contact_forms S).1] at res
    simp only [quartic, eval_add, eval_mul, eval_X, eval_C, eval_pow, ← pow_mul] at res
    have shift : planeMap a*V^4+planeMap b*V^2+planeMap h =
        planeMap a*(planeValue S)^4+planeMap b*(planeValue S)^2+planeMap c := by
      rw [he,show V^4=(planeValue S)^4+(planeMap liftY)^4 by
        exact add_pow_char_pow (planeValue S) (planeMap liftY) 2 2,
        show V^2=(planeValue S)^2+(planeMap liftY)^2 from add_pow_char _ _ 2]
      simp only [map_add,map_mul,map_pow]
      linear_combination CharTwo.two_eq_zero (R := E)*(planeMap a*(planeMap liftY)^4+planeMap b*(planeMap liftY)^2)
    rw [shift]
    exact res
  obtain ⟨pS,rS⟩ := native_shifted_wronskians p q r liftY p2 q2 r2
  obtain ⟨cp,cr⟩ := native_mixed_wronskian_contacts S i small p q r liftY yflat jets Un p2 q2 r2 pn' rn'
  have longC := (le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
  have longB := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
  change 2*D.k i-1 ≤ h.rootMultiplicity x at longC
  change 2*D.k i-3 ≤ b.rootMultiplicity x at longB
  have cont := (native_content_valuation D (RingHom.id K) x liftY).2
  simp only [Polynomial.map_id] at cont
  change 5*min (a.rootMultiplicity x) (min (b.rootMultiplicity x)
    ((a*liftY^4+b*liftY^2+c).rootMultiplicity x)) ≤ D.ResY.rootMultiplicity x at cont
  rw [← he] at cont
  have base : site.base ≤ (D.ResY.rootMultiplicity x : ℤ) := by
    have e := (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.pow_dvd_ResY_U0 i)
    change resOrdU0 (D.k i) ≤ D.ResY.rootMultiplicity x at e
    cases site <;> simp [OddChargeSite.base, OddChargeSite.contact, OddChargeSite.isNode] at siteContact node ⊢ <;>
      unfold resOrdU0 at e <;> split_ifs at e <;> omega
  have charge := odd_leading_charge_of_translated_coefficients x site a b h p' q r' D.ResY V T
    (planeMap Ndom) rootK D.g2_ne_zero bn hn pn' qn rn' vnon tn (nz _ mNon) pS q2 rS
    centre' normalize det' res' ordM (by omega) (by simpa only [siteContact] using cp)
    (by simpa only [siteContact] using cr) (by omega) (by omega) (fibre liftY jets hn) base
  cases site <;> simp [OddChargeSite.content, OddChargeSite.isNode] at node charge ⊢ <;> exact charge


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
