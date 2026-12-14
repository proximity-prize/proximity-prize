import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaValue6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNormalize6407

-- Source unit NativePlaceContent6407.lean
section UnitOfNativePlaceContent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407P0Resultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false

local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L]

private theorem common_dvd_mapped_gcd (f : K →+* L) (p q : K[X]) (s : L[X])
    (h₁ : s ∣ p.map f) (h₂ : s ∣ q.map f) : s ∣ (EuclideanDomain.gcd p q).map f := by
  have h := congrArg (Polynomial.map f) (EuclideanDomain.gcd_eq_gcd_ab p q)
  simp only [Polynomial.map_add, Polynomial.map_mul] at h
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

/-- Spatial content is invariant under translation by a polynomial ordinate,
and its fifth power divides the native padded ordinate resultant. -/
theorem native_content_valuation (D : KerD45Data) (f : K →+* L) (x : L) (liftY : L[X]) :
    let a := (D.gj 2).map f
    let b := (D.gj 1).map f
    let c := a*liftY^4+b*liftY^2+(D.gj 0).map f
    let m := min (a.rootMultiplicity x) (min (b.rootMultiplicity x) (c.rootMultiplicity x))
    m ≤ ((spatialContent D).map f).rootMultiplicity x ∧
      5*m ≤ (D.ResY.map f).rootMultiplicity x := by
  dsimp only
  let a := (D.gj 2).map f
  let b := (D.gj 1).map f
  let c := a*liftY^4+b*liftY^2+(D.gj 0).map f
  let m := min (a.rootMultiplicity x) (min (b.rootMultiplicity x) (c.rootMultiplicity x))
  let z := X-C x
  have hA : z^m ∣ a := (pow_dvd_pow z (min_le_left _ _)).trans (pow_rootMultiplicity_dvd a x)
  have hB : z^m ∣ b := (pow_dvd_pow z ((min_le_right _ _).trans (min_le_left _ _))).trans
    (pow_rootMultiplicity_dvd b x)
  have hC : z^m ∣ c := (pow_dvd_pow z ((min_le_right _ _).trans (min_le_right _ _))).trans
    (pow_rootMultiplicity_dvd c x)
  have hC' : z^m ∣ (D.gj 0).map f := by
    have dd := dvd_sub hC (dvd_add (dvd_mul_of_dvd_left hA (liftY^4)) (dvd_mul_of_dvd_left hB (liftY^2)))
    change z^m ∣ _
    simpa only [c, add_sub_cancel_left] using dd
  have hcontent : z^m ∣ (spatialContent D).map f :=
    common_dvd_mapped_gcd f _ _ _ hA (common_dvd_mapped_gcd f _ _ _ hB hC')
  have cn := (Polynomial.map_ne_zero_iff f.injective).mpr (content_ne D)
  have rn := (Polynomial.map_ne_zero_iff f.injective).mpr D.ResY_ne_zero
  have content5 : ((spatialContent D).map f)^5 ∣ D.ResY.map f := by
    simpa only [coe_mapRingHom, Polynomial.map_pow] using
      _root_.map_dvd (mapRingHom f) (content_resultant_dvd D)
  refine ⟨(le_rootMultiplicity_iff cn).mpr hcontent, (le_rootMultiplicity_iff rn).mpr ?_⟩
  rw [mul_comm, pow_mul]
  exact (pow_dvd_pow_of_dvd hcontent _).trans content5


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceContent6407

-- Source unit NativePlaceOddNative6407.lean
section UnitOfNativePlaceOddNative6407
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
end UnitOfNativePlaceOddNative6407

-- Source unit NativePlaceSquareBranch6407.lean
section UnitOfNativePlaceSquareBranch6407
set_option Elab.async false

-- merged module NativePlaceBetaTower6407
section Merged_NativePlaceBetaTower6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant
open B6407ExteriorNative B6407ProfileTowerMinors B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2300000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

/-- The actual zero-P₀ fourth-power companion equation. -/
theorem native_zero_P0_companion {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (gate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (p q r : K[X])
    (pd : p^2=(D.gj 2*D.gj 0).derivative) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (rd : r^2=(D.gj 1*D.gj 0).derivative) :
    ∃ R T rootK : E, R≠0 ∧ rootK≠0 ∧
      (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 ∧
      (∃ gamma : K, gamma^4=Ndom.coeff 1 ∧ rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) ∧
      (planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+planeMap (D.gj 0)) /
        planeMap (D.gj 2)=(planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 ∧
      T^4*(planeMap q)^2=R^4*(rationalOdd (nativeBetaCoefficient D))^2 := by
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  let M := planeMap Ndom
  let f := nativeBetaCoefficient D
  let O := rationalOdd f
  let v := planeValue S
  let lam := planeMap (C (Ndom.coeff 1))
  have nz (P : K[X]) (Pn : P≠0) : planeMap P≠0 :=
    fun z => Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have an : a≠0 := nz _ D.g2_ne_zero
  have Mn₀ : M≠0 := nz _ (fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega)
  obtain ⟨R,T,form⟩ := native_fourth_normal_form_of_profile S gate
  obtain ⟨gamma,gamma4,line⟩ := native_normalized_plane_fourth S p q pd qd R T form
  let rootK := a*(planeMap (C gamma)*R)^2
  have line' : planeMap q*v+planeMap p=M*rootK := by
    dsimp only [M,rootK,a,v]
    rw [← mul_assoc]
    exact line
  have Qd : (planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative := by rw [← map_pow,qd]
  have Pd : (planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative := by rw [← map_pow,pd]
  have Rd : (planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative := by rw [← map_pow,rd]
  have centre : planeMap r=planeMap q*v^2 := native_zero_P0_centre S p0 (planeMap q) (planeMap r) M Mn₀ Qd Rd
  have det : (planeMap p)^2+planeMap q*planeMap r=M^2*rootK^2 := by
    calc
      _ = (planeMap q*v+planeMap p)^2 := by rw [centre,add_pow_char _ _ 2]; ring
      _ = _ := by rw [line',mul_pow]
  have kn : rootK≠0 := by
    have h := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) M (rootK^2) Pd Qd Rd det.symm
    have dd : planeMap (S.p.comp (X^2))≠0 := nz _ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
    have q₂ : planeMap (S.Q2.comp (X^2))≠0 := nz _ (fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
    intro z
    simp only [z,zero_pow (by decide : 2≠0),mul_zero] at h
    exact mul_ne_zero (pow_ne_zero 2 dd) q₂ h.symm
  have Rn : R≠0 := fun h => kn (by simp [rootK,h])
  have pForm : a*b=M*f := by
    have mn : planeMap Ndom≠0 := Mn₀
    unfold a b M f nativeBetaCoefficient
    rw [map_mul]
    field_simp [mn]
  have qForm : (planeMap q)^2=lam*f+M*O^2 := by
    rw [Qd,← rationalDerivative_algebraMap,map_mul]
    change rationalDerivative (a*b)=_
    rw [pForm,rationalDerivative_mul,rationalDerivative_algebraMap]
    unfold M lam
    rw [locator_structure.1]
    rfl
  have wr : a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0 := by
    simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
      (polynomial_wronskian_relation (D.gj 2) (D.gj 1) (D.gj 0) p q r pd qd rd)
  have norm : (planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4 := by
    have g : (planeMap (C gamma))^4=lam := by rw [← map_pow,← map_pow,gamma4]
    calc
      _ = M^2*a^2*(planeMap (C gamma))^4*R^4 := by rw [line']; unfold rootK; ring
      _ = _ := by rw [g]; ring
  have form' : (a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4 := by
    rw [(mapped_native_contact_forms S).1] at form
    simpa only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using form
  exact ⟨R,T,rootK,Rn,kn,det,⟨gamma,gamma4,rfl⟩,form',
    zero_P0_companion_fourth a b c (planeMap p) (planeMap q) (planeMap r) v M f O R T lam
      an Mn₀ pForm qForm centre wr norm form'⟩

/-- The native beta quartic identity from the actual plane and determinant. -/
theorem native_beta_quartic_value {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (gate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (p q r d e Mn : K[X]) (qn : q≠0) (dn : d≠0) (en : e≠0)
    (pd : p^2=(D.gj 2*D.gj 0).derivative) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (rd : r^2=(D.gj 1*D.gj 0).derivative) (source : Mn=Ndom*e^8+d^8)
    (oddNe : rationalOdd (nativeBetaCoefficient D)≠0)
    (ratio : planeMap q/rationalOdd (nativeBetaCoefficient D)=(planeMap d/planeMap e)^4) :
    ∃ R T rootK : E, R≠0 ∧ rootK≠0 ∧ T=R*(planeMap e)^2/(planeMap d)^2 ∧
      (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 ∧
      (∃ gamma : K, gamma^4=Ndom.coeff 1 ∧ rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) ∧
      planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
        planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap Mn*R^4/(planeMap d)^8 := by
  have nz (P : K[X]) (Pn : P≠0) : planeMap P≠0 :=
    fun z => Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
  obtain ⟨R,T,rootK,Rn,kn,det,shape,form,companion⟩ := native_zero_P0_companion S p0 gate p q r pd qd rd
  have src : planeMap Mn=planeMap Ndom*(planeMap e)^8+(planeMap d)^8 := by
    simpa only [map_add,map_mul,map_pow] using congrArg planeMap source
  obtain ⟨Tf,constant⟩ := beta_value_of_companion (planeMap (D.gj 2)) (planeMap (D.gj 1))
    (planeMap (D.gj 0)) (planeMap q) (planeValue S) (planeMap Ndom) (planeMap Mn)
    (rationalOdd (nativeBetaCoefficient D)) (planeMap d) (planeMap e) R T
    (nz _ D.g2_ne_zero) (nz _ qn) (nz _ dn) (nz _ en) oddNe companion ratio form src
  exact ⟨R,T,rootK,Rn,kn,Tf,det,shape,constant⟩

/-- Native beta data from one retained syzygy and its actual Wronskians. -/
structure NativeFlatBetaData {D : KerD45Data} (S : KerD45Syzygy D) (p q r : K[X]) where
  odd_ne : rationalOdd (nativeBetaCoefficient D)≠0
  ratioRoot : E
  ratio_sq : ratioRoot^2=planeMap q/rationalOdd (nativeBetaCoefficient D)
  ratio_flat : rationalDerivative ratioRoot=0
  d : K[X]
  e : K[X]
  source : K[X]
  d_ne : d≠0
  e_ne : e≠0
  coprime : IsCoprime d e
  ratio_form : ratioRoot=(planeMap d/planeMap e)^2
  source_form : source=Ndom*e^8+d^8
  source_derivative : source.derivative=C (Ndom.coeff 1)*e^8
  source_squarefree : Squarefree source
  degree_d : d.natDegree=262144+e.natDegree
  degree_source : 8*e.natDegree+1≤source.natDegree
  wronskian_form : planeMap q=(rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4)*(planeMap d)^4
  coefficient_form : planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D=
    (rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4)^2*planeMap source
  degree_wronskian : (q.natDegree : ℤ)=1048576+
    spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4)+4*e.natDegree
  R : E
  T : E
  rootK : E
  R_ne : R≠0
  rootK_ne : rootK≠0
  T_form : T=R*(planeMap e)^2/(planeMap d)^2
  determinant : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2
  rootK_form : ∃ gamma : K, gamma^4=Ndom.coeff 1 ∧ rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
  centre : planeMap r=planeMap q*(planeValue S)^2
  quartic_value : planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap source*R^4/(planeMap d)^8

theorem NativeFlatBetaData.degree_rootK {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r) :
    spatialDegree data.rootK=((D.gj 2).natDegree : ℤ)+2*spatialDegree data.R := by
  obtain ⟨gamma,gc,shape⟩ := data.rootK_form
  have gn : gamma≠0 := fun h => locator_structure.2.1 (by rw [←gc,h,zero_pow (by decide)])
  have nz (P : K[X]) (hn : P≠0) : planeMap P≠0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have g := nz _ (C_ne_zero.mpr gn)
  rw [shape,spatialDegree_mul (nz _ D.g2_ne_zero) (pow_ne_zero 2 (mul_ne_zero g data.R_ne)),
    spatialDegree_pow (mul_ne_zero g data.R_ne),spatialDegree_mul g data.R_ne,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]

theorem NativeFlatBetaData.degree_coefficient_source {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) :
    ((D.gj 2).natDegree : ℤ)+(D.gj 1).natDegree-2097152=
      2*spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)+data.source.natDegree := by
  let f₁ := rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4
  have nz (P : K[X]) (hn : P≠0) : planeMap P≠0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have Mn : planeMap Ndom≠0 := nz _ (fun h => by have n := locator_degree; rw [h,natDegree_zero] at n; omega)
  have ln : Ndom.coeff 1≠0 := locator_structure.2.1
  have sn : data.source≠0 := by
    intro z
    have d := data.source_derivative
    rw [z,derivative_zero] at d
    exact mul_ne_zero (C_ne_zero.mpr ln) (pow_ne_zero 8 data.e_ne) d.symm
  have ab := mul_ne_zero D.g2_ne_zero bn
  have fn : nativeBetaCoefficient D≠0 := div_ne_zero (nz _ ab) Mn
  have f₁n : f₁≠0 := div_ne_zero data.odd_ne (pow_ne_zero 4 (nz _ data.e_ne))
  have e := congrArg spatialDegree data.coefficient_form
  change spatialDegree (planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D)=
    spatialDegree (f₁^2*planeMap data.source) at e
  rw [spatialDegree_mul (nz _ (C_ne_zero.mpr ln)) fn,spatialDegree_mul (pow_ne_zero 2 f₁n) (nz _ sn),
    spatialDegree_pow f₁n,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at e
  unfold nativeBetaCoefficient at e
  rw [spatialDegree_div (nz _ ab) Mn,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,
    locator_degree] at e
  change _=2*spatialDegree f₁+data.source.natDegree
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at e
  exact e

/-- Signed form of the native Table 4B determinant degree link. It allows
the native determinant square root to have a finite pole at a low site. -/
theorem native_rootK_degree_Q2 {D : KerD45Data} (S : KerD45Syzygy D) {p q r : K[X]}
    (rootK : E) (kn : rootK≠0)
    (det : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    2*spatialDegree rootK+2*2097152=((S.p.comp (X^2)).natDegree : ℤ)+S.Q2.natDegree := by
  have nz (P : K[X]) (hn : P≠0) : planeMap P≠0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have Mn : planeMap Ndom≠0 := nz _ (fun h => by have n := locator_degree; rw [h,natDegree_zero] at n; omega)
  have dn : planeMap (S.p.comp (X^2))≠0 := nz _ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have qn : planeMap (S.Q2.comp (X^2))≠0 := nz _ (fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
  have k := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
    (by rw [←map_pow,p2]) (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) det.symm
  have d := congrArg spatialDegree k
  rw [spatialDegree_mul (pow_ne_zero 4 Mn) (pow_ne_zero 2 (pow_ne_zero 2 kn)),
    spatialDegree_pow Mn,spatialDegree_pow (pow_ne_zero 2 kn),spatialDegree_pow kn,
    spatialDegree_mul (pow_ne_zero 2 dn) qn,spatialDegree_pow dn,spatialDegree_algebraMap,
    spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree,natDegree_comp_X_sq S.p,
    natDegree_comp_X_sq S.Q2] at d
  rw [natDegree_comp_X_sq S.p]
  norm_num only [Nat.cast_ofNat,Nat.cast_mul] at d
  omega

theorem NativeFlatBetaData.degree_rootK_Q2 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    2*spatialDegree data.rootK+2*2097152=((S.p.comp (X^2)).natDegree : ℤ)+S.Q2.natDegree :=
  native_rootK_degree_Q2 S data.rootK data.rootK_ne data.determinant p2 q2 r2

/-- The native branch split constructs a bona fide flat ratio and its
squarefree source, with no chosen ratio in the hypotheses. -/
theorem native_zero_P0_beta_split {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0)
    (highGate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (widthGate : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (p q r : K[X]) (pd : p^2=(D.gj 2*D.gj 0).derivative) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (rd : r^2=(D.gj 1*D.gj 0).derivative) :
    (∃ u : E, nativeBetaCoefficient D=u^2) ∨
      rationalDerivative (planeMap q*rationalOdd (nativeBetaCoefficient D))≠0 ∨
      (∃ L : E, L^2=planeMap q/rationalOdd (nativeBetaCoefficient D) ∧ rationalDerivative L≠0) ∨
      Nonempty (NativeFlatBetaData S p q r) := by
  by_cases h : rationalDerivative (nativeBetaCoefficient D)=0
  · exact Or.inl ((rational_derivative_eq_zero_iff_square _).mp h)
  have On : rationalOdd (nativeBetaCoefficient D)≠0 := fun z => h (by simp [rationalDerivative,z])
  by_cases flatProd : rationalDerivative (planeMap q*rationalOdd (nativeBetaCoefficient D))=0
  · obtain ⟨L,ratio⟩ := ratio_square_of_flat_product (planeMap q) (rationalOdd (nativeBetaCoefficient D)) On flatProd
    by_cases flat : rationalDerivative L=0
    · obtain ⟨d,e,src,dn,en,cop,ratioForm,srcForm,srcDer,srcSF,dd,sd,qf,ff,degreeq⟩ :=
        native_beta_source_polynomials bn widthGate q qd h L ratio flat
      have ratio' : planeMap q/rationalOdd (nativeBetaCoefficient D)=(planeMap d/planeMap e)^4 := by
        rw [← ratio,ratioForm,← pow_mul]
      have qn : q≠0 := fun z => native_middle_wronskian_nonzero bn widthGate (by rw [← qd,z,zero_pow (by decide)])
      obtain ⟨R,T,rootK,Rn,Kn,TForm,det,kForm,ceq⟩ := native_beta_quartic_value S p0 highGate
        p q r d e src qn dn en pd qd rd srcForm On ratio'
      have Mne : planeMap Ndom≠0 := fun z => by
        have e := IsFractionRing.injective K[X] E (show planeMap Ndom=planeMap 0 by simpa using z)
        have h := locator_degree
        rw [e,natDegree_zero] at h
        omega
      have Qd : (planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative := by rw [← map_pow,qd]
      have Rd : (planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative := by rw [← map_pow,rd]
      have centre := native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) Mne Qd Rd
      exact Or.inr (Or.inr (Or.inr ⟨⟨On,L,ratio,flat,d,e,src,dn,en,cop,ratioForm,srcForm,
        srcDer,srcSF,dd,sd,qf,ff,degreeq,R,T,rootK,Rn,Kn,TForm,det,kForm,centre,ceq⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨L,ratio,flat⟩))
  · exact Or.inr (Or.inl flatProd)

/-- The zero-P₀ companion supplies the actual square root of `q/O` as `R/T`.
This rules out a nonzero derivative of `q*O` without any place estimates. -/
theorem native_zero_P0_beta_trichotomy {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0)
    (highGate : 7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (widthGate : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (p q r : K[X]) (pd : p^2=(D.gj 2*D.gj 0).derivative) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (rd : r^2=(D.gj 1*D.gj 0).derivative) :
    (∃ u : E, nativeBetaCoefficient D=u^2) ∨
      (∃ L : E, L^2=planeMap q/rationalOdd (nativeBetaCoefficient D) ∧ rationalDerivative L≠0) ∨
      Nonempty (NativeFlatBetaData S p q r) := by
  by_cases flatF : rationalDerivative (nativeBetaCoefficient D)=0
  · exact Or.inl ((rational_derivative_eq_zero_iff_square _).mp flatF)
  let O := rationalOdd (nativeBetaCoefficient D)
  have On : O≠0 := fun z => flatF (by change O^2=0; rw [z,zero_pow (by decide)])
  obtain ⟨R,T,_,Rn,_,_,_,_,companion⟩ := native_zero_P0_companion S p0 highGate p q r pd qd rd
  change T^4*(planeMap q)^2=R^4*O^2 at companion
  have Tn : T≠0 := by
    intro z
    rw [z,zero_pow (by decide),zero_mul] at companion
    exact mul_ne_zero (pow_ne_zero 4 Rn) (pow_ne_zero 2 On) companion.symm
  let L := R/T
  have ratio : L^2=planeMap q/O := by
    have sq : (L^2)^2=(planeMap q/O)^2 := by
      unfold L
      rw [←pow_mul,div_pow,div_pow]
      field_simp
      linear_combination -companion
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h => h.trans (CharTwo.neg_eq _))
  by_cases flatL : rationalDerivative L=0
  · right; right
    have qLine := (div_eq_iff On).mp ratio.symm
    have prod : planeMap q*O=(L*O)^2 := by rw [qLine,mul_pow]; ring
    have flatProd := (rational_derivative_eq_zero_iff_square _).mpr ⟨L*O,prod⟩
    rcases native_zero_P0_beta_split S p0 bn highGate widthGate p q r pd qd rd with
      sq | bad | ⟨L',ratio',nonflat⟩ | data
    · exact (flatF ((rational_derivative_eq_zero_iff_square _).mpr sq)).elim
    · exact (bad flatProd).elim
    · change L'^2=planeMap q/O at ratio'
      have s := ratio'.trans ratio.symm
      have e := (sq_eq_sq_iff_eq_or_eq_neg.mp s).elim id (fun h => h.trans (CharTwo.neg_eq _))
      exact (nonflat (e.symm ▸ flatL)).elim
    · exact data
  · exact Or.inr (Or.inl ⟨L,ratio,flatL⟩)


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceBetaTower6407

-- merged module NativePlaceSquareBranch6407
section Merged_NativePlaceSquareBranch6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407TerminalResultant B6407ExteriorNative B6407ProfileTowerMinors B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

/-- In the native zero-P₀ square-coefficient branch the fourth-power
companion vanishes. The remaining component is nonzero and gives the pure
quartic value at the genuine rational plane. -/
theorem native_zero_P0_square_normal_form {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (gate : 7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (flat : rationalDerivative (nativeBetaCoefficient D)=0) :
    ∃ R rootK : E, R≠0 ∧ rootK≠0 ∧
      (planeMap q)^2=planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D ∧
      (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=(planeMap Ndom)^3*R^4 ∧
      planeMap r=planeMap q*(planeValue S)^2 ∧
      (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 ∧
      (∃ gamma : K, gamma^4=Ndom.coeff 1 ∧ rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) := by
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  let M := planeMap Ndom
  let f := nativeBetaCoefficient D
  let v := planeValue S
  let lam := planeMap (C (Ndom.coeff 1))
  have nz (P : K[X]) (Pn : P≠0) : planeMap P≠0 :=
    fun z => Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have an : a≠0 := nz _ D.g2_ne_zero
  have Mn : planeMap Ndom≠0 := nz _ (fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega)
  have Qn := nz _ qn
  obtain ⟨U,rootK,Un,kn,rootForm,det⟩ := native_beta_determinant_of_profile S p0 gate p q r p2 q2 r2
  let gamma := ((frobeniusEquiv K 2).symm^[2]) (Ndom.coeff 1)
  have gamma4 : gamma^4=Ndom.coeff 1 := iterate_frobeniusEquiv_symm_pow_p_pow K 2 _ 2
  have gn : gamma≠0 := fun z => locator_structure.2.1 (by rw [←gamma4,z,zero_pow (by decide)])
  have gg := nz _ (C_ne_zero.mpr gn)
  let R := U/planeMap (C gamma)
  have UR : U=planeMap (C gamma)*R := by unfold R; rw [mul_comm,div_mul_cancel₀ U gg]
  have Rn : R≠0 := div_ne_zero Un gg
  have shape : rootK=a*(planeMap (C gamma)*R)^2 := by rw [←UR]; exact rootForm
  have Qd : (planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative := by rw [←map_pow,q2]
  have Rd : (planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative := by rw [←map_pow,r2]
  have centre : planeMap r=planeMap q*v^2 := native_zero_P0_centre S p0 (planeMap q) (planeMap r) M Mn Qd Rd
  have line' : planeMap q*v+planeMap p=M*rootK := by
    have eq : (planeMap q*v+planeMap p)^2=(M*rootK)^2 := by
      rw [add_pow_char _ _ 2,mul_pow,mul_pow]
      rw [centre] at det
      change planeMap p ^ 2+planeMap q*(planeMap q*v^2)=M^2*rootK^2 at det
      linear_combination det
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h => h.trans (CharTwo.neg_eq _))
  have pForm : a*b=M*f := by
    unfold a b M f nativeBetaCoefficient
    rw [map_mul]
    field_simp [Mn]
  have qForm : (planeMap q)^2=lam*f := by
    rw [Qd,←rationalDerivative_algebraMap,map_mul]
    change rationalDerivative (a*b)=_
    rw [pForm,rationalDerivative_mul]
    change rationalDerivative (planeMap Ndom)*f+M*rationalDerivative (nativeBetaCoefficient D)=_
    rw [rationalDerivative_algebraMap,locator_structure.1,flat,mul_zero,add_zero]
  have wr : a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0 := by
    simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
      (polynomial_wronskian_relation (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 q2 r2)
  have norm : (planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4 := by
    have g : (planeMap (C gamma))^4=lam := by rw [←map_pow,←map_pow,gamma4]
    calc
      _ = M^2*a^2*(planeMap (C gamma))^4*R^4 := by rw [line',shape]; ring
      _ = _ := by rw [g]; ring
  have e : (a*v^4+b*v^2+c)*(planeMap q)^2=b*(planeMap q*v+planeMap p)^2 := by
    rw [centre,mul_pow,←pow_mul] at wr
    rw [add_pow_char _ _ 2,mul_pow]
    linear_combination wr-CharTwo.two_eq_zero (R := E)*b*(planeMap p)^2
  have eq : a*v^4+b*v^2+c=a*M^3*R^4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 Qn)
    rw [e,norm,qForm]
    linear_combination (a*lam*M^2*R^4)*pForm
  refine ⟨R,rootK,Rn,kn,qForm,?_,centre,det,⟨gamma,gamma4,shape⟩⟩
  rw [(mapped_native_contact_forms S).1]
  simp only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow]
  change (a*v^4+b*v^2+c)/a=M^3*R^4
  rw [eq]
  field_simp [an]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceSquareBranch6407
end UnitOfNativePlaceSquareBranch6407
